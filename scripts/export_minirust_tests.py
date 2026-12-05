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
build, no re-export: re-exporting renumbers locals and blocks, see tests/README.md).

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
  scripts/export_minirust_tests.py                 # build + export to tests/minirust
  scripts/export_minirust_tests.py --verify        # ... and check with minirun
  scripts/export_minirust_tests.py --skip-build --verify --filter ub/
  scripts/export_minirust_tests.py --reference-only --jobs 1   # refresh `reference` only
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime as dt
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import time
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
MINIRUST = REPO / "upstream" / "minirust"
TOOLING = MINIRUST / "tooling"
TESTS = TOOLING / "minimize" / "tests"
TESTS_LINK = REPO / "tests" / "minirust" / "upstream"  # symlink to TESTS; used in manifest paths
BUILD = REPO / "build"
TARGET = BUILD / "minirust-target"
SPECR_ROOT = BUILD / "tools"
SYSROOT = BUILD / "minirust-sysroot"
DEPS_TARGET = BUILD / "minirust-deps-target"
# minimize and minirun are built from a copy of upstream/minirust with patches/minimize applied
# (CLAUDE.md rule 1: upstream/ stays byte-exact). The tests stay those of upstream/minirust.
PATCHES = REPO / "patches" / "minimize"
SRC = BUILD / "minimize-src"

SPECR_VERSION = "0.1.41"  # keep in sync with upstream/minirust/mini and PINS.toml
SUITES = {"pass": ("stop", 0), "ub": (None, 101), "panic": (None, 101)}


def toolchain() -> str:
    with open(MINIRUST / "rust-toolchain.toml", "rb") as f:
        return tomllib.load(f)["toolchain"]["channel"]


def env_base() -> dict[str, str]:
    env = dict(os.environ)
    env["RUSTUP_TOOLCHAIN"] = toolchain()
    env["CARGO_TARGET_DIR"] = str(TARGET)
    env["MINIRUST_SYSROOT"] = str(SYSROOT)
    # minimize links dynamically against librustc_driver; `cargo run` would set this for us.
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], env=env, check=True,
                             capture_output=True, text=True).stdout.strip()
    var = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
    env[var] = os.pathsep.join(filter(None, [f"{sysroot}/lib", env.get(var)]))
    return env


def run(cmd, **kw) -> subprocess.CompletedProcess:
    print("+", " ".join(shlex.quote(str(c)) for c in cmd), file=sys.stderr)
    return subprocess.run([str(c) for c in cmd], check=True, **kw)


# ---------------------------------------------------------------- build ---

def patch_folder() -> list[str]:
    """The patches in patches/minimize, in the order they are applied (file-name order)."""
    return sorted(p.name for p in PATCHES.glob("*.patch"))


def patch_stamp(names: list[str]) -> str:
    """The stamp of a build of `minimize` from the MiniRust commit and these patches."""
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    h = hashlib.sha256(pins["minirust"]["commit"].encode())
    for name in names:
        h.update(name.encode() + b"\0" + (PATCHES / name).read_bytes())
    return h.hexdigest()


APPLIED = SRC / ".patches-applied"


def minimize_patches() -> list[str]:
    """The patches the current build/minimize-src (and so the built `minimize`) was made with, in
    order: build/minimize-src/.patches-applied, written by `patched_source`. Recorded in every
    manifest next to `minirust_commit`. Not the folder: a patch added to patches/minimize after
    the build is not in the binary."""
    if APPLIED.exists():
        return [l for l in APPLIED.read_text().splitlines() if l]
    raise SystemExit(f"{APPLIED} missing: build minimize first (scripts/export_minirust_tests.py)")


def patched_source() -> Path:
    """build/minimize-src: upstream/minirust with patches/minimize/*.patch applied in file-name
    order. Re-created only when the snapshot's commit or a patch changed (a fresh copy makes cargo
    rebuild minimize and specr-transpile regenerate minirust-rs). Writes the names of the applied
    patches to build/minimize-src/.patches-applied."""
    names = patch_folder()
    stamp = SRC / ".patches-stamp"
    if stamp.exists() and stamp.read_text() == patch_stamp(names):
        if not APPLIED.exists():
            # A copy made before .patches-applied existed: its stamp matches these patches.
            APPLIED.write_text("".join(n + "\n" for n in names))
        return SRC
    if SRC.exists():
        shutil.rmtree(SRC)
    shutil.copytree(MINIRUST, SRC, ignore=shutil.ignore_patterns("minirust-rs", "target"))
    for name in names:
        run(["patch", "-p1", "--quiet", "--forward", "-d", SRC, "-i", PATCHES / name])
    stamp.write_text(patch_stamp(names))
    APPLIED.write_text("".join(n + "\n" for n in names))
    return SRC


def build() -> tuple[Path, Path, list[str]]:
    BUILD.mkdir(exist_ok=True)
    # Install/verify the pinned nightly with rustc-dev etc. (RUSTUP_TOOLCHAIN below bypasses the
    # component list in rust-toolchain.toml, so this must happen explicitly).
    run([sys.executable, "-I", REPO / "scripts" / "setup_toolchain.py"])
    env = env_base()

    specr = SPECR_ROOT / "bin" / "specr-transpile"
    if not specr.exists():
        # With the pinned nightly, not `stable`: an old `stable` cannot build it (Javier,
        # 2026-12-04, question 6), and the nightly is the one toolchain this repo pins.
        run(["cargo", "install", "--locked", f"specr-transpile@{SPECR_VERSION}",
             "--root", SPECR_ROOT], env=dict(os.environ, RUSTUP_TOOLCHAIN=toolchain()))
    src = patched_source()
    # Generates tooling/minirust-rs (git-ignored by MiniRust's own .gitignore).
    run([specr, "specr.toml", "--check"], cwd=src, env=env)

    for tool in ("minimize", "minirun"):
        run(["cargo", "build", "--release", "--manifest-path",
             src / "tooling" / tool / "Cargo.toml"], cwd=src, env=env)
    minimize = TARGET / "release" / "minimize"
    minirun = TARGET / "release" / "minirun"

    run([minimize], cwd=src, env=dict(env, MINIMIZE_BUILD_SYSROOT="only"))
    return minimize, minirun, build_deps(minimize, env)


def build_deps(minimize: Path, env: dict[str, str]) -> list[str]:
    """Build tests/deps the way ui_test's DependencyBuilder does; return rustc flags."""
    denv = dict(env, RUSTC=str(minimize), MINIMIZE_BE_RUSTC="1",
                CARGO_TARGET_DIR=str(DEPS_TARGET))
    out = run(["cargo", "check", "--message-format=json", "--manifest-path",
               TESTS / "deps" / "Cargo.toml"], cwd=TESTS / "deps", env=denv,
              stdout=subprocess.PIPE, text=True).stdout
    flags: list[str] = []
    lib_dirs: set[str] = set()
    for line in out.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        if msg.get("reason") != "compiler-artifact":
            continue
        if "lib" not in msg["target"]["kind"] and "rlib" not in msg["target"]["kind"]:
            continue
        name = msg["target"]["name"].replace("-", "_")
        for fn in msg["filenames"]:
            lib_dirs.add(str(Path(fn).parent))
            if name == "intrinsics" and fn.endswith((".rmeta", ".rlib")):
                flags += ["--extern", f"{name}={fn}"]
    if not any(f.startswith("intrinsics=") for f in flags):
        sys.exit("error: could not find the built `intrinsics` crate")
    for d in sorted(lib_dirs):
        flags += ["-L", f"dependency={d}"]
    return flags


# ---------------------------------------------------------------- tests ---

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


HEADER = re.compile(r"^//@\s*(?:\[(?P<rev>[^\]]+)\])?\s*(?P<key>[\w-]+)\s*(?::\s*(?P<val>.*))?$")
KNOWN_KEYS = {"compile-flags", "revisions"}


def parse_header(src: Path) -> tuple[list[str], dict[str | None, list[str]]]:
    revisions: list[str] = []
    flags: dict[str | None, list[str]] = {}
    for line in src.read_text().splitlines():
        m = HEADER.match(line.strip())
        if not m:
            continue
        key, rev, val = m["key"], m["rev"], (m["val"] or "")
        if key not in KNOWN_KEYS:
            print(f"warning: {src}: unhandled directive {line.strip()!r}", file=sys.stderr)
        elif key == "revisions":
            revisions += val.split()
        else:
            flags.setdefault(rev, []).extend(shlex.split(val))
    return revisions, flags


def parse_outcome(stderr: str, suite: str) -> dict:
    """Map MiniRust's printed TerminationInfo (miniutil/src/cli.rs) to an outcome."""
    m = re.search(r"^fatal error: (.*)\Z", stderr, re.M | re.S)
    if not m:
        return {"outcome": "stop"} if suite == "pass" else {"outcome": "unknown"}
    msg = m[1].rstrip("\n")
    if msg.startswith("UB: "):
        return {"outcome": "ub", "ub_message": msg[len("UB: "):]}
    if msg == "program aborted":
        return {"outcome": "abort"}
    if msg == "program dead-locked":
        return {"outcome": "deadlock"}
    if msg == "program leaked memory":
        return {"outcome": "memory_leak"}
    if msg.startswith("program not well-formed"):
        # `TerminationInfo::IllFormed(msg)`: keep `msg`, without cli.rs's fixed first line.
        return {"outcome": "ill_formed", "message": msg.split("\n    ", 1)[-1]}
    return {"outcome": "unknown", "message": msg}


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
                c.expected = parse_outcome(c.expected_stderr, suite)
                cases.append(c)
    return cases


def export_one(c: Case, minimize: Path, deps_flags: list[str], out_dir: Path,
               env: dict[str, str]) -> dict:
    json_path = out_dir / "json" / (c.id + ".json")
    json_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = BUILD / "minimize-out" / c.id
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


def reference_one(entry: dict, minirun: Path, out_dir: Path, env: dict[str, str],
                  timeout: float) -> dict | None:
    """Run minirun on one exported program: its result, as the test's `reference`."""
    if entry["translation"] != "ok":
        return None
    cmd = [str(minirun), *entry["machine_flags"], str(out_dir / entry["json"])]
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"outcome": "timeout", "time_ms": round((time.monotonic() - t0) * 1000)}
    ms = round((time.monotonic() - t0) * 1000)
    return {**parse_outcome(p.stderr, entry["suite"]), "stdout": p.stdout, "stderr": p.stderr,
            "exit_code": p.returncode, "time_ms": ms}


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
        refs = list(ex.map(lambda e: reference_one(e, minirun, out_dir, env, timeout), entries))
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
    mismatches = add_references(entries, TARGET / "release" / "minirun", out_dir, env_base(),
                                args.jobs, args.timeout)
    manifest["reference_generated_at"] = now()
    manifest["reference_jobs"] = args.jobs
    path.write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"wrote {path}", file=sys.stderr)
    sys.exit(1 if (args.verify and mismatches) else 0)


def now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, default=REPO / "tests" / "minirust")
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

    env = env_base()
    if args.skip_build:
        minimize, minirun = TARGET / "release" / "minimize", TARGET / "release" / "minirun"
        deps_flags = build_deps(minimize, env)
    else:
        minimize, minirun, deps_flags = build()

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

    rev = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    manifest = {
        "corpus": "minirust",
        "generated_at": now(),
        "reference_generated_at": now(),
        "reference_jobs": args.jobs,
        "repo_commit": rev.stdout.strip() or None,
        "minirust_commit": pins["minirust"]["commit"],
        "minimize_patches": minimize_patches(),
        "rust_toolchain": toolchain(),
        "base_rustc_flags": ["--edition=2021", "--crate-type=bin"],
        "notes": "MiniRust exits 101 for both UB and abort: compare `expected.outcome`, not exit codes.",
        "filter": args.filter,
        "tests": entries,
    }
    name = "manifest.json" if not args.filter else "manifest.filtered.json"
    (out_dir / name).write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"wrote {out_dir / name}", file=sys.stderr)
    sys.exit(1 if (ok != len(entries) or (args.verify and mismatches)) else 0)


if __name__ == "__main__":
    main()
