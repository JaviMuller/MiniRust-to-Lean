"""Shared machinery of the suite exporters (scripts/export_<suite>_tests.py) and the feature filter.

Every suite has the same manifest schema (tests/README.md). This module holds what the exporters
have in common:
  * the build: `build` makes the patched `minimize` and `minirun`, `env_base` is the environment
    they run in, `built_tools` finds them;
  * `directives`: the `//@ key: value` header lines of rustc's and Miri's tests;
  * `translate`: one `minimize --minimize-dump=json` run with a timeout and a memory limit,
    recording the JSON or a normalised `translation_cause`;
  * `reference_one`, `reference_runs`, `add_references`: `minirun` on the translated programs, run
    several times because it picks addresses and schedules at random (`reference`,
    `reference_alternatives`);
  * `Checkpoint`: translation results one line per case, so an interrupted export resumes;
  * `Suite`, `suite_parser`, `rerun_references`, `export`: the command line and the run of the
    exporters that start from Rust files (miri, rustc-ui, rustc-mir-opt, miri-test-libstd).
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime as dt
import hashlib
import json
import os
import re
import resource
import shlex
import shutil
import subprocess
import sys
import threading
import time
import tomllib
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Iterator

REPO = Path(__file__).resolve().parent.parent
MINIRUST = REPO / "upstream" / "minirust"
MINIRUST_TESTS = MINIRUST / "tooling" / "minimize" / "tests"
BUILD = REPO / "build"
TARGET = BUILD / "minirust-target"
SPECR_ROOT = BUILD / "tools"
SYSROOT = BUILD / "minirust-sysroot"
DEPS_TARGET = BUILD / "minirust-deps-target"
# minimize and minirun are built from a copy of upstream/minirust with patches/minimize applied
# (CLAUDE.md rule 1: upstream/ stays byte-exact). The tests stay those of upstream/minirust.
PATCHES = REPO / "patches" / "minimize"
SRC = BUILD / "minimize-src"
APPLIED = SRC / ".patches-applied"

SPECR_VERSION = "0.1.41"  # keep in sync with upstream/minirust/mini and PINS.toml


def without_local_paths(text: str) -> str:
    """`text` with paths of this repository relative to it, and other paths of the user's folder with `~`:
    compilers print absolute paths, and the committed files must not depend on the machine."""
    return text.replace(f"{REPO}/", "").replace(f"{Path.home()}/", "~/")


# ------------------------------------------------------------------- build ---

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


def specr_transpile() -> Path:
    """The pinned specr-transpile, installed under build/tools on first use."""
    specr = SPECR_ROOT / "bin" / "specr-transpile"
    if not specr.exists():
        # With the pinned nightly, not `stable`: an old `stable` cannot build it (Javier,
        # 2026-12-04, question 6), and the nightly is the one toolchain this repo pins.
        run(["cargo", "install", "--locked", f"specr-transpile@{SPECR_VERSION}",
             "--root", SPECR_ROOT], env=dict(os.environ, RUSTUP_TOOLCHAIN=toolchain()))
    return specr


def build() -> tuple[Path, Path, list[str]]:
    """Build the patched minimize and minirun: their paths, and `build_deps`'s flags."""
    BUILD.mkdir(exist_ok=True)
    # Install/verify the pinned nightly with rustc-dev etc. (RUSTUP_TOOLCHAIN below bypasses the
    # component list in rust-toolchain.toml, so this must happen explicitly).
    run([sys.executable, "-I", REPO / "scripts" / "setup_toolchain.py"])
    env = env_base()

    specr = specr_transpile()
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
               MINIRUST_TESTS / "deps" / "Cargo.toml"], cwd=MINIRUST_TESTS / "deps", env=denv,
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


def built_tools(rebuild: bool = False) -> tuple[Path, Path]:
    """The built (minimize, minirun)."""
    if rebuild:
        return build()[:2]
    tools = TARGET / "release" / "minimize", TARGET / "release" / "minirun"
    if not all(t.exists() for t in tools):
        sys.exit("minimize/minirun not built: run scripts/export_minirust_tests.py")
    return tools


def now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")


# --------------------------------------------------------------- test headers ---

HEADER = re.compile(r"^//@\s*(?:\[(?P<rev>[^\]]+)\])?\s*(?P<key>[\w-]+)\s*(?::\s*(?P<val>.*))?$")


def directives(src: Path) -> Iterator[tuple[str | None, str, str, str]]:
    """The `//@ [rev] key: value` lines of a test: (revision or None, key, value, the line)."""
    for line in src.read_text(errors="replace").splitlines():
        if m := HEADER.match(line.strip()):
            yield m["rev"], m["key"], (m["val"] or "").strip(), line.strip()


def with_rustc_env(env: dict[str, str], c: dict) -> dict[str, str]:
    """`env` with the test's `//@ rustc-env` variables."""
    return {**env, **{k: v for k, _, v in (kv.partition("=") for kv in c.get("rustc_env", []))}}


# ---------------------------------------------------------- minirun outcomes ---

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


# ------------------------------------------------------------------ minimize ---

def translation_cause(err: str) -> str:
    """A short, normalised cause for a `minimize` failure, to rank MiniRust's gaps.

    `minimize` reports what it cannot translate as an ICE (`internal compiler error:
    minimize/src/<file>.rs:L:C: <message>`); the message is kept, without the numbers and type
    details that make every instance distinct (DefIds, layouts, MIR operands)."""
    m = re.search(r"internal compiler error: (?:\S+\.rs:\d+:\d+: )?([^\n]*)", err)
    if m:
        msg = m[1]
        for pat, repl in [
            (r"^unsupported Rust intrinsic `(\w+)`.*", r"unsupported intrinsic `\1`"),
            (r"^cannot call foreign function (\S+).*", r"foreign function `\1`"),
            (r"^(?:cells_in_sized_ty: )?TyKind not supported: (\w+).*", r"type not supported: \1"),
            (r"^NonDivergingIntrinsic not supported: (\w+).*", r"MIR intrinsic not supported: \1"),
            (r"^Invalid aggregate type: (\w+)\((\w+).*", r"invalid aggregate type: \1(\2)"),
            (r"^encountered unimplemented unsized type: .*", "unsized type not supported"),
            (r"^rvalue not supported: (\w+).*", r"rvalue not supported: \1"),
            (r"^can't type-check body of.*", "rustc: can't type-check body"),
            (r"^\S+/compiler/(\w+)/\S+: (.*)", r"rustc ICE in \1: \2"),
        ]:
            msg, n = re.subn(pat, repl, msg)
            if n:
                break
        return msg[:100]
    m = re.search(r"thread 'rustc' \(\d+\) panicked at (?:\S+/)?([\w.]+\.rs):\d+:\d+:\n([^\n]*)", err)
    if m:
        return f"minimize panic in {m[1]}: {m[2][:80]}"
    m = re.search(r"^error(?:\[\w+\])?: ([^\n]*)", err, re.M)
    if m:
        return f"rustc error: {re.sub(r'`[^`]*`', '`…`', m[1])[:90]}"
    return err.strip().splitlines()[-1][:100] if err.strip() else "unknown"


def limit_memory(gib: float):
    """A `preexec_fn` capping the child's address space: a few tests (e.g. Miri's
    `fail/type-too-large`) make rustc allocate until the machine runs out of memory."""
    def set_limit() -> None:
        n = int(gib * 2**30)
        resource.setrlimit(resource.RLIMIT_AS, (n, n))
    return set_limit


def check_memory(jobs: int, memory_gib: float) -> None:
    """Stop if `jobs` minimize processes at their limit (`--minimize-memory`) do not fit in the memory
    cap of this run (`scripts/capped.sh`, a cgroup): the kernel would kill the whole export, and a
    resumed one would start the same tests again."""
    group = Path("/proc/self/cgroup")
    path = next((l.split(":", 2)[2] for l in group.read_text().splitlines() if l.startswith("0::")),
                "/") if group.exists() else "/"
    caps = []
    here = Path("/sys/fs/cgroup") / path.lstrip("/")
    for d in (here, *here.parents):
        f = d / "memory.max"
        if f.is_file() and (text := f.read_text().strip()).isdigit():
            caps.append(int(text) / 2**30)
    if caps and jobs * memory_gib > min(caps):
        sys.exit(f"error: --jobs {jobs} x --minimize-memory {memory_gib:g} GiB does not fit in this run's "
                 f"cap of {min(caps):.3g} GiB: lower one of them, or raise MEM")


def translate(c: dict, cmd: list[str], cwd: Path, env: dict[str, str], json_path: Path,
              out_dir: Path, timeout: float, memory_gib: float) -> dict:
    """Run `minimize` (`cmd`, which dumps JSON to stdout) and record the result in `c`:
    `translation` (ok | failed), `json` (relative to `out_dir`), `translation_ms`, and for a
    failure `translation_error` and `translation_cause`."""
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True,
                           timeout=timeout, preexec_fn=limit_memory(memory_gib))
    except subprocess.TimeoutExpired:
        c["json"] = None
        c["translation"] = "failed"
        c["translation_error"] = f"minimize timed out after {timeout:.0f} s"
        c["translation_cause"] = "minimize timed out"
        return c
    c["translation_ms"] = round((time.monotonic() - t0) * 1000)
    if p.returncode == 0 and p.stdout.strip():
        json_path.parent.mkdir(parents=True, exist_ok=True)
        json_path.write_text(p.stdout)
        c["json"] = str(json_path.relative_to(out_dir))
        c["translation"] = "ok"
    else:
        c["json"] = None
        c["translation"] = "failed"
        err = p.stderr[-4000:]
        if p.returncode < 0:
            err += f"\nminimize killed by signal {-p.returncode}"
        c["translation_error"] = err
        c["translation_cause"] = (translation_cause(p.stderr) if p.returncode > 0 or p.stderr.strip()
                                  else f"minimize killed by signal {-p.returncode}")
        if "memory allocation of" in p.stderr or "out of memory" in p.stderr.lower():
            c["translation_cause"] = f"minimize out of memory (limit {memory_gib:g} GiB)"
    return c


# ------------------------------------------------------------------- minirun ---

MINIRUN_NONDET = "minirun's runs gave different results (random addresses or scheduling)"


def reference_one(e: dict, out_dir: Path, minirun: Path, env: dict[str, str],
                  timeout: float) -> dict | None:
    """One `minirun` run on the test's JSON, in the manifest's terms."""
    if e.get("translation") != "ok":
        return None
    cmd = [str(minirun), *e["machine_flags"], str(out_dir / e["json"])]
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"outcome": "timeout", "time_ms": round((time.monotonic() - t0) * 1000)}
    ms = round((time.monotonic() - t0) * 1000)
    # Any run of minirun without `fatal error:` stopped normally, unless it crashed (a Rust panic
    # in minirun: no `fatal error:` line, nonzero exit).
    r = parse_outcome(p.stderr, "pass")
    if r["outcome"] == "stop" and p.returncode != 0:
        m = re.search(r"panicked at [^\n]*\n([^\n]*)", p.stderr)
        r = {"outcome": "minirun_crash", "message": m[1] if m else p.stderr[-300:]}
    return {**r, "stdout": p.stdout, "stderr": p.stderr, "exit_code": p.returncode,
            "time_ms": ms}


def result_key(r: dict) -> tuple:
    """What two runs are compared on (the runner's `resultMatches`)."""
    return (r.get("outcome"), r.get("ub_message"), r.get("message"), r.get("stdout"))


def reference_runs(e: dict, out_dir: Path, minirun: Path, env: dict[str, str], timeout: float,
                   runs: int, repeat_below_ms: int) -> tuple[dict | None, list[dict]]:
    """`minirun` run up to `runs` times: the first result and the other distinct results.
    `minirun` picks allocation addresses and thread schedules at random (libspecr `pick` uses
    `thread_rng`), so one run is one sample of the program's behaviours. Only tests whose first
    run took less than `repeat_below_ms` are repeated (long runs would dominate the export)."""
    first = reference_one(e, out_dir, minirun, env, timeout)
    if first is None or first["outcome"] == "timeout" or first["time_ms"] >= repeat_below_ms:
        return first, []
    seen, alts = {result_key(first)}, []
    for _ in range(runs - 1):
        r = reference_one(e, out_dir, minirun, env, timeout)
        if r["outcome"] != "timeout" and result_key(r) not in seen:
            seen.add(result_key(r))
            alts.append({k: r[k] for k in ("outcome", "ub_message", "message", "stdout") if k in r})
    return first, alts


def add_references(entries: list[dict], out_dir: Path, minirun: Path, env: dict[str, str],
                   jobs: int, timeout: float, runs: int,
                   compare: Callable[[dict], str | None],
                   classify: Callable[[dict], str] | None = None,
                   repeat_below_ms: int = 1000) -> None:
    """Set `reference`, `reference_runs`, `reference_alternatives` (and `nondeterministic`),
    `minirun_verified`, and for a mismatch with the suite `minirun_mismatch` (`compare`'s
    reason) and `mismatch_class` (`classify`)."""
    with cf.ThreadPoolExecutor(jobs) as ex:
        refs = list(ex.map(lambda e: reference_runs(e, out_dir, minirun, env, timeout, runs,
                                                    repeat_below_ms), entries))
    for e, (ref, alts) in zip(entries, refs):
        for k in ("minirun_mismatch", "mismatch_class", "reference_alternatives"):
            e.pop(k, None)
        if e.get("nondeterministic") == MINIRUN_NONDET:
            e.pop("nondeterministic")
        if e.get("translation") != "ok":
            e.pop("reference", None)
            e.pop("reference_runs", None)
            e.pop("minirun_verified", None)
            continue
        e["reference"] = ref
        e["reference_runs"] = 1 + (runs - 1 if ref["outcome"] != "timeout"
                                   and ref["time_ms"] < repeat_below_ms else 0)
        if alts:
            e["reference_alternatives"] = alts
            e.setdefault("nondeterministic", MINIRUN_NONDET)
        why = compare(e)
        e["minirun_verified"] = why is None
        if why:
            e["minirun_mismatch"] = why
            if classify:
                e["mismatch_class"] = classify(e)


# ---------------------------------------------------------------- checkpoint ---

class Checkpoint:
    """Translation results, one JSON line per case, so that an interrupted export resumes
    (`--resume`). A case is reused when the fields in `keys` are unchanged, its JSON still
    exists, and it was not killed without a diagnostic (those are retried)."""

    def __init__(self, path: Path, out_dir: Path, resume: bool, keys: tuple[str, ...],
                 keep: bool = False):
        """`keep` (a filtered run): neither reuse nor delete the file, only append to it (a
        later line for a case supersedes earlier ones)."""
        self.path, self.keys, self.lock = path, keys, threading.Lock()
        self.done: dict[str, dict] = {}
        if resume and path.exists():
            for line in path.read_text().splitlines():
                e = json.loads(line)
                if e.get("translation") == "failed" and not (e.get("translation_error") or "").strip():
                    continue
                if e.get("translation") != "ok" or (out_dir / e["json"]).exists():
                    if e.get("translation") == "failed" and "translation_cause" not in e:
                        e["translation_cause"] = translation_cause(e.get("translation_error") or "")
                    self.done[e["id"]] = e
        if not resume and not keep:
            path.unlink(missing_ok=True)
        path.parent.mkdir(parents=True, exist_ok=True)

    def get(self, c: dict) -> dict | None:
        if c.get("skipped"):
            return None  # skipped before translation: nothing to reuse
        prev = self.done.get(c["id"])
        if prev is not None and all(prev.get(k) == c.get(k) for k in self.keys):
            return prev
        return None

    def put(self, r: dict) -> None:
        with self.lock, open(self.path, "a") as f:
            f.write(json.dumps(r) + "\n")


def run_parallel(cases: list[dict], jobs: int, one: Callable[[dict], dict],
                 ckpt: Checkpoint, label: str = "") -> list[dict]:
    """`one` on every case not in the checkpoint, `jobs` at a time, with progress on stderr."""
    done = [0]
    lock = threading.Lock()

    def wrapped(c: dict) -> dict:
        r = ckpt.get(c)
        if r is None:
            r = one(c)
            ckpt.put(r)
        with lock:
            done[0] += 1
            if done[0] % 50 == 0:
                print(f"  {label}{done[0]}/{len(cases)}", file=sys.stderr, flush=True)
        return r

    with cf.ThreadPoolExecutor(jobs) as ex:
        return list(ex.map(wrapped, cases))


def summary(entries: list[dict], suite_name: str) -> None:
    c = Counter("skipped" if e.get("skipped") else e.get("translation") for e in entries)
    print(f"cases {len(entries)}: {dict(c)}", file=sys.stderr)
    ok = [e for e in entries if e.get("translation") == "ok"]
    v = sum(1 for e in ok if e.get("minirun_verified"))
    print(f"minirun matches {suite_name}'s expectation on {v}/{len(ok)} translated", file=sys.stderr)
    for k, n in Counter(e["mismatch_class"] for e in ok if e.get("mismatch_class")).most_common():
        print(f"  {n:4} {k}", file=sys.stderr)

# ------------------------------------------------------------------ manifest ---

def manifest_head(corpus: str, reference_jobs: int, patches: bool = True) -> dict:
    """The fields every manifest starts with. `patches`: the programs come from `minimize`."""
    rev = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    return {
        "corpus": corpus,
        "generated_at": now(),
        "reference_generated_at": now(),
        "reference_jobs": reference_jobs,
        "repo_commit": rev.stdout.strip() or None,
        "minirust_commit": pins["minirust"]["commit"],
        **({"minimize_patches": minimize_patches()} if patches else {}),
        "rust_toolchain": toolchain(),
    }


def write_manifest(out: Path, manifest: dict) -> None:
    """`manifest.json`, or `manifest.filtered.json` for a run with `--filter`."""
    path = out / ("manifest.filtered.json" if manifest.get("filter") else "manifest.json")
    path.write_text(without_local_paths(json.dumps(manifest, indent=2)) + "\n")
    print(f"wrote {path}", file=sys.stderr)


# ------------------------------------------- comparison with the suite's oracle ---

def compare(e: dict, oracle: str = "expected", stdout: bool = True) -> str | None:
    """Why minirun differs from the suite's expectation on outcome and stdout, or None. A match by
    another of minirun's runs (`reference_alternatives`) counts."""
    ref, exp = e.get("reference"), e["expected"]
    if ref is None:
        return "not translated"

    def problems(r: dict) -> list[str]:
        p = []
        if r.get("outcome") != exp.get("outcome"):
            p.append(f"outcome {r.get('outcome')} != {oracle} {exp.get('outcome')}")
        if stdout and r.get("stdout") != exp["stdout"]:
            p.append("stdout differs")
        return p

    if any(not problems(a) for a in e.get("reference_alternatives", [])):
        return None
    return "; ".join(problems(ref)) or None


def tool_mismatch(ref: dict) -> str | None:
    """The `mismatch_class` of a result that says nothing about the semantics: minirun crashed, or
    minimize produced an ill-formed program."""
    if ref.get("outcome") == "minirun_crash":
        if "not implemented" in ref.get("message", ""):
            return "minirun crash: libspecr `predict` not implemented (int-to-pointer cast)"
        return f"minirun crash: {ref.get('message', '')[:80]}"
    if ref.get("outcome") == "ill_formed":
        return "minimize bug: program not well-formed"
    return None


# --------------------------------------------------- exporters from Rust files ---

@dataclass
class Suite:
    """What distinguishes one exporter's run from another's."""
    name: str                               # directory under tests/, and the manifest's `corpus`
    tag: str                                # names the scratch files under build/
    oracle: str                             # whose expectation `minirun_verified` compares with
    resume_keys: tuple[str, ...]            # a checkpointed case is reused if these are unchanged
    compare: Callable[[dict], str | None]
    mismatch_class: Callable[[dict], str]
    manifest: dict = field(default_factory=dict)   # its fields after `rust_toolchain`

    @property
    def dir(self) -> Path:
        return REPO / "tests" / self.name


def suite_parser(doc: str, suite: Suite, minimize_timeout: float = 120) -> argparse.ArgumentParser:
    """The command line these exporters share."""
    ap = argparse.ArgumentParser(description=doc, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, default=suite.dir,
                    help="write json/ and the manifest here instead of tests/<suite> (for a trial run)")
    ap.add_argument("--filter", help="only tests whose id contains this substring")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    ap.add_argument("--minimize-timeout", type=float, default=minimize_timeout,
                    help="seconds per minimize run")
    ap.add_argument("--minimize-memory", type=float, default=8,
                    help="address-space limit of one minimize process, GiB")
    ap.add_argument("--timeout", type=float, default=300, help="seconds per minirun run")
    ap.add_argument("--reference-runs", type=int, default=10,
                    help="minirun runs per test (if its first run is fast), to find random results")
    ap.add_argument("--build", action="store_true", help="(re)build minimize and minirun first")
    ap.add_argument("--resume", action="store_true",
                    help="reuse the cases checkpointed by an interrupted export")
    ap.add_argument("--reference-only", action="store_true",
                    help="only re-run minirun on the JSON in the manifest")
    ap.add_argument("--retry-timeouts", type=float, metavar="SECONDS",
                    help="with --reference-only: re-run only minirun's timeouts, with this limit")
    return ap


def rerun_references(suite: Suite, args: argparse.Namespace, minirun: Path, env: dict[str, str]) -> None:
    """`--reference-only`: `minirun` again on the programs of the manifest."""
    out = args.out.resolve()
    path = out / "manifest.json"
    manifest = json.loads(path.read_text())
    entries = [e for e in manifest["tests"] if not args.filter or args.filter in e["id"]]
    timeout = args.timeout
    if args.retry_timeouts:
        entries = [e for e in entries if (e.get("reference") or {}).get("outcome") == "timeout"]
        timeout = args.retry_timeouts
    add_references(entries, out, minirun, env, args.jobs, timeout, args.reference_runs,
                   suite.compare, suite.mismatch_class)
    manifest["reference_generated_at"] = now()
    manifest["reference_jobs"] = args.jobs
    path.write_text(without_local_paths(json.dumps(manifest, indent=2)) + "\n")
    summary(manifest["tests"], suite.oracle)


def export(suite: Suite, args: argparse.Namespace, cases: Callable[[], list[dict]],
           one: Callable[[dict], dict], minirun: Path, env: dict[str, str]) -> None:
    """Translate `cases()` with `one` (which sets `translation`, `json`, …), run `minirun` on every
    program and write the manifest."""
    out = args.out.resolve()
    check_memory(args.jobs, args.minimize_memory)
    if not args.resume and not args.filter and (out / "json").exists():
        shutil.rmtree(out / "json")
    out.mkdir(parents=True, exist_ok=True)
    todo = cases()
    # A trial run (`--out`) has its own checkpoint: the suite's must only name programs of tests/<suite>.
    ckpt = (BUILD / f"{suite.tag}-export-checkpoint.jsonl" if out == suite.dir
            else out / "export-checkpoint.jsonl")
    checkpoint = Checkpoint(ckpt, out, args.resume, suite.resume_keys,
                            keep=bool(args.filter) and not args.resume)
    print(f"exporting {len(todo)} cases ({sum(1 for c in todo if c.get('skipped'))} skipped)",
          file=sys.stderr, flush=True)
    entries = run_parallel(todo, args.jobs, one, checkpoint)
    add_references(entries, out, minirun, env, args.jobs, args.timeout, args.reference_runs,
                   suite.compare, suite.mismatch_class)
    write_manifest(out, {**manifest_head(suite.name, args.jobs), **suite.manifest,
                         "filter": args.filter, "tests": entries})
    summary(entries, suite.oracle)
