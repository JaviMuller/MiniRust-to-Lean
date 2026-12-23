#!/usr/bin/env python3
"""Export rustc's UI tests (tests/rustc-ui/upstream = rust-lang/rust tests/ui @ f53b654a8) that
run a program, to MiniRust programs for the Lean interpreter (plan step 6).

Selection: every test case (one per `//@ revisions` entry) whose mode is `run-pass`, `run-fail`,
`run-crash` or `run-fail-or-crash` (compiletest's directives, global or per revision). The rest of
tests/ui checks the compiler, not the program's behaviour.

Adaptation (Javier: remove implementation-specific details; tests/rustc-ui/README.md). No test
source is changed; instead:
  * the expected result is the program's observable behaviour, not compiletest's checks: the
    outcome (normal stop, panic = `abort` in MiniRust, crash) and stdout of the native binary
    built with the pinned nightly. Panic messages, `.stderr` files and `error-pattern`s are not
    compared (their formatting is the implementation's);
  * a case is `skipped`, with its reason, when it is out of scope or its result depends on the
    implementation: a target gate excludes x86_64-unknown-linux-gnu (`only-*`, `ignore-*`); it
    needs a facility MiniRust has no model of (`needs-subprocess`, sanitizers, inline asm, FFI
    `extern` blocks and `#[link]`, `std::process::Command`, the environment, files, the network,
    OS-specific APIs, the clock, SIMD and target intrinsics, proc macros, command-line arguments,
    run-time environment variables, the `#[test]` harness, linker flags); or it prints addresses
    (`{:p}`). `dropped_flags`-style details are recorded per case.
  * `//@ aux-build`/`aux-crate` crates are built twice: with rustc as rlibs for the native
    binary, and with `minimize` acting as rustc (`MINIMIZE_BE_RUSTC=1`, which encodes their MIR)
    for the translation.

For each remaining case: the native run (twice; `native_runs_differ` if the two differ), the
translation (`minimize --minimize-dump=json`, compiletest's flags: edition, `compile-flags`,
`--cfg <revision>`), and `minirun`'s reference result (`exportlib.add_references`).
`minirun_verified` compares `minirun` with the native result on outcome and stdout;
`mismatch_class` says why they differ.

Usage:
  python3 -I scripts/export_rustc_ui_tests.py [--jobs 6] [--filter issues/] [--resume]
  python3 -I scripts/export_rustc_ui_tests.py --list-only        # selection and skip reasons only
  python3 -I scripts/export_rustc_ui_tests.py --reference-only   # re-run minirun only
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import tomllib
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "scripts"))
import exportlib as xl  # noqa: E402
from exportlib import mr  # noqa: E402

UPSTREAM = REPO / "tests" / "rustc-ui" / "upstream"
OUT = REPO / "tests" / "rustc-ui"
BUILD = REPO / "build"
AUX = BUILD / "rustc-ui-aux"
NATIVE = BUILD / "rustc-ui-native"  # default scratch directory of native builds
TARGET_TRIPLE = "x86_64-unknown-linux-gnu"
RUN_MODES = {"run-pass", "run-fail", "run-crash", "run-fail-or-crash"}
OTHER_MODES = {"check-pass", "build-pass", "check-fail", "build-fail", "run-rustfix"}

HEADER = re.compile(r"^//@\s*(?:\[(?P<rev>[^\]]+)\])?\s*(?P<key>[\w-]+)\s*(?::\s*(?P<val>.*))?$")

# compiletest's target conditions (`only-X`, `ignore-X`) that hold for the native target.
TARGET_CONDS = {"x86_64", "linux", "unix", "64bit", "gnu", "elf", "endian-little", "nightly",
                "x86_64-unknown-linux-gnu", "x86_64-linux", "llvm", "dist"}
# `needs-*` directives that hold here and change nothing for MiniRust.
NEEDS_OK = {"needs-unwind", "needs-threads", "needs-run-enabled", "needs-deterministic-layouts",
            "needs-symlink", "needs-git-hash"}
NEEDS_REASON = {
    "needs-subprocess": "spawns processes",
    "needs-asm-support": "inline assembly",
    "needs-dynamic-linking": "dynamic linking",
    "needs-crate-type": "a non-default crate type",
    "needs-relocation-model-pic": "a relocation model",
    "needs-profiler-runtime": "the profiler runtime",
}
# Source patterns that put a test out of scope; first match gives the reason.
SOURCE_FILTERS = [
    (re.compile(r"\bextern\s*(?:\"[^\"]*\"\s*)?\{|#\[link\b|\bextern\s+crate\s+libc\b"),
     "FFI (extern block, #[link] or libc)"),
    (re.compile(r"\b(?:asm|global_asm|naked_asm)!\s*[\(\{\[]"), "inline assembly"),
    (re.compile(r"\bextern\s+crate\s+proc_macro\b|#\[proc_macro"), "proc macro"),
    (re.compile(r"\bCommand::new\b|\bprocess::Command\b|\bstd::process::Command\b|\bfork\("),
     "spawns processes"),
    (re.compile(r"\benv::(?:args|args_os|var|var_os|vars|set_var|remove_var|current_dir|"
                r"set_current_dir|temp_dir|current_exe)\b"), "reads or changes the environment"),
    (re.compile(r"\bstd::fs\b|\bfs::(?:File|read|write|create_dir|remove_file|remove_dir|"
                r"metadata|OpenOptions|read_dir|copy|rename)\b|\bFile::(?:open|create)\b"),
     "file system"),
    (re.compile(r"\bstd::net\b|\bTcpStream\b|\bTcpListener\b|\bUdpSocket\b"), "network"),
    (re.compile(r"\bstd::os::|\bcore::os::"), "OS-specific API"),
    (re.compile(r"\bInstant::now\b|\bSystemTime\b"), "reads the clock"),
    (re.compile(r"\b(?:std|core)::arch\b|#\[repr\([^)]*\bsimd\b|\b(?:std|core)::simd\b|"
                r"#\[target_feature|is_x86_feature_detected!|#!\[feature\([^)]*\bsimd"),
     "SIMD or target intrinsics"),
    (re.compile(r"\{[\w.]*:#?p\}"), "prints addresses ({:p})"),
]
FLAG_FILTERS = [
    (re.compile(r"^--test$"), "#[test] harness"),
    (re.compile(r"^-Z?sanitizer|^-Zsanitizer"), "sanitizer"),
    (re.compile(r"^-C\s*link-|^-Clink-|^-Clinker|^-C\s*linker|^-l$|^-l\w|^-Clto|^-C\s*lto"),
     "linker flags"),
    (re.compile(r"^--crate-type$|^--crate-type=(?!bin)"), "not a binary crate"),
    (re.compile(r"^-Zrandomize-layout"), "randomized layout"),
]


@dataclass
class Directives:
    revisions: list[str] = field(default_factory=list)
    entries: list[tuple[str | None, str, str]] = field(default_factory=list)  # (rev, key, val)

    def get(self, rev: str | None, key: str) -> list[str]:
        """The values of `key` that apply to revision `rev` (global ones, then rev-specific)."""
        return [v for r, k, v in self.entries
                if k == key and (r is None or (rev is not None and rev in r.split(",")))]

    def keys(self, rev: str | None) -> list[tuple[str, str]]:
        return [(k, v) for r, k, v in self.entries
                if r is None or (rev is not None and rev in [x.strip() for x in r.split(",")])]


def parse_directives(src: Path) -> Directives:
    d = Directives()
    for line in src.read_text(errors="replace").splitlines():
        m = HEADER.match(line.strip())
        if not m:
            continue
        key, rev, val = m["key"], m["rev"], (m["val"] or "").strip()
        if key == "revisions":
            d.revisions += val.replace(",", " ").split()
        else:
            d.entries.append((rev, key, val))
    return d


def gate(key: str, val: str) -> str | None:
    """Why an `only-*`/`ignore-*` directive excludes this target, or None."""
    if key.startswith("only-"):
        cond = key[len("only-"):]
        return None if cond in TARGET_CONDS else f"//@ {key}"
    if key.startswith("ignore-"):
        cond = key[len("ignore-"):]
        if cond == "backends":
            return f"//@ ignore-backends: {val}" if "llvm" in val.split() else None
        if cond in ("pass", "cross-compile", "compare-mode-next-solver", "parallel-frontend"):
            return None
        return f"//@ {key}" if cond in TARGET_CONDS else None
    return None


def aux_paths(src: Path, d: Directives, rev: str | None,
              is_aux: bool = False) -> list[tuple[str | None, Path]]:
    """(extern name or None, path) of the aux crates the test builds, relative to its
    `auxiliary/` directory (for an aux crate's own aux crates: relative to its directory)."""
    aux_dir = src.parent if is_aux else src.parent / "auxiliary"
    out = [(None, aux_dir / v.strip()) for v in d.get(rev, "aux-build")]
    for v in d.get(rev, "aux-crate"):
        v = re.sub(r"^(?:noprelude|priv|nounused):", "", v.strip())
        name, _, path = v.partition("=")
        out.append((name.strip(), aux_dir / path.strip()))
    return out


def skip_reason(src: Path, d: Directives, rev: str | None, flags: list[str],
                aux: list[tuple[str | None, Path]]) -> str | None:
    for key, val in d.keys(rev):
        if why := gate(key, val):
            return why
        if key.startswith("needs-sanitizer"):
            return "sanitizer"
        if key.startswith("needs-") and key not in NEEDS_OK:
            return NEEDS_REASON.get(key, f"//@ {key}")
        if key == "run-flags" and val:
            return "needs command-line arguments (//@ run-flags)"
        if key in ("exec-env", "unset-exec-env"):
            return "needs run-time environment variables (//@ exec-env)"
        if key == "proc-macro":
            return "proc macro"
    for f in flags:
        for pat, why in FLAG_FILTERS:
            if pat.search(f):
                return why
    sources = [src] + [p for _, p in aux]
    for p in sources:
        if not p.exists():
            return f"aux crate not found: {p.relative_to(REPO)}"
        text = p.read_text(errors="replace")
        if p != src and re.search(r"#!\[crate_type\s*=\s*\"proc-macro\"\]", text):
            return "proc macro"
        for pat, why in SOURCE_FILTERS:
            if pat.search(text):
                return why + ("" if p == src else " (in an aux crate)")
    return None


def mode_of(d: Directives, rev: str | None) -> str | None:
    modes = [k for k, _ in d.keys(rev) if k in RUN_MODES or k in OTHER_MODES]
    return modes[-1] if modes else None


def edition_of(d: Directives, rev: str | None) -> str:
    eds = d.get(rev, "edition")
    if not eds:
        return "2015"  # rustc's (and compiletest's) default
    return eds[-1].split("..")[0].strip() or "2015"


def ignored_dir(src: Path) -> bool:
    """compiletest skips every file below a directory holding `compiletest-ignore-dir` (module
    files of other tests)."""
    return any((d / "compiletest-ignore-dir").exists() for d in src.parents
               if d == UPSTREAM or UPSTREAM in d.parents)


def compile_flags(values: list[str]) -> list[str]:
    """compiletest splits `compile-flags` on whitespace, without shell unquoting
    (`--cfg qux="foo"` keeps its quotes)."""
    return [f for v in values for f in v.split()]


def revision_cfg(rev: str) -> list[str]:
    """compiletest passes a revision as `--cfg` with `-` replaced by `_`."""
    return ["--cfg", rev.replace("-", "_")]


def collect(filter_: str | None) -> list[dict]:
    cases = []
    for src in sorted(UPSTREAM.rglob("*.rs")):
        if "auxiliary" in src.parts or ignored_dir(src):
            continue
        text = src.read_text(errors="replace")
        if not re.search(r"^//@\s*(?:\[[^\]]+\]\s*)?run-(?:pass|fail|crash|fail-or-crash)\b",
                         text, re.M):
            continue
        rel = src.relative_to(UPSTREAM)
        d = parse_directives(src)
        for rev in d.revisions or [None]:
            mode = mode_of(d, rev)
            if mode not in RUN_MODES:
                continue
            tid = str(rel.with_suffix("")) + (f".{rev}" if rev else "")
            if filter_ and filter_ not in tid:
                continue
            flags = compile_flags(d.get(rev, "compile-flags"))
            if rev:
                flags += revision_cfg(rev)
            aux = aux_paths(src, d, rev)
            c = {
                "id": tid, "suite": mode, "source": str(src.relative_to(REPO)), "revision": rev,
                "edition": edition_of(d, rev), "rustc_flags": flags, "machine_flags": [],
                "aux": [{"name": n, "source": str(p.relative_to(REPO))} for n, p in aux],
                "oracle": "native",
            }
            env = d.get(rev, "rustc-env")
            if env:
                c["rustc_env"] = env
            why = skip_reason(src, d, rev, flags, aux)
            if why:
                c["skipped"] = True
                c["reason"] = why
            cases.append(c)
    return cases


# ----------------------------------------------------------------- aux crates ---

def rename_extern(link: list[str], name: str | None) -> list[str]:
    """`aux-crate: name=file.rs` links the crate (the first `--extern`) under `name`."""
    if name is None:
        return link
    return [re.sub(r"^--extern=[^=]+=", f"--extern={name}=", x) if i == 0 else x
            for i, x in enumerate(link)]


_aux_locks: dict[str, threading.Lock] = {}
_aux_locks_lock = threading.Lock()


def build_aux(src: Path, edition_default: str, compiler: list[str], kind: str,
              env: dict[str, str], depth: int = 0,
              prior: tuple[str, ...] = ()) -> tuple[list[str], str | None]:
    """Build the aux crate `src` (and its own aux crates) as a library with `compiler`; return
    the rustc flags to link it (`--extern`, `-L`) and an error, if any. `prior`: the link flags
    of the aux crates built before it for the same test (compiletest builds them in order into
    one directory, so a later one can use an earlier one). Cached by inputs."""
    if depth > 4:
        return [], "aux crates nested too deeply"
    if not src.exists():
        return [], f"aux crate not found: {src.relative_to(REPO)}"
    d = parse_directives(src)
    edition = edition_of(d, None) if d.get(None, "edition") else edition_default
    flags = compile_flags(d.get(None, "compile-flags"))
    link: list[str] = list(prior)
    for name, p in aux_paths(src, d, None, is_aux=True):
        sub, err = build_aux(p, edition_default, compiler, kind, env, depth + 1, tuple(link))
        if err:
            return [], err
        link = rename_extern(sub, name)
    key = hashlib.sha256(json.dumps([str(src), src.read_bytes().hex()[:64], edition, flags, link,
                                     kind]).encode()).hexdigest()[:16]
    out = AUX / kind / key
    with _aux_locks_lock:
        lock = _aux_locks.setdefault(str(out), threading.Lock())
    with lock:
        done = out / "ok"
        if not done.exists():
            shutil.rmtree(out, ignore_errors=True)
            out.mkdir(parents=True)
            emit = ["--emit=metadata"] if kind == "minimize" else []
            cmd = [*compiler, "--crate-type", "lib", f"--edition={edition}", *emit, *flags, *link,
                   "--out-dir", str(out), "-A", "warnings", str(src)]
            p = subprocess.run(cmd, cwd=src.parent, env=env, capture_output=True, text=True,
                               timeout=600)
            if p.returncode != 0:
                (out / "error").write_text(p.stderr[-3000:])
                return [], f"aux crate {src.name} does not build ({kind}): " + p.stderr[-300:]
            done.write_text("")
        if (out / "error").exists():
            return [], f"aux crate {src.name} does not build ({kind})"
    libs = sorted(out.glob("lib*.rlib")) + sorted(out.glob("lib*.rmeta"))
    if not libs:
        return [], f"aux crate {src.name}: no library produced ({kind})"
    lib = libs[0]
    crate = lib.name[len("lib"):].rsplit(".", 1)[0]
    return [f"--extern={crate}={lib}", "-L", f"dependency={out}"] + link, None


def aux_flags(c: dict, compiler: list[str], kind: str, env: dict[str, str]) -> tuple[list[str], str | None]:
    flags: list[str] = []
    for a in c.get("aux", []):
        sub, err = build_aux(REPO / a["source"], c["edition"], compiler, kind, env,
                             prior=tuple(flags))
        if err:
            return [], err
        flags = rename_extern(sub, a["name"])
    return flags, None


# --------------------------------------------------------------------- native ---

def native_outcome(code: int) -> dict:
    """The outcome of a native run in MiniRust's terms."""
    if code == 0:
        return {"outcome": "stop"}
    if code == 101:
        return {"outcome": "abort", "native": "panic"}
    if code in (-6, -4):  # SIGABRT (`process::abort`), SIGILL (`intrinsics::abort`)
        return {"outcome": "abort", "native": f"signal {-code}"}
    if code < 0:
        return {"outcome": "crash", "native": f"signal {-code}"}
    return {"outcome": "exit", "native": f"exit code {code}"}


def native_expected(c: dict, env: dict[str, str], native_root: Path = NATIVE) -> dict:
    """Compile with the pinned nightly and run twice; the expected result."""
    tmp = native_root / c["id"]
    shutil.rmtree(tmp, ignore_errors=True)
    tmp.mkdir(parents=True)
    rustc = ["rustc"]
    aux, err = aux_flags(c, rustc, "native", env)
    if err:
        return {"outcome": "native_build_failed", "message": err}
    cenv = dict(env)
    for kv in c.get("rustc_env", []):
        k, _, v = kv.partition("=")
        cenv[k] = v
    exe = tmp / "test"
    cmd = [*rustc, f"--edition={c['edition']}", *c["rustc_flags"], *aux, "-A", "warnings",
           "-o", str(exe), str(REPO / c["source"])]
    p = subprocess.run(cmd, cwd=(REPO / c["source"]).parent, env=cenv, capture_output=True,
                       text=True, timeout=600)
    if p.returncode != 0:
        return {"outcome": "native_build_failed", "message": p.stderr[-1500:]}
    runs = []
    for _ in range(2):
        try:
            r = subprocess.run([str(exe)], cwd=tmp, env={"PATH": "/usr/bin:/bin"},
                               stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
            out = r.stdout.decode(errors="replace")
            runs.append({**native_outcome(r.returncode), "stdout": out,
                         "stderr": r.stderr.decode(errors="replace")[-2000:],
                         "exit_code": r.returncode})
        except subprocess.TimeoutExpired:
            runs.append({"outcome": "native_timeout", "stdout": ""})
    shutil.rmtree(tmp, ignore_errors=True)
    exp = runs[0]
    if (runs[0]["outcome"], runs[0]["stdout"]) != (runs[1]["outcome"], runs[1]["stdout"]):
        exp["native_runs_differ"] = True
    return exp


def directive_matches(mode: str, exp: dict) -> bool:
    """Whether the native result is what compiletest's mode asks for."""
    o = exp.get("outcome")
    return {"run-pass": o == "stop", "run-fail": o == "abort" and exp.get("native") == "panic"
            or o == "exit", "run-crash": o in ("abort", "crash"),
            "run-fail-or-crash": o in ("abort", "crash", "exit")}.get(mode, False)


# ------------------------------------------------------------------ the export ---

def export_one(c: dict, minimize: Path, env: dict[str, str], timeout: float,
               memory_gib: float, out: Path = OUT, tag: str = "rustc-ui") -> dict:
    """Native expected result, then the translation into `out/json` (`tag` names the scratch
    directories under build/)."""
    if c.get("skipped"):
        c["translation"] = "skipped"
        c["json"] = None
        return c
    c["expected"] = native_expected(c, env, BUILD / f"{tag}-native")
    if c["suite"] in RUN_MODES:
        c["native_matches_directive"] = directive_matches(c["suite"], c["expected"])
    if c["expected"]["outcome"] == "native_build_failed":
        # rustc itself rejects the test as exported (e.g. a missing aux feature): nothing to compare.
        c["skipped"] = True
        c["reason"] = "does not build natively: " + c["expected"]["message"][-200:]
        c["translation"] = "skipped"
        c["json"] = None
        return c
    benv = dict(env, MINIMIZE_BE_RUSTC="1")
    aux, err = aux_flags(c, [str(minimize)], "minimize", benv)
    if err:
        c["json"] = None
        c["translation"] = "failed"
        c["translation_error"] = err
        c["translation_cause"] = "aux crate does not build with minimize"
        return c
    tmp = BUILD / "minimize-out" / tag / c["id"]
    tmp.mkdir(parents=True, exist_ok=True)
    cenv = dict(env)
    sysroot = []
    for kv in c.get("rustc_env", []):
        k, _, v = kv.partition("=")
        cenv[k] = v
    if c.get("rustc_env"):
        # The variables are meant for the compiled crate, not for minimize's own sysroot step:
        # under RUSTC_OVERRIDE_VERSION_STRING, cargo's MSRV check rejects the sysroot build, which
        # first deletes the sysroot (docs/UPSTREAM-BUGS.md M12). So use the sysroot `mr.build()`
        # made, and skip the step.
        cenv["MINIMIZE_BUILD_SYSROOT"] = "off"
        sysroot = [f"--sysroot={mr.SYSROOT}"]
    cmd = [str(minimize), "--minimize-dump=json", f"--edition={c['edition']}", "--out-dir", str(tmp),
           *sysroot, *c["rustc_flags"], *aux, "-A", "warnings", str(REPO / c["source"])]
    return xl.translate(c, cmd, (REPO / c["source"]).parent, cenv,
                        out / "json" / (c["id"] + ".json"), out, timeout, memory_gib)


def export_one_safe(c: dict, *args, **kw) -> dict:
    """`export_one`, recording an unexpected exception as a failed translation (one odd test
    must not stop an export of thousands)."""
    try:
        return export_one(c, *args, **kw)
    except Exception as ex:  # noqa: BLE001
        c["json"] = None
        c["translation"] = "failed"
        c["translation_error"] = f"exporter error: {type(ex).__name__}: {ex}"
        c["translation_cause"] = f"exporter error: {type(ex).__name__}"
        return c


def compare(e: dict) -> str | None:
    """Why minirun differs from the native result (outcome and stdout), or None."""
    ref, exp = e.get("reference"), e["expected"]
    if ref is None:
        return "not translated"
    if any(a.get("outcome") == exp.get("outcome") and a.get("stdout") == exp["stdout"]
           for a in e.get("reference_alternatives", [])):
        return None
    problems = []
    if ref.get("outcome") != exp.get("outcome"):
        problems.append(f"outcome {ref.get('outcome')} != native {exp.get('outcome')}")
    if ref.get("stdout") != exp["stdout"]:
        problems.append("stdout differs")
    return "; ".join(problems) or None


def mismatch_class(e: dict) -> str:
    ref, exp = e["reference"], e["expected"]
    if ref.get("outcome") == "minirun_crash":
        if "not implemented" in ref.get("message", ""):
            return "minirun crash: libspecr `predict` not implemented (int-to-pointer cast)"
        return f"minirun crash: {ref.get('message', '')[:80]}"
    if ref.get("outcome") == "ill_formed":
        return "minimize bug: program not well-formed"
    if exp.get("native_runs_differ"):
        return "native output varies between runs"
    if ref.get("outcome") == "timeout":
        return "minirun timeout"
    if ref.get("outcome") == "ub" and "call ABI violation: return types" in ref.get("ub_message", ""):
        return "minimize: `main` returning a value (Termination trait) is not supported"
    if ref.get("outcome") == "ub" and exp.get("outcome") == "abort" and e.get("suite") != "run-pass":
        # The program has UB; rustc's run-time UB checks (debug assertions, precondition checks)
        # turn it into a panic natively, while MiniRust reports the UB itself.
        return "UB that rustc's run-time checks turn into a panic"
    if ref.get("outcome") == "ub" and exp.get("outcome") != "ub":
        return "MiniRust reports UB the native binary does not show"
    if ref.get("outcome") == exp.get("outcome"):
        return "same outcome, different stdout"
    return "MiniRust differs from the native binary"


def write_manifest(entries: list[dict], args, reference_jobs: int) -> None:
    rev = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    manifest = {
        "corpus": "rustc-ui",
        "generated_at": mr.now(),
        "reference_generated_at": mr.now(),
        "reference_jobs": reference_jobs,
        "repo_commit": rev.stdout.strip() or None,
        "minirust_commit": pins["minirust"]["commit"],
        "minimize_patches": mr.minimize_patches(),
        "rust_toolchain": mr.toolchain(),
        "target": TARGET_TRIPLE,
        "notes": ("Expected results are the native binary's (pinned nightly): outcome (panic = "
                  "abort) and stdout. Panic messages and compiletest's stderr checks are not "
                  "compared. Skipped cases carry the reason (tests/rustc-ui/README.md)."),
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
    ap.add_argument("--minimize-memory", type=float, default=8,
                    help="address-space limit of one minimize process, GiB")
    ap.add_argument("--timeout", type=float, default=300, help="seconds per minirun run")
    ap.add_argument("--reference-runs", type=int, default=10,
                    help="minirun runs per test (if its first run is fast)")
    ap.add_argument("--resume", action="store_true",
                    help="reuse the cases checkpointed by an interrupted export")
    ap.add_argument("--retry-timeouts", type=float, metavar="SECONDS",
                    help="with --reference-only: re-run only minirun's timeouts, with this limit")
    ap.add_argument("--reference-only", action="store_true",
                    help="only re-run minirun on the JSON in the manifest")
    ap.add_argument("--list-only", action="store_true",
                    help="print the selection and the skip reasons, export nothing")
    args = ap.parse_args()

    if args.list_only:
        cases = collect(args.filter)
        print(f"{len(cases)} cases, {sum(1 for c in cases if not c.get('skipped'))} to export")
        for why, n in Counter(c["reason"].split(":")[0] if c.get("reason", "").startswith("//@")
                              else c.get("reason") for c in cases if c.get("skipped")).most_common():
            print(f"  {n:5} {why}")
        return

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
                          args.reference_runs, compare, mismatch_class)
        manifest["reference_generated_at"] = mr.now()
        manifest["reference_jobs"] = args.jobs
        path.write_text(json.dumps(manifest, indent=2) + "\n")
        xl.summary(manifest["tests"], "the native binary")
        return

    xl.check_memory(args.jobs, args.minimize_memory)
    if not args.resume and not args.filter and (OUT / "json").exists():
        shutil.rmtree(OUT / "json")
    ckpt = xl.Checkpoint(BUILD / "rustc-ui-export-checkpoint.jsonl", OUT, args.resume,
                         ("source", "revision", "rustc_flags", "rustc_env", "edition", "aux"),
                         keep=bool(args.filter) and not args.resume)
    cases = collect(args.filter)
    print(f"exporting {len(cases)} cases ({sum(1 for c in cases if c.get('skipped'))} skipped)",
          file=sys.stderr, flush=True)
    entries = xl.run_parallel(cases, args.jobs, lambda c: export_one_safe(
        c, minimize, env, args.minimize_timeout, args.minimize_memory), ckpt)
    xl.add_references(entries, OUT, minirun, env, args.jobs, args.timeout, args.reference_runs,
                      compare, mismatch_class)
    write_manifest(entries, args, args.jobs)
    xl.summary(entries, "the native binary")


if __name__ == "__main__":
    main()
