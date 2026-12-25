#!/usr/bin/env python3
"""Export the standard library's own tests (tests/miri-test-libstd) as MiniRust programs.

Scope (Javier, 2026-12-03): the `#[test]` functions of `coretests` and `alloctests`
(`upstream/library/<crate>/tests/`); not the `std` unit tests or doctests. The libtest harness
is not translatable (threads, panic catching), so every test becomes its own program: an
adaptation recorded in the manifest and in tests/miri-test-libstd/README.md.

  1. Copy `library/<crate>` to `build/libstd-export/<crate>/` and adapt the copy's `tests/` and
     `testing/` (the upstream tree is never edited): `#[test]` becomes
     `#[cfg_attr(minirust_list, test)]`, tests and modules become `pub(crate)` so that a `main`
     can reach them. The dev-dependencies `rand`/`rand_xorshift` are built with `minimize` as
     rustc, at the versions and checksums of the vendored `library/Cargo.lock`.
  2. For each top-level module `m` (and the crate root's own tests), a crate root with only
     `mod m;` and the helper modules (those without tests) lists the tests with rustc's test expansion (`--test --cfg minirust_list
     -Zunpretty=expanded`): full path, `ignore` (with `--cfg miri`, so Miri's exclusions apply)
     and `should_panic`.
  3. One crate root per test with a `main` that calls it, translated by `minimize`
     (`--cfg miri`, as Miri runs these tests).
  4. `minirun` on every translated program (`reference`), as for the other suites.

Expected result (the suite's oracle is libtest): `stop`, or `abort` for `#[should_panic]` (a
panic aborts a MiniRust program: nothing catches it). stdout is not compared.

  python3 -I scripts/export_libstd_tests.py [--filter S] [--jobs N] [--resume]
  python3 -I scripts/export_libstd_tests.py --reference-only
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exportlib as xl  # noqa: E402

REPO = xl.REPO
BUILD = xl.BUILD
LIBRARY = REPO / "tests" / "miri-test-libstd" / "upstream" / "library"
WORK = BUILD / "libstd-export"
CRATES = ["coretests", "alloctests"]
# As `run-test.sh` (upstream/harness): sysroot-style flags; `--cfg miri` as under Miri.
# `--cfg test` as libtest's `--test` sets it (some tests use `cfg(test)`; `#[test]` itself is
# rewritten, so no harness is generated). `--cap-lints=allow`: a module's own `#![deny(warnings)]`
# (alloctests' fmt.rs) overrides `-Awarnings`, and a one-test crate root leaves the module's
# other tests unused, so `dead_code` would reject the program (lints do not change the MIR).
BASE_FLAGS = ["--edition=2024", "--crate-type=bin", "--cfg", "miri", "--cfg", "test",
              "-Zforce-unstable-if-unmarked", "-Aunexpected_cfgs", "-Awarnings", "--cap-lints=allow"]
ADAPTATION = ("libtest replaced by one program per test: a `main` calls the test (a `Result` "
              "return is unwrapped); `#[test]` items and modules made `pub(crate)`; the crate "
              "root keeps only the test's module and the modules without tests (helpers)")

# --------------------------------------------------------------- adaptation ---

TEST_ATTR = re.compile(r"#\[test\]")
# A test function after `#[test]` and whatever comes before its `fn` (attributes, comments,
# macro repetitions of attributes such as `$( #[$meta] )?`; never a brace or a semicolon).
TEST_FN = re.compile(r"(#\[cfg_attr\(minirust_list, test\)\][^{};]*?)"
                     r"(?:pub(?:\([^)]*\))?\s+)?((?:(?:const|unsafe|async)\s+)*fn\s+\$?\w+)")
# A module (also `mod $name` in macros) that is not `pub` yet.
MOD = re.compile(r"^(\s*(?:#\[[^\n]*\]\s*)*)(mod\s+\$?\w+)", re.M)
# A top-level `mod m;` of the crate root, with its attributes.
MOD_DECL = re.compile(r"^((?:#\[[^\n]*\]\s*)*)(?:pub\(crate\) )?mod (\w+);\n", re.M)


def adapt_source(src: str) -> str:
    """`#[test]` only under `--cfg minirust_list`; tests and modules visible to `main`."""
    src = TEST_ATTR.sub("#[cfg_attr(minirust_list, test)]", src)
    src = TEST_FN.sub(lambda m: m[1] + "pub(crate) " + m[2], src)
    return MOD.sub(lambda m: m[1] + "pub(crate) " + m[2], src)


def prepare(crate: str) -> tuple[Path, str, dict[str, str]]:
    """Copy `library/<crate>` and adapt its `tests/` and `testing/`; return the copy's `tests/`,
    the crate root without its `mod` declarations, and each top-level module's declaration."""
    dst = WORK / crate
    if dst.exists():
        shutil.rmtree(dst)
    shutil.copytree(LIBRARY / crate, dst)
    for sub in ("tests", "testing"):
        for f in (dst / sub).rglob("*.rs") if (dst / sub).exists() else []:
            f.write_text(adapt_source(f.read_text()))
    lib = (dst / "tests" / "lib.rs").read_text()
    decls = {m[2]: m[0].replace("pub(crate) mod", "mod") for m in MOD_DECL.finditer(lib)}
    return dst / "tests", MOD_DECL.sub("", lib), decls


# ------------------------------------------------------------------ dependencies ---

DEPS = BUILD / "libstd-deps"
DEPS_TARGET = BUILD / "libstd-deps-target"
# The tests' dev-dependencies (`<crate>/Cargo.toml`), features unified as in a workspace build.
DEPS_TOML = """[package]
name = "minirust-libstd-deps"
version = "0.0.0"
edition = "2024"

[dependencies]
rand = { version = "=0.9.2", default-features = false, features = ["alloc"] }
rand_xorshift = { version = "=0.4.0", default-features = false }
# Not a direct dependency: pinned to library/Cargo.lock's version (cargo would pick the newest).
rand_core = { version = "=0.9.3", default-features = false }
"""


def build_deps(minimize: Path, env: dict[str, str]) -> list[str]:
    """Build `rand` and `rand_xorshift` with `minimize` as rustc (as `exportlib.build_deps`
    builds `intrinsics`); every fetched package must have the version and checksum of the
    vendored `library/Cargo.lock`. Returns the `--extern`/`-L` flags."""
    (DEPS / "src").mkdir(parents=True, exist_ok=True)
    (DEPS / "Cargo.toml").write_text(DEPS_TOML)
    (DEPS / "src" / "lib.rs").write_text("")
    denv = dict(env, RUSTC=str(minimize), MINIMIZE_BE_RUSTC="1", CARGO_TARGET_DIR=str(DEPS_TARGET))
    out = subprocess.run(["cargo", "check", "--message-format=json"], cwd=DEPS, env=denv,
                         check=True, stdout=subprocess.PIPE, text=True).stdout
    upstream = {(p["name"], p["version"]): p.get("checksum")
                for p in tomllib.loads((LIBRARY / "Cargo.lock").read_text())["package"]}
    for p in tomllib.loads((DEPS / "Cargo.lock").read_text())["package"]:
        if p["name"] == "minirust-libstd-deps":
            continue
        if upstream.get((p["name"], p["version"]), "missing") != p.get("checksum"):
            sys.exit(f"error: {p['name']} {p['version']} is not pinned by library/Cargo.lock")
    flags, dirs = [], set()
    for line in out.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        if msg.get("reason") != "compiler-artifact" or "lib" not in msg["target"]["kind"]:
            continue
        name = msg["target"]["name"].replace("-", "_")
        for fn in msg["filenames"]:
            dirs.add(str(Path(fn).parent))
            if name in ("rand", "rand_xorshift") and fn.endswith(".rmeta"):
                flags += ["--extern", f"{name}={fn}"]
    if len([f for f in flags if f.startswith(("rand=", "rand_xorshift="))]) != 2:
        sys.exit("error: could not find the built rand/rand_xorshift crates")
    return flags + [x for d in sorted(dirs) for x in ("-L", f"dependency={d}")]


# ------------------------------------------------------------------ listing ---

BENCH_REASON = ("#[bench]: needs libtest's Bencher; compiled out without the harness, so a "
                "per-test program cannot call it")
MARKER = re.compile(r'name: test::StaticTestName\("([^"]+)"\),\s*ignore: (true|false),'
                    r'.*?should_panic: test::ShouldPanic::(\w+)', re.S)


def crate_root(root: str, decls: dict[str, str], helpers: list[str], mod: str | None) -> str:
    """The crate root for the tests of `mod` (None: the root's own tests): the root's items,
    the helper modules and `mod` itself."""
    keep = [d for m, d in decls.items() if m in helpers or m == mod]
    return root + "\n" + "".join(keep)


def list_tests(dst: Path, src: str, mod: str | None, lister: list[str],
               env: dict[str, str]) -> tuple[list[dict], str]:
    """The tests of module `mod` in the crate root `src`, from rustc's test expansion (`lister`:
    `minimize` as rustc with the dependencies, so that `rand` resolves)."""
    name = f"__minirust_list_{mod or 'root'}.rs"
    (dst / name).write_text(src)
    p = subprocess.run([*lister, "--test", "--cfg", "minirust_list", "-Zunpretty=expanded", name],
                       cwd=dst, env=dict(env, MINIMIZE_BE_RUSTC="1"), capture_output=True,
                       text=True, timeout=600)
    if p.returncode != 0 and "StaticTestName" not in p.stdout:
        return [], xl.translation_cause(p.stderr)
    tests = []
    for m in MARKER.finditer(p.stdout):
        path = m[1]
        if (mod and not path.startswith(mod + "::")) or (not mod and "::" in path):
            continue
        # `#[bench]` functions are listed too (`testfn: test::StaticBenchFn`); without libtest's
        # harness they are compiled out, so a program cannot call them.
        kind = re.search(r"test::Static(Test|Bench|BenchAs\w*)Fn", p.stdout[m.end():])
        tests.append({"path": path, "ignore": m[2] == "true", "should_panic": m[3] != "No",
                      "bench": bool(kind) and kind[1] != "Test"})
    return tests, ""


# ------------------------------------------------------------------- export ---

MAIN = """
trait __MinirustTestResult {{ fn __minirust_check(self); }}
impl __MinirustTestResult for () {{ fn __minirust_check(self) {{}} }}
impl<E: core::fmt::Debug> __MinirustTestResult for Result<(), E> {{
    fn __minirust_check(self) {{ self.unwrap() }}
}}
fn main() {{ __MinirustTestResult::__minirust_check(crate::{path}()); }}
"""


def root_file(c: dict) -> str:
    """The name of a test's crate root in the adapted copy's `tests/`."""
    return "__minirust_" + re.sub(r"\W", "_", c["test_path"]) + ".rs"


def collect(lister: list[str], env: dict[str, str], flt: str | None) -> list[dict]:
    """Every test. Modules without tests are helpers (e.g. alloctests' `testing`) and stay in
    every crate root. Listing is cheap: every module is listed, the filter applies per test. The
    crate root of every test is written into the copy, the ones the filter leaves out included:
    `prepare` made a new copy, and the census (`feature_filter.py`) reads all of them."""
    cases = []
    for crate in CRATES:
        dst, root, decls = prepare(crate)
        first = {m: list_tests(dst, crate_root(root, decls, [], m), m, lister, env) for m in decls}
        helpers = [m for m, (t, err) in first.items() if not t and not err]
        for mod in [None, *[m for m in decls if m not in helpers]]:
            src = crate_root(root, decls, helpers, mod)
            tests, err = list_tests(dst, src, mod, lister, env)
            rel = f"{mod}.rs" if mod and (dst / f"{mod}.rs").exists() \
                else (f"{mod}/mod.rs" if mod else "lib.rs")
            source = str((LIBRARY / crate / "tests" / rel).relative_to(REPO))
            if err:
                if not flt or flt in f"{crate}/{mod or 'lib'}":
                    cases.append({"id": f"{crate}/{mod or 'lib'}", "suite": crate, "source": source,
                                  "skipped": True, "reason": f"test listing failed: {err}",
                                  "machine_flags": [], "expected": None})
                continue
            for t in tests:
                tid = f"{crate}/" + t["path"].replace("::", "/")
                if not (t["ignore"] or t["bench"]):
                    (dst / root_file({"test_path": t["path"]})).write_text(
                        src + MAIN.format(path=t["path"]))
                if flt and flt not in tid:
                    continue
                c = {"id": tid, "suite": crate, "source": source, "test_path": t["path"],
                     "should_panic": t["should_panic"], "rustc_flags": BASE_FLAGS,
                     "machine_flags": [], "adapted": True, "reason": ADAPTATION,
                     "oracle": "libtest: the test's assertions; #[should_panic]",
                     "expected": {"outcome": "abort" if t["should_panic"] else "stop"}}
                if t["ignore"]:
                    c["skipped"] = True
                    c["reason"] = "#[ignore] (under cfg(miri), as Miri runs the suite)"
                elif t["bench"]:
                    c["skipped"] = True
                    c["reason"] = BENCH_REASON
                cases.append(c)
    return cases


def export_one(c: dict, dep_flags: list[str], minimize: Path, env: dict[str, str],
               timeout: float, memory_gib: float, out: Path) -> dict:
    if c.get("skipped"):
        c["translation"] = "skipped"
        c["json"] = None
        return c
    dst = WORK / c["suite"] / "tests"
    tmp = BUILD / "minimize-out" / "libstd" / c["id"]
    tmp.mkdir(parents=True, exist_ok=True)
    cmd = [str(minimize), "--minimize-dump=json", *BASE_FLAGS, *dep_flags, "--out-dir", str(tmp),
           root_file(c)]
    return xl.translate(c, cmd, dst, env, out / "json" / (c["id"] + ".json"), out,
                        timeout, memory_gib)


def compare(e: dict) -> str | None:
    return xl.compare(e, stdout=False)


def mismatch_class(e: dict) -> str:
    ref = e["reference"]
    if why := xl.tool_mismatch(ref):
        return why
    if ref.get("outcome") == "timeout":
        return "minirun timeout"
    return "MiniRust semantics differ from the test's expectation"


SUITE = xl.Suite(
    name="miri-test-libstd", tag="libstd", oracle="libtest",
    resume_keys=("source", "test_path", "rustc_flags", "skipped"),
    compare=compare, mismatch_class=mismatch_class,
    manifest={
        "base_rustc_flags": BASE_FLAGS,
        "notes": ("One program per #[test] of coretests and alloctests (" + ADAPTATION + "). "
                  "Expected: stop, or abort for #[should_panic]; stdout is not compared."),
    })


def main() -> None:
    args = xl.suite_parser(__doc__, SUITE, minimize_timeout=300).parse_args()
    minimize, minirun = xl.built_tools(args.build)
    env = xl.env_base()
    if args.reference_only:
        return xl.rerun_references(SUITE, args, minirun, env)
    dep_flags = build_deps(minimize, env)
    xl.export(SUITE, args, lambda: collect([str(minimize), *BASE_FLAGS, *dep_flags], env, args.filter),
              lambda c: export_one(c, dep_flags, minimize, env, args.minimize_timeout,
                                   args.minimize_memory, args.out.resolve()), minirun, env)


if __name__ == "__main__":
    main()
