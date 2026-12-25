#!/usr/bin/env python3
"""Import check: every `.lean` file of the build's source directories must be in the main build.

`lake build` compiles only the modules reachable by imports from the roots declared in
`lakefile.toml` (the `roots`, else the `name`, of each `lean_lib`; the `root`, else the `name`,
of each `lean_exe`; `srcDir` defaults to "."), so a file nothing imports is never compiled and
can break unnoticed. This script follows the imports from the roots and reports, on stderr:

    not in the build: A.B (src/A/B.lean)      a file unreachable from every root
    missing module: X.Y (imported by src/..)  an import of our roots whose file does not exist
    missing module: X (root in lakefile.toml) a root module whose file does not exist
    wrong layer: A.B imports C.D (src/A/B.lean)  a library imports one above it (`LAYERS`)

Only the header of a file counts: the scan stops at the first line that is not blank, not a
comment, not `module`/`prelude` and not an import; an import line is, at the start of the line,
optional `public`, optional `meta`, `import`, optional `all`, then one module name (text after
the name is ignored). `--` comments and nested block comments `/- ... -/` are handled before and
between imports. Imports of modules that are not files of ours (Mathlib, Lean, Std, …) are
ignored. Prints `import check ok (N modules)` and exits 0 when there is nothing to report;
exits 1 otherwise.

    python3 -I scripts/check_imports.py
    python3 -I scripts/check_imports.py --root DIR    # check another tree (for tests)
    python3 -I scripts/check_imports.py --self-test   # run the built-in tests

Called by scripts/check_trusted.sh. scripts/rebuild_impact.py and scripts/parallel_build.py use its
functions to read the import graph.
"""

from __future__ import annotations

import argparse
import re
import sys
import tempfile
import tomllib
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z_][\w.]*)")
WORD_RE = re.compile(r"\s*(\w+)")


# What each library may import, itself included: README.md, "Layout". The examples show that the essential
# libraries suffice, so they import nothing optional but `MiniRustTools.Speed`, which can be used without the rest of its library.
LAYERS = {
    "MiniRustLean": {"MiniRustLean"},
    "MiniRustCore": {"MiniRustLean", "MiniRustCore"},
    "MiniRustEntry": {"MiniRustLean", "MiniRustCore", "MiniRustEntry"},
    "MiniRustTools.Speed": {"MiniRustLean", "MiniRustCore", "MiniRustTools.Speed"},
    "MiniRustTools": {"MiniRustLean", "MiniRustCore", "MiniRustEntry", "MiniRustTools", "MiniRustTools.Speed"},
    "MiniRustStd": {"MiniRustLean", "MiniRustCore", "MiniRustEntry", "MiniRustTools", "MiniRustTools.Speed", "MiniRustStd"},
    "Examples": {"MiniRustLean", "MiniRustCore", "MiniRustEntry", "MiniRustTools.Speed", "Examples"},
    "Harness": {"MiniRustLean", "Harness"},
}


def wrong_layer(files: dict[str, Path]) -> list[tuple[str, str]]:
    """The imports (module, imported module) that go against `LAYERS`."""
    lib = lambda m: next((k for k in LAYERS if m.startswith(k + ".")), m.split(".")[0])  # noqa: E731  (a part before its library)
    return [(m, i) for m, f in sorted(files.items()) if lib(m) in LAYERS
            for i in header_imports(f) if lib(i) in LAYERS and lib(i) not in LAYERS[lib(m)]]


def roots_and_files(root: Path) -> tuple[list[str], dict[str, Path]]:
    """The build's root modules and {module: source file} for every file in every srcDir.

    A file `src/A/B.lean` is the module `A.B`; a file `src/A.lean` is the module `A`."""
    data = tomllib.loads((root / "lakefile.toml").read_text())
    libs, exes = data.get("lean_lib", []), data.get("lean_exe", [])
    roots = [name for lib in libs for name in lib.get("roots") or [lib["name"]]]
    roots += [exe.get("root") or exe["name"] for exe in exes]
    files: dict[str, Path] = {}
    for entry in libs + exes:
        srcdir = root / entry.get("srcDir", ".")
        if not srcdir.is_dir():
            continue
        for f in sorted(srcdir.rglob("*.lean")):
            module = f.relative_to(srcdir).with_suffix("").as_posix().replace("/", ".")
            files[module] = f
    return roots, files


def without_comments(line: str, depth: int) -> tuple[str, int]:
    """The part of the line outside comments, and the block-comment depth at its end.

    `--` runs to the end of the line; `/- ... -/` nests. A `--` does not start while a block
    comment is open; a `/-` does not start after a `--` on the same line."""
    out: list[str] = []
    i = 0
    while i < len(line):
        if depth > 0:
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif line.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif line.startswith("--", i):
            break
        elif line.startswith("/-", i):
            depth = 1
            i += 2
        else:
            out.append(line[i])
            i += 1
    return "".join(out), depth


def header_imports(path: Path) -> list[str]:
    """The module names the header of `path` imports, in order (see the module docstring)."""
    imports: list[str] = []
    depth = 0
    for raw in path.read_text().splitlines():
        content, depth = without_comments(raw, depth)
        m = IMPORT_RE.match(content)
        if m:
            imports.append(m.group(1))
            continue
        word = WORD_RE.match(content)
        if not content.strip():
            continue
        if word and word.group(1) in ("module", "prelude"):
            continue
        break
    return imports


def importers(files: dict[str, Path]) -> dict[str, set[str]]:
    """{module: the modules of `files` that import it directly}."""
    users: dict[str, set[str]] = {m: set() for m in files}
    for m, f in files.items():
        for i in header_imports(f):
            if i in files:
                users[i].add(m)
    return users


def with_importers(start: set[str], users: dict[str, set[str]]) -> set[str]:
    """`start` and every module that imports one of them, directly or not."""
    seen: set[str] = set()
    todo = list(start)
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += users.get(m, ())
    return seen


def check(root: Path) -> tuple[list[tuple[str, Path]], set[tuple[str, Path]], list[str], dict[str, Path]]:
    """(unreachable modules, missing imports, missing roots, {module: file}) for the build at `root`.

    `unreachable` is sorted; `missing` holds (module, importing file) pairs; `missing_roots` is
    sorted. A root with no file is reported, and its imports (there are none to read) mean the
    modules under it are unreachable."""
    roots, files = roots_and_files(root)
    prefixes = {r.split(".")[0] for r in roots}
    missing_roots = sorted(r for r in dict.fromkeys(roots) if r not in files)
    visited: set[str] = set()
    queue = [r for r in dict.fromkeys(roots) if r in files]
    missing: set[tuple[str, Path]] = set()
    while queue:
        module = queue.pop()
        if module in visited:
            continue
        visited.add(module)
        f = files.get(module)
        if f is None:
            continue
        for imp in header_imports(f):
            if imp in files:
                if imp not in visited:
                    queue.append(imp)
            elif imp.split(".")[0] in prefixes:
                missing.add((imp, f))
    unreachable = [(m, f) for m, f in sorted(files.items()) if m not in visited]
    return unreachable, missing, missing_roots, files


def _make(root: Path, lakefile: str, files: list[tuple[str, str]]) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    (root / "lakefile.toml").write_text(lakefile)
    for rel, content in files:
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content)
    return root


def self_test() -> None:
    lib = '[[lean_lib]]\nname = "A"\nsrcDir = "src"\n'
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        # All reachable; imports that are not files of ours (Mathlib, Std) are ignored.
        r = _make(d / "t1", lib, [
            ("src/A.lean", "import Mathlib.Data.List.Basic\nimport Std.Data\nimport A.B\n"),
            ("src/A/B.lean", "import A.C\n"),
            ("src/A/C.lean", "def c := 0\n"),
        ])
        unreach, missing, missing_roots, files = check(r)
        assert not unreach and not missing and not missing_roots and len(files) == 3
        # One unreachable module.
        r = _make(d / "t2", lib, [
            ("src/A.lean", "import A.B\n"),
            ("src/A/B.lean", "def b := 0\n"),
            ("src/A/Orphan.lean", "def o := 0\n"),
        ])
        assert check(r)[0] == [("A.Orphan", r / "src/A/Orphan.lean")]
        # A module reachable only through a lean_exe root.
        r = _make(d / "t3", '[[lean_exe]]\nname = "app"\nsrcDir = "src"\nroot = "App.Main"\n', [
            ("src/App/Main.lean", "import Lib.Deep\n"),
            ("src/Lib/Deep.lean", "def deep := 0\n"),
        ])
        assert check(r)[0] == [] and check(r)[1] == set() and check(r)[2] == []
        # An import inside a block comment (plain and nested) does not count.
        r = _make(d / "t4", lib, [
            ("src/A.lean", "/- import A.Orphan -/\n/- /- import A.Orphan -/ -/\nimport A.B\n"),
            ("src/A/B.lean", "def b := 0\n"),
            ("src/A/Orphan.lean", "def o := 0\n"),
        ])
        assert check(r)[0] == [("A.Orphan", r / "src/A/Orphan.lean")]
        # An import after the first declaration does not count.
        r = _make(d / "t5", lib, [
            ("src/A.lean", "import A.B\ndef x := 0\nimport A.Orphan\n"),
            ("src/A/B.lean", "def b := 0\n"),
            ("src/A/Orphan.lean", "def o := 0\n"),
        ])
        assert check(r)[0] == [("A.Orphan", r / "src/A/Orphan.lean")]
        # Any other line ends the header: an import after `#eval` does not count.
        r = _make(d / "t6", lib, [
            ("src/A.lean", "import A.B\n#eval 1\nimport A.Orphan\n"),
            ("src/A/B.lean", "def b := 0\n"),
            ("src/A/Orphan.lean", "def o := 0\n"),
        ])
        assert check(r)[0] == [("A.Orphan", r / "src/A/Orphan.lean")]
        # `public import` and `meta import` count.
        r = _make(d / "t7", lib, [
            ("src/A.lean", "public import A.B\nmeta import A.C\n"),
            ("src/A/B.lean", "def b := 0\n"),
            ("src/A/C.lean", "def c := 0\n"),
        ])
        assert check(r)[0] == [] and check(r)[1] == set()
        # An import of our roots whose file does not exist is an error (B.Other is not ours).
        r = _make(d / "t8", lib, [("src/A.lean", "import A.NoSuch\nimport B.Other\n")])
        assert check(r)[0] == [] and check(r)[1] == {("A.NoSuch", r / "src/A.lean")}
        # A root whose file does not exist is an error; its subtree is unreachable.
        r = _make(d / "t9", lib, [("src/A/B.lean", "def b := 0\n")])
        assert check(r)[0] == [("A.B", r / "src/A/B.lean")] and check(r)[2] == ["A"]
        # The core may import the semantics, not the optional tools.
        r = _make(d / "t10", '[[lean_lib]]\nname = "MiniRustCore"\nsrcDir = "src"\n', [
            ("src/MiniRustCore.lean", "import MiniRustLean.Interp\nimport MiniRustTools.Calls.Steps\n"),
        ])
        assert wrong_layer(check(r)[3]) == [("MiniRustCore", "MiniRustTools.Calls.Steps")]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent,
                    help="the tree to check (default: this repository)")
    ap.add_argument("--self-test", action="store_true", help="run the built-in tests")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        print("self-test ok")
        return
    root = args.root
    unreachable, missing, missing_roots, files = check(root)
    for module, f in unreachable:
        print(f"not in the build: {module} ({f.relative_to(root)})", file=sys.stderr)
    for module, f in sorted(missing):
        print(f"missing module: {module} (imported by {f.relative_to(root)})", file=sys.stderr)
    for module in missing_roots:
        print(f"missing module: {module} (root in lakefile.toml)", file=sys.stderr)
    layer = wrong_layer(files)
    for module, imported in layer:
        print(f"wrong layer: {module} imports {imported} ({files[module].relative_to(root)})", file=sys.stderr)
    if unreachable or missing or missing_roots or layer:
        sys.exit(1)
    print(f"import check ok ({len(files)} modules)")


if __name__ == "__main__":
    main()
