#!/usr/bin/env python3
"""Tests for scripts/take_build.py, on two small fake trees (no Lean, no Lake needed).

Run with: python3 -I scripts/tests/test_take_build.py
"""

import contextlib
import importlib.util
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
TAKE_BUILD = HERE.parent / "take_build.py"


def load_take_build():
    spec = importlib.util.spec_from_file_location("take_build", TAKE_BUILD)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


take_build = load_take_build()


def git(tree: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=tree, check=True, capture_output=True)


def git_commit(tree: Path, *paths: str) -> None:
    identity = ["-c", "user.name=take-build-test", "-c", "user.email=take-build@test"]
    git(tree, *identity, "add", *paths)
    git(tree, *identity, "commit", "-m", "take-build test")


def lean(tree: Path, mod: str, text: str = "def main : Unit := pure ()\n") -> None:
    p = tree / "src" / f"{mod}.lean"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)


def products(tree: Path, mod: str, tag: str, *, olean: str | None = None,
             with_ir: bool = True, with_ilean: bool = True) -> None:
    """Write the fake build products of mod in tree, with tag in the content of each file."""
    name = mod.rsplit("/", 1)[-1]
    base = mod.rsplit("/", 1)[0] if "/" in mod else ""
    lean_root = tree / ".lake" / "build" / "lib" / "lean"
    ir_root = tree / ".lake" / "build" / "ir"
    lib = lean_root / base if base else lean_root
    lib.mkdir(parents=True, exist_ok=True)
    if with_ilean:
        (lib / f"{name}.ilean").write_bytes(b"i" * 4)
        (lib / f"{name}.ilean.hash").write_bytes(f"ih:{tag}".encode())
    (lib / f"{name}.olean").write_bytes(f"olean:{olean if olean is not None else tag}".encode())
    (lib / f"{name}.olean.hash").write_bytes(f"h:{tag}".encode())
    (lib / f"{name}.trace").write_bytes(f"t:{tag}".encode())
    if with_ir:
        ir = ir_root / base if base else ir_root
        ir.mkdir(parents=True, exist_ok=True)
        (ir / f"{name}.c").write_bytes(f"c:{tag}".encode())
        (ir / f"{name}.c.hash").write_bytes(f"ch:{tag}".encode())
        (ir / f"{name}.setup.json").write_bytes(b"{}")


def run(src: Path, dst: Path, *extra: str) -> tuple[int, str]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = take_build.main([str(src), str(dst), "--no-lake", *extra])
    return rc, buf.getvalue()


class TakeBuildTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        root = Path(self._tmp.name)
        self.src = root / "src-tree"
        self.dst = root / "dst-tree"
        self.src.mkdir()
        (self.dst / "src").mkdir(parents=True)
        git(self.dst, "init", "-q")

    def lib(self, tree: Path) -> Path:
        return tree / ".lake" / "build" / "lib" / "lean"

    def ir(self, tree: Path) -> Path:
        return tree / ".lake" / "build" / "ir"

    def test_counts(self):
        for m in ("Same", "Copied", "Differs", "NotBuilt", "Lang/Expr"):
            lean(self.src, m)
            lean(self.dst, m)
        lean(self.dst, "Differs", "def main : Unit := pure (1)\n")  # different source
        products(self.src, "Same", tag="s", olean="src")  # same hash+trace, olean differs
        products(self.dst, "Same", tag="s", olean="dst")
        products(self.src, "Copied", tag="s")  # same source, different products
        products(self.dst, "Copied", tag="d")
        products(self.src, "Lang/Expr", tag="s")  # nested module, copied
        products(self.dst, "Lang/Expr", tag="d")
        products(self.dst, "NotBuilt", tag="d")  # nothing built in the source tree
        git_commit(self.dst, *[f"src/{m}.lean"
                               for m in ("Same", "Copied", "Differs", "NotBuilt", "Lang/Expr")])

        rc, out = run(self.src, self.dst)
        self.assertEqual(rc, 0)
        self.assertIn("source differs: Differs", out)
        self.assertIn("not built in source tree: NotBuilt", out)
        self.assertIn("copied: Copied", out)
        self.assertIn("copied: Lang/Expr", out)
        self.assertNotIn("copied: Same", out)
        self.assertIn("copied 2, same 1, differs 1, not built 1", out)
        lib = self.lib(self.dst)
        self.assertEqual((lib / "Copied.olean").read_bytes(), b"olean:s")
        self.assertEqual((lib / "Copied.olean.hash").read_bytes(), b"h:s")
        self.assertEqual((lib / "Copied.trace").read_bytes(), b"t:s")
        self.assertEqual((self.ir(self.dst) / "Copied.c").read_bytes(), b"c:s")
        self.assertEqual((lib / "Lang" / "Expr.olean").read_bytes(), b"olean:s")

    def test_call_vs_callheap(self):
        lean(self.src, "Call")
        lean(self.src, "CallHeap")
        lean(self.dst, "Call")
        lean(self.dst, "CallHeap")
        products(self.src, "Call", tag="s")
        products(self.src, "CallHeap", tag="s")
        products(self.dst, "Call", tag="d")  # Call will be copied
        # CallHeap stays: same source and same hash+trace, but a marked olean proves it is
        # untouched when Call is copied (CallHeap.olean is not a file of Call)
        products(self.dst, "CallHeap", tag="s", olean="dst-marked")
        git_commit(self.dst, "src/Call.lean", "src/CallHeap.lean")

        rc, out = run(self.src, self.dst)
        self.assertEqual(rc, 0)
        self.assertIn("copied 1, same 1, differs 0, not built 0", out)
        lib = self.lib(self.dst)
        self.assertEqual((lib / "Call.olean").read_bytes(), b"olean:s")
        self.assertEqual((lib / "CallHeap.olean").read_bytes(), b"olean:dst-marked")

    def test_trace_nobuild_removed_and_lock_not_copied(self):
        lean(self.src, "Call")
        lean(self.dst, "Call")
        products(self.src, "Call", tag="s")
        products(self.dst, "Call", tag="d")
        self.lib(self.src).joinpath("Call.trace.nobuild").write_bytes(b"src-nobuild")
        self.lib(self.src).joinpath("Call.lock").write_bytes(b"src-lock")
        self.lib(self.dst).joinpath("Call.trace.nobuild").write_bytes(b"dst-nobuild")
        self.lib(self.dst).joinpath("Call.lock").write_bytes(b"dst-lock")
        git_commit(self.dst, "src/Call.lean")

        rc, out = run(self.src, self.dst)
        self.assertEqual(rc, 0)
        lib = self.lib(self.dst)
        self.assertFalse((lib / "Call.trace.nobuild").exists())  # stale one deleted, src one not copied
        self.assertEqual((lib / "Call.lock").read_bytes(), b"dst-lock")  # locks are never copied
        self.assertEqual((lib / "Call.trace").read_bytes(), b"t:s")

    def test_ir_missing_in_source(self):
        lean(self.src, "Call")
        lean(self.dst, "Call")
        products(self.src, "Call", tag="s", with_ir=False)
        products(self.dst, "Call", tag="d", with_ir=True)  # destination has ir products
        git_commit(self.dst, "src/Call.lean")

        rc, out = run(self.src, self.dst)
        self.assertEqual(rc, 0)
        self.assertIn("copied 1, same 0, differs 0, not built 0", out)
        self.assertEqual((self.lib(self.dst) / "Call.olean").read_bytes(), b"olean:s")
        self.assertEqual((self.ir(self.dst) / "Call.c").read_bytes(), b"c:d")  # untouched

    def test_mtime_kept(self):
        lean(self.src, "Call")
        lean(self.dst, "Call")
        products(self.src, "Call", tag="s")
        products(self.dst, "Call", tag="d")
        git_commit(self.dst, "src/Call.lean")
        os.utime(self.lib(self.src) / "Call.olean", (1_000_000_000, 1_000_000_000))

        rc, out = run(self.src, self.dst)
        self.assertEqual(rc, 0)
        self.assertEqual(int((self.lib(self.dst) / "Call.olean").stat().st_mtime), 1_000_000_000)

    def test_dry_run_writes_nothing(self):
        lean(self.src, "Call")
        lean(self.dst, "Call")
        products(self.src, "Call", tag="s")
        products(self.dst, "Call", tag="d")
        self.lib(self.dst).joinpath("Call.trace.nobuild").write_bytes(b"dst-nobuild")
        git_commit(self.dst, "src/Call.lean")
        before = {str(p.relative_to(self.dst)): p.read_bytes()
                  for p in self.dst.rglob("*") if p.is_file()}

        rc, out = run(self.src, self.dst, "--dry-run")
        self.assertEqual(rc, 0)
        self.assertIn("copied: Call", out)
        self.assertIn("copied 1, same 0, differs 0, not built 0", out)
        after = {str(p.relative_to(self.dst)): p.read_bytes()
                 for p in self.dst.rglob("*") if p.is_file()}
        self.assertEqual(before, after)  # nothing written, nothing deleted, no temp files

    def test_same_tree_gives_exit_2(self):
        lean(self.src, "Call")
        lean(self.dst, "Call")
        git_commit(self.dst, "src/Call.lean")
        buf = io.StringIO()
        with contextlib.redirect_stderr(buf):
            rc = take_build.main([str(self.src), str(self.src), "--no-lake"])
        self.assertEqual(rc, 2)
        self.assertIn("same tree", buf.getvalue())
        # the same directory given twice under different spellings
        cwd = os.getcwd()
        try:
            os.chdir(self.src)
            with contextlib.redirect_stderr(io.StringIO()):
                rc = take_build.main([".", str(self.src), "--no-lake"])
        finally:
            os.chdir(cwd)
        self.assertEqual(rc, 2)
        # a tree without src/
        empty = self.src / "no-src-here"
        empty.mkdir()
        for argv in ([str(empty), str(self.dst)], [str(self.src), str(empty)]):
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(take_build.main(argv + ["--no-lake"]), 2)

    def test_copied_files_are_independent(self):
        lean(self.src, "Call")
        lean(self.dst, "Call")
        products(self.src, "Call", tag="s")
        products(self.dst, "Call", tag="d")
        git_commit(self.dst, "src/Call.lean")
        rc, out = run(self.src, self.dst)
        self.assertEqual(rc, 0)
        s = self.lib(self.src) / "Call.olean"
        d = self.lib(self.dst) / "Call.olean"
        self.assertFalse(d.is_symlink())
        self.assertNotEqual(s.stat().st_ino, d.stat().st_ino)  # no hard link
        d.write_bytes(b"changed")
        self.assertEqual(s.read_bytes(), b"olean:s")

    def test_trace_copied_last(self):
        lean(self.src, "Call")
        lean(self.dst, "Call")
        products(self.src, "Call", tag="s")
        products(self.dst, "Call", tag="d")
        git_commit(self.dst, "src/Call.lean")

        with mock.patch.object(take_build, "copy_file", wraps=take_build.copy_file) as m:
            rc, out = run(self.src, self.dst)
        self.assertEqual(rc, 0)
        names = [c.args[1].name for c in m.call_args_list]
        self.assertEqual(names, ["Call.c", "Call.c.hash", "Call.setup.json", "Call.ilean", "Call.ilean.hash", "Call.olean",
                                 "Call.olean.hash", "Call.trace"])

    def test_interrupted_copy_leaves_module_stale(self):
        lean(self.src, "Call")
        lean(self.dst, "Call")
        products(self.src, "Call", tag="s", with_ir=False)
        products(self.dst, "Call", tag="d", with_ir=False)  # the destination has its own trace
        git_commit(self.dst, "src/Call.lean")

        def boom(srcp, dstp):
            raise OSError("simulated crash")

        with mock.patch.object(take_build, "copy_file", side_effect=boom):
            with self.assertRaises(OSError):
                run(self.src, self.dst)
        lib = self.lib(self.dst)
        self.assertFalse((lib / "Call.trace").exists())  # stale trace deleted, new one not copied
        self.assertEqual((lib / "Call.olean").read_bytes(), b"olean:d")  # first copy failed
        self.assertEqual(sorted(p.name for p in lib.iterdir()),
                         ["Call.ilean", "Call.ilean.hash", "Call.olean", "Call.olean.hash"])


if __name__ == "__main__":
    unittest.main()
