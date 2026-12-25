#!/usr/bin/env python3
"""Copy the build products of modules with identical source from another built worktree.

After a merge, the Lean sources of the destination tree are often identical to those of
another worktree that is already built, so this script copies each such module's build
products from the source tree into the destination's .lake/build instead of rebuilding
them (a full build takes hours).

Each module tracked in the destination (`git ls-files 'src/*.lean'`) is counted exactly
once:
  same       its .olean.hash and .trace are byte-identical in both trees; nothing is copied
  copied     otherwise: all of the module's build products are copied, in
             .lake/build/lib/lean and .lake/build/ir (ir may have no files for a module)
  differs    its source is missing in the source tree or has different bytes; Lake will
             rebuild it, nothing is copied
  not built  the source tree has no build products for it (no .olean.hash or .trace)

Oleans are not byte-reproducible: two builds of the same source do not in general
produce byte-identical oleans, nor byte-identical .olean.hash and .trace files. The byte
comparison of .olean.hash and .trace only identifies the modules whose products are
already known to be identical; every other module, not only ones missing in the
destination, must therefore be copied wholesale.

The products of a module are the files in its build directory whose name is the module's
last component followed by a dot (Call.olean, Call.olean.hash, Call.trace, Call.c, ...);
CallHeap.olean is not a product of Call. Files ending in .lock or .trace.nobuild are
never copied, and a stale <module>.trace.nobuild left in the destination is deleted when
the module is copied.

Copies keep the modification time (shutil.copy2) and are atomic per file: copy to a
temporary name in the destination directory, then os.replace. No hard links or symlinks
are created: the two trees are changed independently afterwards. The module's .trace
file is copied last, after any stale copy in the destination is deleted, so that an
interrupted copy leaves the module stale, never wrongly fresh.

Usage:
  python3 -I scripts/take_build.py SRC_TREE [DST_TREE] [--dry-run] [--no-lake]

SRC_TREE is a built worktree of the same or a newer proof layer (copying from an older one replaces
fresh products by stale ones); DST_TREE defaults to the repository containing this
script. Prints one line per differing, not-built or copied module, then
`copied N, same N, differs N, not built N`, and unless --dry-run or --no-lake checks
with `lake build --no-build` in DST_TREE that nothing is stale (`nothing stale`, exit
0; otherwise the last 15 lines of Lake's output, `stale modules remain`, exit 1).
--dry-run prints the same lines and counts and writes nothing.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKIP = (".lock", ".trace.nobuild")  # never copied


def fail(msg: str) -> int:
    print(f"take_build: {msg}", file=sys.stderr)
    return 2


def roots(tree: Path) -> tuple[Path, Path]:
    """(lib/lean, ir) under tree/.lake/build: the two roots of a module's build products."""
    return tree / ".lake" / "build" / "lib" / "lean", tree / ".lake" / "build" / "ir"


def last(mod: str) -> str:
    return mod.rsplit("/", 1)[-1]


def sub(mod: str) -> str:
    """The module's directory under a build root, without its last component."""
    return mod.rsplit("/", 1)[0] if "/" in mod else ""


def list_modules(dst: Path) -> list[str]:
    """The destination's modules, relative to src/ without the .lean suffix."""
    r = subprocess.run(["git", "ls-files", "-z", "--", "src/*.lean"], cwd=dst,
                       capture_output=True, check=True)
    mods = [s[len("src/"):-len(".lean")] for s in r.stdout.decode("utf-8").split("\0")
            if s.startswith("src/") and s.endswith(".lean")]
    return sorted(set(mods))


def module_dir(root: Path, mod: str) -> Path:
    """The module's directory under a build root."""
    subd = sub(mod)
    return root / subd if subd else root


def module_files(root: Path, mod: str) -> list[Path]:
    """The module's build products in root, in copy order: sorted, the .trace file last."""
    name = last(mod) + "."
    d = module_dir(root, mod)
    if not d.is_dir():
        return []
    files = [f for f in sorted(d.iterdir()) if f.is_file() and f.name.startswith(name)
             and not f.name.endswith(SKIP)]
    trace = name + "trace"
    return [f for f in files if f.name != trace] + [f for f in files if f.name == trace]


def copy_file(src: Path, dst: Path) -> None:
    """Copy src to dst, atomically, keeping the modification time, as an independent file."""
    dst.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=str(dst.parent), prefix=dst.name + ".")
    os.close(fd)
    try:
        shutil.copy2(src, tmp)
        os.replace(tmp, dst)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def copy_module(src_roots: tuple[Path, Path], dst_roots: tuple[Path, Path], mod: str) -> None:
    """Copy all of the module's build products into the destination tree; the .trace file last.

    The old .trace is deleted before anything is copied, and ir comes before lib/lean (which has the
    .trace), so that an interrupted copy leaves the module stale, never wrongly fresh."""
    for dst_root in dst_roots:
        for suffix in (".trace", ".trace.nobuild"):
            (module_dir(dst_root, mod) / (last(mod) + suffix)).unlink(missing_ok=True)
    for src_root, dst_root in reversed(list(zip(src_roots, dst_roots))):
        for f in module_files(src_root, mod):
            copy_file(f, module_dir(dst_root, mod) / f.name)


def same_bytes(a: Path, b: Path) -> bool:
    return a.read_bytes() == b.read_bytes()


def decide(src: Path, dst: Path, mod: str) -> str:
    """'differs', 'not built', 'same' or 'copy' for one module."""
    src_lean = src / "src" / f"{mod}.lean"
    dst_lean = dst / "src" / f"{mod}.lean"
    if not src_lean.is_file() or not dst_lean.is_file() or not same_bytes(src_lean, dst_lean):
        return "differs"
    name = last(mod)
    src_lib = module_dir(src / ".lake" / "build" / "lib" / "lean", mod)
    dst_lib = module_dir(dst / ".lake" / "build" / "lib" / "lean", mod)
    src_hash = src_lib / (name + ".olean.hash")
    src_trace = src_lib / (name + ".trace")
    if not src_hash.is_file() or not src_trace.is_file():
        return "not built"
    dst_hash = dst_lib / (name + ".olean.hash")
    dst_trace = dst_lib / (name + ".trace")
    if (dst_hash.is_file() and dst_trace.is_file()
            and same_bytes(dst_hash, src_hash) and same_bytes(dst_trace, src_trace)):
        return "same"
    return "copy"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("src_tree", help="built worktree to take the build products from")
    ap.add_argument("dst_tree", nargs="?", default=None,
                    help="destination tree (default: the repository containing this script)")
    ap.add_argument("--dry-run", action="store_true", help="print what would be done, write nothing")
    ap.add_argument("--no-lake", action="store_true",
                    help="skip the final `lake build --no-build` check")
    args = ap.parse_args(argv)

    src = Path(args.src_tree).resolve()
    dst = Path(args.dst_tree).resolve() if args.dst_tree is not None else ROOT
    if src == dst:
        return fail(f"source and destination are the same tree: {src}")
    for tree, who in ((src, "source"), (dst, "destination")):
        if not (tree / "src").is_dir():
            return fail(f"no src/ directory in {who} tree: {tree}")

    src_roots, dst_roots = roots(src), roots(dst)
    counts = {"copied": 0, "same": 0, "differs": 0, "not built": 0}
    try:
        mods = list_modules(dst)
    except (subprocess.CalledProcessError, OSError) as e:
        return fail(f"git ls-files failed in {dst}: {e}")
    for mod in mods:
        cat = decide(src, dst, mod)
        if cat == "differs":
            counts["differs"] += 1
            print(f"source differs: {mod}")
        elif cat == "not built":
            counts["not built"] += 1
            print(f"not built in source tree: {mod}")
        elif cat == "same":
            counts["same"] += 1
        else:
            counts["copied"] += 1
            print(f"copied: {mod}")
            if not args.dry_run:
                copy_module(src_roots, dst_roots, mod)
    print(f"copied {counts['copied']}, same {counts['same']}, differs {counts['differs']}, "
          f"not built {counts['not built']}")
    if args.dry_run or args.no_lake:
        return 0
    r = subprocess.run(["lake", "build", "--no-build"], cwd=dst, capture_output=True, text=True)
    out = r.stdout + r.stderr
    if r.returncode == 0:
        print("nothing stale")
        return 0
    print("\n".join(out.splitlines()[-15:]))
    print("stale modules remain")
    return 1


if __name__ == "__main__":
    sys.exit(main())
