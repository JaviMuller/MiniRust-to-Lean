#!/usr/bin/env python3
"""Re-create the vendored upstream snapshots from PINS.toml.

  python3 -I scripts/vendor_upstream.py                 # everything, in PINS.toml order
  python3 -I scripts/vendor_upstream.py miri-test-libstd  # only some sources
                                                        # (`rust` also re-does `backtrace`,
                                                        #  which lives inside its library/ copy)

Uses blobless clones in build/vendor/ (file contents are only downloaded for the paths that are
copied) and `git archive <commit>:<path>`, so the copies are byte-exact. To bump a pin: edit
PINS.toml, run this, export and run every suite again, and record the bump in
docs/DECISIONS.md. Keep [rust].commit equal to the commit of MiniRust's pinned nightly
(`rustc +<nightly> -vV | grep commit-hash`). Needs git and python3 >= 3.11.
"""

from __future__ import annotations

import argparse
import io
import shutil
import subprocess
import tarfile
import tomllib
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
WORK = REPO / "build" / "vendor"


def git(*args: str, **kw) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], check=True, **kw)


def vendor(name: str, pin: dict) -> None:
    src = WORK / name
    if not (src / ".git").exists():
        WORK.mkdir(parents=True, exist_ok=True)
        git("clone", "--filter=blob:none", "--no-checkout", pin["repo"], str(src))
    commit = pin["commit"]
    if subprocess.run(["git", "-C", str(src), "cat-file", "-e", f"{commit}^{{commit}}"]).returncode:
        git("-C", str(src), "fetch", "--filter=blob:none", "origin", commit)
    for copy in pin["copy"]:
        frm, to = copy["from"], REPO / copy["to"]
        print(f"vendoring {name} @ {commit[:9]}: {frm} -> {copy['to']}")
        kind = subprocess.run(["git", "-C", str(src), "cat-file", "-t",
                               commit if frm == "." else f"{commit}:{frm}"],
                              check=True, capture_output=True, text=True).stdout.strip()
        if to.is_dir() and not to.is_symlink():
            shutil.rmtree(to)
        elif to.exists() or to.is_symlink():
            to.unlink()
        if kind == "blob":
            to.parent.mkdir(parents=True, exist_ok=True)
            to.write_bytes(git("-C", str(src), "cat-file", "blob", f"{commit}:{frm}",
                               capture_output=True).stdout)
        else:
            tree = commit if frm == "." else f"{commit}:{frm}"
            data = git("-C", str(src), "archive", "--format=tar", tree, capture_output=True).stdout
            to.mkdir(parents=True, exist_ok=True)
            with tarfile.open(fileobj=io.BytesIO(data)) as tar:
                tar.extractall(to, filter="tar")


def main() -> None:
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    sources = [k for k, v in pins.items() if isinstance(v, dict) and "copy" in v]
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("sources", nargs="*", metavar="SOURCE", help=f"default: all of {', '.join(sources)}")
    wanted = ap.parse_args().sources or list(sources)
    if unknown := sorted(set(wanted) - set(sources)):
        ap.error(f"unknown source {', '.join(unknown)}; known: {', '.join(sources)}")
    if "rust" in wanted and "backtrace" not in wanted:
        wanted.insert(wanted.index("rust") + 1, "backtrace")
    for name in sources:  # keep PINS.toml order (backtrace after rust)
        if name in wanted:
            vendor(name, pins[name])
    print("done; review with: git status --short | head")


if __name__ == "__main__":
    main()
