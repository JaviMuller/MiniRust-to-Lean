#!/usr/bin/env python3
"""Install and verify the pinned Rust toolchain ([rust_toolchain] in PINS.toml).

  python3 -I scripts/setup_toolchain.py          # install if needed, then verify
  python3 -I scripts/setup_toolchain.py --check  # verify only

The Rust compiler is not vendored. rustup downloads the exact, immutable nightly that PINS.toml
names, with the components minimize needs (rustc-dev, rust-src, llvm-tools, rustfmt) and Miri.
This script installs them explicitly, because our scripts select the toolchain through
RUSTUP_TOOLCHAIN, which bypasses the component list in rust-toolchain.toml. It then checks that
the installed rustc was built from the pinned commit, and that the channel manifest it was
installed from has the pinned hashes.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tomllib
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="verify only, install nothing")
    args = ap.parse_args()
    pins = tomllib.loads((REPO / "PINS.toml").read_text())
    tc = pins["rust_toolchain"]
    with open(REPO / "upstream" / "minirust" / "rust-toolchain.toml", "rb") as f:
        minirust = tomllib.load(f)["toolchain"]
    errors = []
    if minirust["channel"] != tc["channel"]:
        errors.append(f"PINS.toml channel {tc['channel']} != MiniRust's rust-toolchain.toml {minirust['channel']}")
    missing = set(minirust.get("components", [])) - set(tc["components"])
    if missing:
        errors.append(f"components required by MiniRust but not pinned: {sorted(missing)}")

    if not args.check:
        subprocess.run(["rustup", "toolchain", "install", tc["channel"], "--profile", "minimal",
                        "--no-self-update",
                        "--component", ",".join(tc["components"])], check=True)

    env = dict(os.environ, RUSTUP_TOOLCHAIN=tc["channel"])
    vv = subprocess.run(["rustc", "-vV"], env=env, check=True, capture_output=True, text=True).stdout
    info = dict(line.split(": ", 1) for line in vv.splitlines() if ": " in line)
    if info.get("commit-hash") != tc["commit"]:
        errors.append(f"rustc commit {info.get('commit-hash')} != pinned {tc['commit']}")
    if info.get("host") != tc["host"]:
        print(f"note: host is {info.get('host')}, hashes are pinned for {tc['host']}; skipping hash check")
    else:
        sysroot = subprocess.run(["rustc", "--print", "sysroot"], env=env, check=True,
                                 capture_output=True, text=True).stdout.strip()
        with open(Path(sysroot) / "lib" / "rustlib" / "multirust-channel-manifest.toml", "rb") as f:
            manifest = tomllib.load(f)
        for pkg, want in tc["xz_hash"].items():
            target = manifest["pkg"][pkg]["target"]
            got = (target.get(tc["host"]) or target.get("*") or {}).get("xz_hash")
            if got != want:
                errors.append(f"{pkg}: channel manifest hash {got} != pinned {want}")
        comps = (Path(sysroot) / "lib" / "rustlib" / "components").read_text().split()
        for c in tc["components"]:
            name = {"rustfmt": "rustfmt-preview", "miri": "miri-preview"}.get(c, c)
            if not any(x == name or x.startswith(name + "-") for x in comps):
                errors.append(f"component {c} is not installed")

    if errors:
        sys.exit("toolchain check FAILED:\n  " + "\n  ".join(errors))
    print(f"ok: {tc['channel']} = rustc {tc['rustc']} with {', '.join(tc['components'])}")


if __name__ == "__main__":
    main()
