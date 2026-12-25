#!/usr/bin/env bash
# Run the minimize built by scripts/export_minirust_tests.py (upstream/minirust plus the fixes in
# patches/minimize, see patches/minimize/README.md) with the right environment
# (pinned nightly, its librustc_driver, and the repo-local sysroot). Any Rust file -> MiniRust:
#   scripts/minimize.sh --minimize-dump=json file.rs > file.json   # dump MiniRust JSON
#   scripts/minimize.sh [--minirust-tree-borrows] file.rs          # or run it directly
# Every argument goes to minimize (which takes rustc's flags).
# The `intrinsics` helper crate of MiniRust's tests is linked automatically once built.
[ $# -gt 0 ] || { sed -n '2,/^[^#]/s/^# \{0,1\}//p' "$0"; exit 1; }
set -euo pipefail
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLCHAIN="$(sed -n 's/^channel *= *"\(.*\)"/\1/p' "$REPO/upstream/minirust/rust-toolchain.toml")"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"
export MINIRUST_SYSROOT="$REPO/build/minirust-sysroot"
SYSROOT_LIB="$(rustc --print sysroot)/lib"
# minimize links dynamically against librustc_driver (macOS uses DYLD_LIBRARY_PATH).
export LD_LIBRARY_PATH="$SYSROOT_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export DYLD_LIBRARY_PATH="$SYSROOT_LIB${DYLD_LIBRARY_PATH:+:$DYLD_LIBRARY_PATH}"
BIN="$REPO/build/minirust-target/release/minimize"
[ -x "$BIN" ] || { echo "minimize not built; run: python3 -I scripts/export_minirust_tests.py" >&2; exit 1; }
OUT="$REPO/build/minimize-out/adhoc"; mkdir -p "$OUT"
DEPS="$REPO/build/minirust-deps-target/debug/deps"
EXTRA=()
LIB="$(ls "$DEPS"/libintrinsics-*.rmeta 2>/dev/null | head -n1 || true)"
[ -n "$LIB" ] && EXTRA=(--extern "intrinsics=$LIB" -L "dependency=$DEPS")
exec "$BIN" --edition=2021 --out-dir "$OUT" "${EXTRA[@]}" "$@"
