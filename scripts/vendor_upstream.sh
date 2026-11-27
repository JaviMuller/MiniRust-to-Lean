#!/usr/bin/env bash
# Re-create upstream/ from the pins in upstream/PINS.toml.
#
#   scripts/vendor_upstream.sh            # re-vendor both minirust and rust
#   scripts/vendor_upstream.sh minirust   # only one of them
#
# To bump a pin: edit the commit in upstream/PINS.toml, run this script, re-run the
# corpus exports and the test harness, and record the bump in docs/DEVIATIONS.md.
# Keep [rust].commit equal to the commit of MiniRust's pinned nightly
# (`rustc +<nightly> -vV | grep commit-hash`), so the tests match the compiler.
#
# Uses a blobless, sparse clone of rust-lang/rust (only the listed paths are downloaded).
# Needs git >= 2.27 and python3 >= 3.11 (for tomllib).
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PINS="$REPO/upstream/PINS.toml"
WORK="${VENDOR_WORKDIR:-$REPO/build/vendor}"
mkdir -p "$WORK"

pin() { # pin <section> <key>  ->  value (lists joined by newlines)
  python3 -I -c '
import sys, tomllib
v = tomllib.load(open(sys.argv[1], "rb"))[sys.argv[2]][sys.argv[3]]
print("\n".join(v) if isinstance(v, list) else v)' "$PINS" "$1" "$2"
}

vendor() {
  local name="$1"
  local url commit dest
  url="$(pin "$name" repo)"; commit="$(pin "$name" commit)"; dest="$REPO/$(pin "$name" dest)"
  mapfile -t paths < <(pin "$name" paths)

  local src="$WORK/$name"
  if [ ! -d "$src/.git" ]; then
    git clone --filter=blob:none --no-checkout "$url" "$src"
  fi
  git -C "$src" fetch --filter=blob:none origin "$commit" 2>/dev/null || git -C "$src" fetch origin
  git -C "$src" cat-file -e "$commit^{commit}"

  echo "vendoring $name @ $commit -> ${dest#$REPO/}"
  rm -rf "$dest"
  mkdir -p "$dest"
  if [ "${paths[*]}" = "." ]; then
    git -C "$src" archive "$commit" | tar -x -C "$dest"
  else
    git -C "$src" archive "$commit" "${paths[@]}" | tar -x -C "$dest"
  fi
}

targets=("$@")
[ ${#targets[@]} -eq 0 ] && targets=(minirust rust)
for t in "${targets[@]}"; do vendor "$t"; done
echo "done; review with: git -C \"$REPO\" status --short upstream | head"
