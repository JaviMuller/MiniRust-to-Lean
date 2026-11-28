#!/usr/bin/env bash
# Trusted-base check (CLAUDE.md rule 3): no sorry, no partial def / opaque constant under interp
# or any theorem, no native_decide, no axioms beyond propext, Quot.sound, Classical.choice.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build MiniRustLean Examples >/dev/null
# Textual check of the trusted sources (the frontend and the harness are not trusted: they may use
# `partial`, see docs/DECISIONS.md).
if grep -rnE '\bsorry\b|native_decide|^\s*(private |protected )?partial def|^\s*axiom ' \
    src/MiniRustLean/{Prelude,Mem,Lang,Proof} src/MiniRustLean/Interp.lean src/Examples 2>/dev/null; then
  echo "trusted-base check FAILED: forbidden construct in a trusted source" >&2
  exit 1
fi
out=$(lake env lean scripts/CheckTrusted.lean 2>&1)
echo "$out"
if echo "$out" | grep -q "error"; then exit 1; fi
