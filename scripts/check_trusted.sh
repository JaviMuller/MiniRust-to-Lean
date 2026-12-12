#!/usr/bin/env bash
# Trusted-base check (CLAUDE.md rule 3): no sorry, no partial def / opaque constant under interp
# or any theorem, no native_decide, no axioms beyond propext, Quot.sound, Classical.choice.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build MiniRustLean Examples >/dev/null
# Textual check of the trusted sources (the frontend and the harness are not trusted: they may use
# `partial`, see docs/DECISIONS.md). `Proof/Tactic.lean` is tactic code (metaprograms): it builds
# proof terms that the kernel checks, so it may use `partial` too; `sorry`/`native_decide` are
# still forbidden there. The same holds for a `partial def` elsewhere whose type is a
# metaprogram monad (`TacticM`, `MetaM`, …: e.g. `stepsTo` in `Proof/CallHeap.lean`).
if grep -rnE '\bsorry\b|native_decide|^\s*(private |protected )?partial def|^\s*axiom ' \
    src/MiniRustLean/{Prelude,Mem,Lang,Library} src/MiniRustLean/Interp.lean src/Examples \
    $(ls src/MiniRustLean/Proof/*.lean | grep -v '/Tactic.lean$') 2>/dev/null \
    | grep -vE 'partial def [^:]*(\([^)]*\) *)*: *[^:]*\b(TacticM|MetaM|TermElabM|CommandElabM|CoreM)\b' \
  || grep -nE '\bsorry\b|native_decide|^\s*axiom ' src/MiniRustLean/Proof/Tactic.lean; then
  echo "trusted-base check FAILED: forbidden construct in a trusted source" >&2
  exit 1
fi
# `|| true`: a failing check must still print its errors (`set -e` would exit silently here).
out=$(lake env lean scripts/CheckTrusted.lean 2>&1) || true
echo "$out"
# Lean error messages only (`file:line:col: error`): theorem names such as `bindK_error` are not
if echo "$out" | grep -qE ":[0-9]+:[0-9]+: error"; then exit 1; fi
