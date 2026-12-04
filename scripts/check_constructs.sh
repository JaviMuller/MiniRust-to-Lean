#!/usr/bin/env bash
# Spec-lemma audit (docs/BRIEF.md, Definition of done; CLAUDE.md rule 8): every construct of
# MiniRust and every method of both memory models has an equation in `minirust_unfold` that
# reduces it (scripts/CheckConstructs.lean). CHECK_CONSTRUCTS_VERBOSE=1 prints the simplified
# term of every construct that fails.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build MiniRustLean >/dev/null
# `|| true`: a failing check must still print its errors (`set -e` would exit silently here).
out=$(lake env lean scripts/CheckConstructs.lean 2>&1) || true
echo "$out"
if echo "$out" | grep -qE ":[0-9]+:[0-9]+: error"; then exit 1; fi
