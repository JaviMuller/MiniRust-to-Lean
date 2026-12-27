#!/usr/bin/env bash
# check_constructs.sh: the spec-lemma audit (CLAUDE.md rule 8): every construct of MiniRust and every
# method of both memory models has an equation in `minirust_unfold` that reduces it
# (scripts/CheckConstructs.lean). CHECK_CONSTRUCTS_VERBOSE=1 prints the simplified term of every
# construct that fails. Builds what is stale; runs itself through capped.sh (MEM, default 10G; SECS, 3600).
set -euo pipefail
case "${1:-}" in -h | --help) sed -n '2,/^[^#]/s/^# \{0,1\}//p' "$0"; exit ;; esac
cd "$(dirname "$0")/.."
[ -n "${CAPPED_SCOPE:-}" ] || MEM=${MEM:-10G} SECS=${SECS:-3600} exec scripts/capped.sh "scripts/$(basename "$0")" "$@"
lake build MiniRustCore >/dev/null
# `|| true`: a failing check must still print its errors (`set -e` would exit silently here).
out=$(lake env lean scripts/CheckConstructs.lean 2>&1) || true
echo "$out"
if echo "$out" | grep -qE ":[0-9]+:[0-9]+: error"; then exit 1; fi
# a check that was killed or crashed prints no verdict
if ! echo "$out" | grep -qF "construct check ok"; then echo "no verdict: the check did not finish" >&2; exit 1; fi
