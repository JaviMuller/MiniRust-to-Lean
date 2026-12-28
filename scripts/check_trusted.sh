#!/usr/bin/env bash
# check_trusted.sh: the trusted-base check (CLAUDE.md rule 3): no sorry, no partial def / opaque constant under interp
# or any theorem, no native_decide, no axioms beyond propext, Quot.sound, Classical.choice.
# Also checks that every .lean file of the build is in the main build (scripts/check_imports.py).
# Builds what is stale; runs itself through capped.sh (MEM, default 10G; SECS, default 3600).
set -euo pipefail
case "${1:-}" in -h | --help) sed -n '2,/^[^#]/s/^# \{0,1\}//p' "$0"; exit ;; esac
cd "$(dirname "$0")/.."
[ -n "${CAPPED_SCOPE:-}" ] || MEM=${MEM:-10G} SECS=${SECS:-3600} exec scripts/capped.sh "scripts/$(basename "$0")" "$@"
python3 -I scripts/check_imports.py
lake build >/dev/null
# Textual check of the sources of `interp` and of every theorem. Not trusted, and not checked for `partial`: the import of programs
# (`MiniRustLean/Frontend`), the harness, and tactic code (metaprograms: they build proof terms that the kernel checks), i.e. the stepping
# tactics of `MiniRustCore/Step`, the command `minirust_library` and any `partial def` whose signature names a metaprogram monad (`TacticM`, `MetaM`, …) or Lean's
# terms or tactic patterns (`Expr`, `RCasesPatt`; no type of the interpreter has these names). `sorry` and `native_decide` are forbidden in tactic code too.
# This is only the quick check: `CheckTrusted.lean` below refuses every `partial def` that `interp` or a theorem depends on, whatever its type.
# A signature may wrap over several lines: each `partial def` is joined up to its `:=` (or `|`).
trusted_src=$(find src/MiniRustLean src/MiniRustCore src/MiniRustEntry src/MiniRustTools src/MiniRustStd src/Examples -name '*.lean' \
  ! -path 'src/MiniRustLean/Frontend/*' ! -path 'src/MiniRustCore/Step/*' ! -path 'src/MiniRustTools/Bundles/Command.lean')
partial_defs() {
  awk 'FNR == 1 { if (d != "") print d; d = "" }
       d == "" && /^[[:space:]]*(private |protected )?partial def/ { d = FILENAME ":" FNR ":" $0; n = 1
         if ($0 ~ /:=|^[[:space:]]*\|/) { print d; d = "" }; next }
       d != "" { if ($0 !~ /^[[:space:]]*\|/) d = d " " $0
         if ($0 ~ /:=|^[[:space:]]*\|/ || ++n > 12) { print d; d = "" } }
       END { if (d != "") print d }' $trusted_src
}
if grep -nE '\bsorry\b|native_decide|^\s*axiom ' $trusted_src \
  || partial_defs \
    | awk '{ sig = $0; sub(/:=.*/, "", sig); if (sig !~ /[^A-Za-z0-9_.](TacticM|MetaM|TermElabM|CommandElabM|CoreM|Expr|RCasesPatt)([^A-Za-z0-9_.]|$)/) { print; bad = 1 } } END { exit !bad }' \
  || grep -nE '\bsorry\b|native_decide|^\s*axiom ' src/MiniRustCore/Step/*.lean \
    src/MiniRustTools/Bundles/Command.lean; then
  echo "trusted-base check FAILED: forbidden construct in a trusted source" >&2
  exit 1
fi
# `|| true`: a failing check must still print its errors (`set -e` would exit silently here).
out=$(lake env lean scripts/CheckTrusted.lean 2>&1) || true
echo "$out"
# Lean error messages only (`file:line:col: error`): theorem names such as `bindK_error` are not
if echo "$out" | grep -qE ":[0-9]+:[0-9]+: error"; then exit 1; fi
# a check that was killed or crashed prints no verdict
if ! echo "$out" | grep -qF "trusted-base check ok"; then echo "no verdict: the check did not finish" >&2; exit 1; fi
