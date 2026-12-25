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
# tactics of `MiniRustCore/Step`, the command `minirust_library` and any `partial def` whose type is a metaprogram monad (`TacticM`, `MetaM`, …). `sorry` and
# `native_decide` are forbidden in tactic code too.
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
    | grep -vE 'partial def [^:]*(\([^)]*\) *)*: *[^:]*\b(TacticM|MetaM|TermElabM|CommandElabM|CoreM)\b' \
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
