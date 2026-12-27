#!/usr/bin/env bash
# check.sh OUT [MODULE...]: check the modules of this proof in order and write their .olean files to OUT/SB0023/ (default: all; Proof prints the axioms).
# Run it from the Rust adapter's folder of a VerificationGym checkout next to this repository, each module under scripts/capped.sh (MEM, default 28G).
H=$(dirname "$(realpath "$0")"); O=$(realpath -m "$1"); shift; mkdir -p "$O/SB0023"
[ $# -gt 0 ] || set -- Tree Program Model Spec Base Tactic CloneNode Clone CloneProgram DropProgram VecProgram Link Ins InsNil InsLt InsGe Rev Mer MerLt MerGt MerEq Min MinOne MinLe MinGt Del Lib Funs Layout Proof
for m in "$@"; do
  echo "== $m"
  MEM=${MEM:-28G} SECS=${SECS:-14400} "$H/../../scripts/capped.sh" lake env bash -c \
    'LEAN_PATH=$LEAN_PATH:$1 LEAN_SRC_PATH=$LEAN_SRC_PATH:$2 lean -R "$2" -o "$1/SB0023/$3.olean" -i "$1/SB0023/$3.ilean" "$2/SB0023/$3.lean"' - "$O" "$(dirname "$H")" "$m" || exit 1
done
