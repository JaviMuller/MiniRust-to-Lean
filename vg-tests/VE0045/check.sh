#!/usr/bin/env bash
# check.sh OUT [MODULE...]: check the modules of this proof in order and write their .olean files to OUT/VE0045/ (default: all; Proof prints the axioms).
# Run it from the Rust adapter's folder of a VerificationGym checkout next to this repository, each module under scripts/capped.sh (MEM, default 13G, 34G for Proof;
# measured: ConsCons, ConsNil, NilCons 9 to 10 GB and 1900 to 2300 s each, Proof 27 GB and 230 s, the others under 5 GB).
H=$(dirname "$(realpath "$0")"); O=$(realpath -m "$1"); shift; mkdir -p "$O/VE0045"
[ $# -gt 0 ] || set -- Defs Nil Digits ConsCons ConsNil NilCons Add Proof
for m in "$@"; do
  echo "== $m"
  d=13G; [ "$m" = Proof ] && d=34G
  MEM=${MEM:-$d} SECS=${SECS:-14400} "$H/../../scripts/capped.sh" lake env bash -c \
    'LEAN_PATH=$LEAN_PATH:$1 LEAN_SRC_PATH=$LEAN_SRC_PATH:$2 lean -o "$1/VE0045/$3.olean" -i "$1/VE0045/$3.ilean" "$2/VE0045/$3.lean"' - "$O" "$(dirname "$H")" "$m" || exit 1
done
