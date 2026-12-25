#!/usr/bin/env bash
# check.sh OUT [MODULE...]: check the modules of this proof in order and write their .olean files to OUT/AV0055/ (default: all; Proof prints the axioms).
# Run it from the Rust adapter's folder of a VerificationGym checkout next to this repository, each module under scripts/capped.sh (MEM, default 6G, 16G for Proof).
# Measured: 6300 s in all (Dequeue 2832 s, the others under 500 s); peak 14.0 GB for Proof, under 5 GB for the others.
H=$(dirname "$(realpath "$0")"); O=$(realpath -m "$1"); shift; mkdir -p "$O/AV0055"
[ $# -gt 0 ] || set -- Defs Collect FromRing ToRing DequeueRing Bundle EqNe EqZero GrowNe GrowZero Dequeue Program Proof
for m in "$@"; do
  echo "== $m"
  d=6G; [ "$m" = Proof ] && d=16G
  MEM=${MEM:-$d} SECS=${SECS:-14400} "$H/../../scripts/capped.sh" lake env bash -c \
    'LEAN_PATH=$LEAN_PATH:$1 LEAN_SRC_PATH=$LEAN_SRC_PATH:$2 lean -R "$2" -o "$1/AV0055/$3.olean" -i "$1/AV0055/$3.ilean" "$2/AV0055/$3.lean"' - "$O" "$(dirname "$H")" "$m" || exit 1
done
