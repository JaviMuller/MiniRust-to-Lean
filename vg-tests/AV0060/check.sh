#!/usr/bin/env bash
# check.sh OUT [MODULE...]: check the modules of this proof in order and write their .olean files to OUT/AV0060/ (default: all; Proof prints the axioms).
# Run it from the Rust adapter's folder of a VerificationGym checkout next to this repository, each module under scripts/capped.sh (MEM, default 14G).
H=$(dirname "$(realpath "$0")"); O=$(realpath -m "$1"); shift; mkdir -p "$O/AV0060"
[ $# -gt 0 ] || set -- Fns SegModel SegBasic SegRep SegEnc SegSpec SegEntry SegLeaf SegModLeaf SegCut SegClean SegNode SegThenA SegMid SegDead SegThenB SegThenC SegDrop SegFin SegThenD SegThenE SegThenF SegElseA SegElseB SegElseC SegElseD SegElseE SegElseF Proof
for m in "$@"; do
  echo "== $m"
  MEM=${MEM:-14G} SECS=${SECS:-14400} "$H/../../scripts/capped.sh" lake env bash -c \
    'LEAN_PATH=$LEAN_PATH:$1 LEAN_SRC_PATH=$LEAN_SRC_PATH:$2 lean -R "$2" -o "$1/AV0060/$3.olean" -i "$1/AV0060/$3.ilean" "$2/AV0060/$3.lean"' - "$O" "$(dirname "$H")" "$m" || exit 1
done
