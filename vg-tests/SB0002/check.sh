#!/usr/bin/env bash
# check.sh OUT [MODULE...]: check the modules of this proof in order and write their .olean files to OUT/SB0002/ (default: all; Proof prints the axioms).
# Run it from the Rust adapter's folder of a VerificationGym checkout next to this repository, each module under scripts/capped.sh (MEM, default 16G).
H=$(dirname "$(realpath "$0")"); O=$(realpath -m "$1"); shift; mkdir -p "$O/SB0002"
[ $# -gt 0 ] || set -- Stage Base Values Glue CloneEnd CloneLeft0 CloneLeft1 CloneRight0 CloneRight1 Clone Len Concat1 Concat Delete1 Delete SplitBase SplitDrops SplitTactic SplitEnter SplitEq0 SplitEq1 SplitGt0A SplitGt0B SplitGt1A SplitGt1B SplitLeafA SplitLeafB SplitLt0 SplitLt1A SplitLt1B SplitReturn SplitRight SplitWhole Split Sub SubExit SubGrow SubLoop SplitSub SplitProgram Tree Proof
for m in "$@"; do
  echo "== $m"
  MEM=${MEM:-16G} SECS=${SECS:-14400} "$H/../../scripts/capped.sh" lake env bash -c \
    'LEAN_PATH=$LEAN_PATH:$1 LEAN_SRC_PATH=$LEAN_SRC_PATH:$2 lean -R "$2" -o "$1/SB0002/$3.olean" -i "$1/SB0002/$3.ilean" "$2/SB0002/$3.lean"' - "$O" "$(dirname "$H")" "$m" || exit 1
done
