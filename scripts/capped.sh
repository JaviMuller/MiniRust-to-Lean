#!/usr/bin/env bash
# capped.sh CMD...: run CMD in its own cgroup with a hard memory cap and a time limit, so a
# runaway proof is killed alone instead of exhausting the machine's memory (an uncapped proof run
# filled 32 GB RAM + 16 GB swap and froze WSL; Javier, 2026-12-05).
#   MEM  memory cap, default 10G (swap is disabled for the scope)
#   SECS time limit in seconds, default 1800
# Run every heavy command (lake build, lake env lean, exporters, coverage) through it, one at a
# time:  MEM=10G SECS=1800 scripts/capped.sh lake build
exec systemd-run --user --scope -q -p MemoryMax="${MEM:-10G}" -p MemorySwapMax=0 \
  timeout "${SECS:-1800}" "$@"
