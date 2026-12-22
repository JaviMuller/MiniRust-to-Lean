#!/usr/bin/env bash
# capped.sh CMD...: run CMD in its own cgroup with a hard memory cap and a time limit, so a
# runaway proof is killed alone instead of exhausting the machine's memory (an uncapped proof run
# filled 32 GB RAM + 16 GB swap and froze WSL; Javier, 2026-12-05).
#   MEM  memory cap, default 10G (swap is disabled for the scope)
#   SECS time limit in seconds, default 1800 (counted from the start of CMD, not from the wait)
# Run every heavy command (lake build, lake env lean, exporters, coverage) through it:
#   MEM=10G SECS=1800 scripts/capped.sh lake build
#
# The caps of all runs of the machine, from any checkout or session, stay together within its
# memory minus 4 GB (or CAPPED_TOTAL, e.g. 20G): a run whose cap does not fit yet waits here. A
# later run may pass a waiting one if it fits, until the waiting one has waited 15 minutes.
# So give each run the cap it needs, not a share of the machine, and start it when it is ready.
# An oversized cap costs everyone: once overdue, it holds the queue until that much is free.
# CAPPED_NOWAIT=1 fails (exit 75) instead of waiting.
set -u
# in a function, so that bash has read the whole file before it waits (an edit of the file, or a merge,
# would otherwise change the script under a waiting run)
main() {
local mem need total dir ticket t0 u
mem=${MEM:-10G}
run() { exec systemd-run --user --scope -q -p MemoryMax="$mem" -p MemorySwapMax=0 "$@"; }
# inside another capped run the outer one already waited: waiting again could deadlock
[ -n "${CAPPED_SCOPE:-}" ] && run timeout "${SECS:-1800}" "$@"

need=$(numfmt --from=iec "$mem") || exit 2
if [ -n "${CAPPED_TOTAL:-}" ]; then
  total=$(numfmt --from=iec "$CAPPED_TOTAL") || exit 2
else
  total=$(awk '/^MemTotal:/ { printf "%.0f", ($2 - 4 * 1024 * 1024) * 1024 }' /proc/meminfo)
fi
[ "$need" -gt "$total" ] && need=$total   # never fits: runs once it is alone

used() {  # sum of the caps of the running scopes
  systemctl --user show 'run-*.scope' -p ActiveState -p MemoryMax | awk -F= '
    function add() { if (a == "active" && m ~ /^[0-9]+$/) s += m; a = m = "" }
    /^$/ { add() } $1 == "ActiveState" { a = $2 } $1 == "MemoryMax" { m = $2 }
    END { add(); printf "%.0f", s }'
}
dir=${XDG_RUNTIME_DIR:-/tmp}/minirust-capped
mkdir -p "$dir/wait"
ticket=$dir/wait/$$
t0=$(date +%s)
overdue() {  # is there an earlier run that has waited 15 minutes?
  local f t
  for f in "$dir"/wait/*; do
    [ "$f" != "$ticket" ] && t=$(cat "$f" 2>/dev/null) && [ -n "$t" ] || continue
    kill -0 "${f##*/}" 2>/dev/null || { rm -f "$f"; continue; }
    [ "$t" -lt "$t0" ] && [ $(($(date +%s) - t)) -ge 900 ] && return 0
  done
  return 1
}
trap 'rm -f "$ticket"' EXIT
trap 'exit 143' TERM; trap 'exit 130' INT
exec 9>"$dir/lock"
while :; do
  flock 9
  u=$(used)
  if [ $((u + need)) -le "$total" ] && ! overdue; then break; fi
  flock -u 9
  if [ -n "${CAPPED_NOWAIT:-}" ]; then exit 75; fi
  if [ ! -e "$ticket" ]; then
    echo "$t0" > "$ticket"
    echo "capped.sh: waiting for $mem ($((u >> 30)) of $((total >> 30)) GB reserved)" >&2
  fi
  sleep 5
done
[ -e "$ticket" ] && echo "capped.sh: started after $(($(date +%s) - t0)) s" >&2
rm -f "$ticket"
# the lock is held until the scope exists (its first process closes it), so no other run counts
# the memory before this one is included
export CAPPED_SCOPE=1
run bash -c 'exec 9>&-; exec timeout "$@"' capped "${SECS:-1800}" "$@"
}
main "$@"; exit
