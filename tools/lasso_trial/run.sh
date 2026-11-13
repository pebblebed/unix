#!/bin/sh
# One run of the trial, given up at thirty minutes or 4 GB resident:
#   ./run.sh corelock 3 [mutant]
# Prints the checker's lines, then wall time and peak memory
# (/usr/bin/time -v), and "given up: ..." if the watchdog stopped it.
here=$(dirname "$0")
bin="$here/.lake/build/bin/lasso_trial"
log=$(mktemp)
/usr/bin/time -v "$bin" "$@" > "$log.out" 2> "$log.time" &
tpid=$!
sleep 1
pid=$(pgrep -P $tpid | head -1)
start=$(date +%s)
why=""
while kill -0 $tpid 2>/dev/null; do
  rss=$(awk '/VmRSS/ {print $2}' /proc/$pid/status 2>/dev/null || echo 0)
  now=$(date +%s)
  if [ "${rss:-0}" -gt 4194304 ]; then why="4 GB resident after $((now - start)) s"; kill $pid; fi
  if [ $((now - start)) -ge 1800 ]; then why="thirty minutes, at ${rss} KB resident"; kill $pid; fi
  sleep 1
done
wait $tpid
grep -v '^  pcs' "$log.out"
grep -E 'Elapsed|Maximum resident' "$log.time"
[ -n "$why" ] && echo "given up: $why"
rm -f "$log" "$log.out" "$log.time"
