#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# A memory watchdog for proof builds (HACKING.md, "Memory"). Lean's
# elaborator can take tens of gigabytes on a large module, and macOS
# does not enforce a per-process memory rlimit, so this watches every
# lean process on the machine and, when their resident memory
# together passes a ceiling, kills the largest and says so. Run it in
# a spare terminal, or in the background, while proofs are built:
#   tools/lean-guard.sh [ceiling_mb] [interval_s]
# Default ceiling three quarters of physical memory (16384 MB if it
# cannot be read), interval 2 s. It is the last line of defence; the
# first two are LEAN_THREADS (mk/flags.mk) and the --memory ceiling
# in lakefile.toml.
default_ceiling() {
    kb=$(awk '/^MemTotal:/ { print $2 }' /proc/meminfo 2>/dev/null)
    if [ -n "$kb" ]; then
        echo $((kb / 1024 * 3 / 4))
        return
    fi
    bytes=$(sysctl -n hw.memsize 2>/dev/null)
    case "$bytes" in
    ''|*[!0-9]*) echo 16384 ;;
    *) echo $((bytes / 1048576 * 3 / 4)) ;;
    esac
}
ceiling_mb=${1:-$(default_ceiling)}
interval=${2:-2}
echo "lean-guard: ceiling ${ceiling_mb} MB over all lean processes, every ${interval}s"
while :; do
    # rss is in kilobytes; comm is the executable's path.
    set -- $(ps -axo rss=,pid=,comm= | awk '
        $3 ~ /(^|\/)lean$/ { total += $1; if ($1 > big) { big = $1; pid = $2 } }
        END { printf "%d %d %d\n", total / 1024, pid, big / 1024 }')
    total=$1; pid=$2; big=$3
    if [ "$total" -gt "$ceiling_mb" ] && [ "$pid" -gt 0 ]; then
        echo "lean-guard: $(date +%H:%M:%S) lean processes hold ${total} MB; killing pid $pid (${big} MB)"
        kill -9 "$pid" 2>/dev/null
    fi
    sleep "$interval"
done
