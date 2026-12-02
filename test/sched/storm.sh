#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# X12b's observation again (PLAN.md, sp1; doc/sched-survey.md): boot
# KERNEL RUNS times with ARGS on its command line (the boot test's
# machine: -smp 4 -m 128M, the network device) and time init's
# exercise, from its first "init:" line to "init: done", in seconds
# of the host's clock polled each 0.2 s; test/sched/sample.py notes
# per vCPU what it ran meanwhile ("user" is init and its children).
# Writes OUTDIR/<tag>-<i>.log and .place and one line a boot to
# OUTDIR/<tag>.times: "i seconds" (or "i timeout").
# Usage: test/sched/storm.sh OUTDIR KERNEL TAG RUNS [ARGS...]
set -eu
. "$(dirname "$0")/../../tools/accel.sh"
out=$(mkdir -p "$1" && cd "$1" && pwd)
kernel=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
tag=$3; runs=$4; shift 4
args="$*"
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
initrd=$root/build/initramfs.cpio
limit=${STORM_LIMIT:-90}
i=1
while [ $i -le "$runs" ]; do
    log=$out/$tag-$i.log; sock=$out/$tag-$i.sock
    rm -f "$log" "$sock"
    qemu-system-x86_64 $qemu_accel -cpu max -smp 4 -m 128M \
        -netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0 \
        -kernel "$kernel" -initrd "$initrd" -append "$args" -display none -no-reboot \
        -serial "file:$log" -monitor "unix:$sock,server,nowait" > /dev/null 2>&1 &
    qemu=$!
    # the sampler's phases are the log's "t: phase" lines; there are
    # none here, so the whole boot is one phase, "boot"
    python3 -I "$here/sample.py" "$sock" "$log" "$out/$tag-$i.place" &
    sampler=$!
    start=""; polls=0; res=timeout
    while [ $polls -lt $((limit * 5)) ]; do
        if [ -z "$start" ] && grep -aq '^init: ' "$log" 2>/dev/null; then
            start=$polls
        fi
        if grep -aq '^init: done' "$log" 2>/dev/null; then
            res=$(awk "BEGIN{print ($polls - ${start:-0}) / 5}")
            break
        fi
        if grep -aq 'panic:' "$log" 2>/dev/null; then
            res=panic; break
        fi
        sleep 0.2
        polls=$((polls + 1))
    done
    kill $qemu 2>/dev/null || true
    wait $qemu 2>/dev/null || true
    wait $sampler 2>/dev/null || true
    echo "$i $res" >> "$out/$tag.times"
    i=$((i + 1))
done
