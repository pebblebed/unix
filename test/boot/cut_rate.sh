#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The boot test's storm case, alone, many times (PLAN.md,
# x-gate-chance-failures, the line cut at the quit). Each boot is the
# case's: the same machine, command line, wait, snapshot and quit
# (test/boot/run.sh, boot and "case: storm"). A run prints one line a
# boot: the boot's number; "cut" when the log ends without a newline
# (the kernel was sending a line at the quit), else "whole"; the
# storm check ("every storm that formed ran whole and its drain
# re-armed") read as it was before the change, on every line, the
# cut one too, and as it is, on whole lines only, each "ok" or
# "FAIL"; and the cut line's first 40 bytes. The serial logs are kept
# under OUTDIR.
#
#   test/boot/cut_rate.sh build/kernel.bin COUNT OUTDIR
#
# Not part of the gate. Load beside it is the caller's to start.
set -u
. "$(dirname "$0")/../../tools/accel.sh"
kernel=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
count=$2
outdir=$3
initrd=${INITRD:-$(dirname "$kernel")/initramfs.cpio}
net_dev="-netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0"
settle_max=40
deadline=50
pat='^storm: round .* [3-9] storms formed\|panic:'
mkdir -p "$outdir"
# check <file>: the storm case's check, as test/boot/run.sh has it
check() {
    pushed=$(grep -c '^storm: round [0-9]*, 48 of 48 wakes pushed' "$1")
    whole=$(grep -c '^storm: round [0-9]*, 48 of 48 wakes pushed onto cpu [0-3] masked [0-9]* us, 48 ran, the last [0-9]* us after the unmask, \([2-9]\|[1-9][0-9][0-9]*\) resched ipis' "$1")
    [ "$pushed" -ge 3 ] && [ "$pushed" -eq "$whole" ] && echo ok || echo FAIL
}
n=1
while [ $n -le "$count" ]; do
    out=$outdir/$n
    mkdir -p "$out"
    serial=$out/serial.log
    (
        polls=0
        while [ $polls -lt $((settle_max * 5)) ] && ! grep -q "$pat" "$serial" 2>/dev/null; do
            sleep 0.2
            polls=$((polls + 1))
        done
        sleep 1
        echo "pmemsave 0xb8000 4000 vga.bin"
        sleep 1
        echo "quit"
    ) | (cd "$out" && qemu-system-x86_64 \
            $qemu_accel -cpu max -smp 4 -m 128M $net_dev \
            -kernel "$kernel" -initrd "$initrd" -append storm \
            -serial "file:$serial" -monitor stdio -display none \
            -no-reboot > "$out/monitor.log" 2>&1) &
    qemu=$!
    waited=0
    while kill -0 $qemu 2>/dev/null; do
        if [ $waited -ge $deadline ]; then
            kill $qemu 2>/dev/null
            break
        fi
        sleep 1
        waited=$((waited + 1))
    done
    wait $qemu 2>/dev/null
    tr -d '\r' < "$serial" > "$out/all.txt"
    if [ -n "$(tail -c 1 "$out/all.txt")" ]; then
        end=cut
        sed '$d' "$out/all.txt" > "$out/whole.txt"
        tail=$(tail -n 1 "$out/all.txt" | cut -c 1-40)
    else
        end=whole
        cp "$out/all.txt" "$out/whole.txt"
        tail=
    fi
    echo "$n $end $(check "$out/all.txt") $(check "$out/whole.txt") $tail"
    n=$((n + 1))
done
