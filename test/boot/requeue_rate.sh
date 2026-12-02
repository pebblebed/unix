#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The boot test's requeue case, alone, many times (PLAN.md,
# x-requeue-boot-check). Each boot is the case's: the same machine,
# command line and wait (test/boot/run.sh, "case: requeue"). A run
# prints one line a boot: the boot's number, the most rounds any
# judged round says a thread waited (a round with movers on two CPUs
# or more, as the check judges them), the same over every round, and
# the number of judged rounds; "none" where the boot printed no
# requeue line. The serial logs are kept under OUTDIR.
#
#   test/boot/requeue_rate.sh build/kernel.bin COUNT OUTDIR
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
mkdir -p "$outdir"
n=1
while [ $n -le "$count" ]; do
    out=$outdir/$n
    mkdir -p "$out"
    serial=$out/serial.log
    (
        polls=0
        while [ $polls -lt $((settle_max * 5)) ] &&
              ! grep -q "^requeue: round .* [3-9] rounds from several cpus\|panic:" "$serial" 2>/dev/null; do
            sleep 0.2
            polls=$((polls + 1))
        done
        sleep 1
        echo "quit"
    ) | (cd "$out" && qemu-system-x86_64 \
            $qemu_accel -cpu max -smp 4 -m 128M $net_dev \
            -kernel "$kernel" -initrd "$initrd" -append "requeue" \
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
    tr -d '\r' < "$serial" > "$serial.txt"
    awk -v n=$n '
        /^requeue: round / {
            seen = 1
            w = $0; sub(/.*waited more than /, "", w); sub(/ rounds.*/, "", w)
            m = $0; sub(/.*movers on /, "", m); sub(/ cpus.*/, "", m)
            if (w + 0 > all) all = w + 0
            if (m + 0 >= 2) { judged++; if (w + 0 > worst) worst = w + 0 }
        }
        END {
            if (!seen) print n, "none"
            else print n, worst + 0, all + 0, judged + 0
        }' "$serial.txt"
    n=$((n + 1))
done
