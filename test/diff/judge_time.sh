#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# One differential program, many boots, timed (PLAN.md,
# x-gate-chance-failures). Each boot is test/diff/run.sh's: the same
# machine, image and command line, on the reference kernel and on
# this one. The serial log is read every 0.2 s until a line matches
# END (default '^t: done$') or LIMIT seconds pass (default 60). A run
# prints one line a boot: the boot's number, the side (linux or
# ours), the seconds from QEMU's start to END's line ("none" if it
# never came) and the "t: " lines printed by then. The serial logs
# are kept under OUTDIR (OUTDIR/N.linux.log, OUTDIR/N.ours.log).
#
#   test/diff/judge_time.sh build/kernel.bin PROGRAM COUNT OUTDIR \
#       [linux|ours]
#
# Not part of the gate. Load beside it is the caller's to start.
set -u
. "$(dirname "$0")/../../tools/accel.sh"
kernel=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
p=$2
count=$3
outdir=$4
sides=${5:-linux ours}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
initrd=${INITRD:-$(dirname "$kernel")/initramfs.cpio}
linux=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}
end=${END:-'^t: done$'}
limit=${LIMIT:-60}
mkdir -p "$outdir"
img=$initrd
if [ -f "$root/user/$p.manifest" ]; then       # as run.sh builds it
    img=$outdir/initramfs.cpio
    awk -v own="bin/$p" '
        $1 == "file" && $2 ~ /^bin\/t_/ && $2 != own { next }
        $1 == "link" && $3 ~ /^bin\/t_/ && $3 != own { next }
        { print }' "$root/user/initramfs.manifest" > "$outdir/manifest"
    cat "$root/user/$p.manifest" >> "$outdir/manifest"
    (cd "$root" && python3 -I tools/mkinitrd.py "$outdir/manifest" "$img") || exit 1
fi
n=1
while [ $n -le "$count" ]; do
    for side in $sides; do
        log=$outdir/$n.$side.log
        rm -f "$log"
        if [ "$side" = linux ]; then
            set -- -kernel "$linux" -initrd "$img" -append \
                "console=ttyS0 rdinit=/bin/$p panic=-1 quiet loglevel=1 sysctl.debug.exception-trace=0"
        else
            set -- -kernel "$kernel" -initrd "$img" -append "init=/bin/$p"
        fi
        qemu-system-x86_64 $qemu_accel -cpu max -smp 4 -m 128M -display none -no-reboot \
            -serial "file:$log" -monitor none "$@" > /dev/null 2>&1 &
        qemu=$!
        t0=$(date +%s.%N)
        took=none
        while kill -0 $qemu 2>/dev/null; do
            now=$(date +%s.%N)
            if [ -f "$log" ] && tr -d '\r' < "$log" | grep -q "$end"; then
                took=$(echo "$now - $t0" | bc)
                break
            fi
            [ "$(echo "$now - $t0 > $limit" | bc)" = 1 ] && break
            sleep 0.2
        done
        kill $qemu 2>/dev/null
        wait $qemu 2>/dev/null
        echo "$n $side $took $(tr -d '\r' < "$log" | grep -c '^t: ')"
    done
    n=$((n + 1))
done
