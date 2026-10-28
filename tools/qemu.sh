#!/bin/sh
# Boot a kernel image under QEMU. Usage: tools/qemu.sh kernel.bin [qemu args]
# Serial is on the terminal; the monitor is reachable with Ctrl-A C.
set -eu
kernel=$1; shift
exec qemu-system-x86_64 \
    -cpu max -smp "${SMP:-4}" -m 128M \
    -kernel "$kernel" \
    -serial mon:stdio \
    -no-reboot \
    "$@"
