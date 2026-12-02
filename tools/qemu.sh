#!/bin/sh
# Boot a kernel image under QEMU. Usage: tools/qemu.sh kernel.bin [qemu args]
# Serial is on the terminal; the monitor is reachable with Ctrl-A C.
# The initramfs beside the kernel (build/initramfs.cpio, or INITRD=)
# is the multiboot module the kernel mounts as its root.
set -eu
. "$(dirname "$0")/accel.sh"
kernel=$1; shift
initrd=${INITRD:-$(dirname "$kernel")/initramfs.cpio}
exec qemu-system-x86_64 \
    $qemu_accel -cpu max -smp "${SMP:-4}" -m 128M \
    -kernel "$kernel" -initrd "$initrd" \
    -serial mon:stdio \
    -no-reboot \
    "$@"
