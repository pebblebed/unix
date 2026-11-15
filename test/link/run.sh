#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The symbolic-link judge (PLAN.md, f4a): user/t_link.c on both
# kernels over test/link/mkimage.py's image, by the differential
# harness (test/diff/run.sh, INITRD=). Not in the gate: test/diff's
# own list does not name t_link, and this kernel does not follow links
# yet, so this fails until the feature lands. Usage:
#   test/link/run.sh build/kernel.bin
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
kernel=$1
make -s -C "$root/user"                      # every program: the image carries them all
mkdir -p "$root/build"
python3 -I "$here/mkimage.py" "$root/user/initramfs.manifest" user/bin/t_link.elf \
    "$root/build/initramfs-link.cpio"
INITRD="$root/build/initramfs-link.cpio" exec "$root/test/diff/run.sh" "$kernel" t_link
