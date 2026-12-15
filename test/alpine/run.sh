#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
. "$here/../../tools/accel.sh"
kernel=${1:?usage: test/alpine/run.sh build/kernel.bin}
source=${ALPINE_ROOTFS:-/home/kma/src/linux-images/alpine-3.21/initramfs-virt}
out=$here/../../build/alpine
mkdir -p "$out"
work=$(mktemp -d "$out/${PUNIX_ACCEL:-tcg}.XXXXXX")
echo "Alpine artifacts in $work"
python3 "$here/pack.py" "$source" "$work/root.cpio"
# accel.sh supplies two words.
exec python3 "$here/boot.py" "$work/serial.log" qemu-system-x86_64 \
    $qemu_accel -cpu max -smp 4 -m 128M -nic none \
    -kernel "$kernel" -initrd "$work/root.cpio" -append init=-ash \
    -display none -monitor none -serial stdio -no-reboot
