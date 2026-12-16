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
trap 'rm -rf "$work"' EXIT
shift
mode=${1:-}
if [ "$mode" != --shell ]; then
    # The kernel delegates TCP to netd, even for guest loopback.
    if [ -z "${ALPINE_NETD:-}" ]; then
        ALPINE_NETD=$here/../../build/netd/netd
        if [ ! -f "$ALPINE_NETD" ]; then
            # Isolate build.sh's patched module copy from other builds.
            mkdir -p "$work/user/go"
            cp -R "$here/../../user/go/netd" "$work/user/go/"
            GOPROXY=off GONOPROXY=none GOMAXPROCS=${GOMAXPROCS:-2} \
                "$work/user/go/netd/build.sh"
            ALPINE_NETD=$work/build/netd/netd
        fi
    fi
    export ALPINE_NETD
fi
python3 "$here/pack.py" "$source" "$work/root.cpio" "$@"
# accel.sh supplies two words.
set -- qemu-system-x86_64 $qemu_accel -cpu max -smp 4 -m 256M -nic none \
    -kernel "$kernel" -initrd "$work/root.cpio" -append init=-ash \
    -display none -no-reboot
if [ "$mode" = --shell ]; then
    echo 'Press Ctrl-A then x to exit QEMU.'
    "$@" -serial mon:stdio
else
    python3 "$here/boot.py" "$work/serial.log" "$@" -monitor none -serial stdio
fi
