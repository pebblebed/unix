#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
. "$here/../../tools/accel.sh"
poison=
if [ "${PUNIX_POISON:-0}" = 1 ]; then
    poison=" poison=1"
fi
kernel=${1:?usage: test/alpine/run.sh build/kernel.bin [--shell [--net]]}
shift
case "$*" in
    ""|--shell|"--shell --net") ;;
    *) echo "usage: $0 build/kernel.bin [--shell [--net]]" >&2; exit 2 ;;
esac
source=${ALPINE_ROOTFS:-/home/kma/src/linux-images/alpine-3.21/initramfs-virt}
out=$here/../../build/alpine
mkdir -p "$out"
work=$(mktemp -d "$out/${PUNIX_ACCEL:-tcg}.XXXXXX")
trap 'rm -rf "$work"' EXIT
mode=${1:-}
net=${2:-}
if [ "$mode" != --shell ] || [ "$net" = --net ]; then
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
export ALPINE_MEM=${ALPINE_MEM:-256M}
python3 "$here/pack.py" "$source" "$work/root.cpio" "$@"
# accel.sh supplies two words.
set -- qemu-system-x86_64 $qemu_accel -cpu max -smp 4 -m "$ALPINE_MEM" \
    -kernel "$kernel" -initrd "$work/root.cpio" -append "init=-ash$poison" \
    -display none -no-reboot
if [ "$net" = --net ]; then
    set -- "$@" -netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0
else
    set -- "$@" -nic none
fi
if [ "$mode" = --shell ]; then
    echo 'Press Ctrl-A then x to exit QEMU.'
    "$@" -serial mon:stdio
else
    python3 "$here/boot.py" "$work/serial.log" "$@" -monitor none -serial stdio
fi
