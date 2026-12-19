#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
. "$here/../../tools/accel.sh"
poison=
if [ "${PUNIX_POISON:-0}" = 1 ]; then
    poison=" poison=1"
fi
kernel=${1:?usage: test/ubuntu/run.sh build/kernel.bin [--shell] [--net]}
shift
case "$*" in
    "") boots="1 2" ;;
    --net) boots=probe ;;
    --shell) boots=shell ;;
    "--shell --net") boots=net ;;
    *) echo "usage: $0 build/kernel.bin [--shell] [--net]" >&2; exit 2 ;;
esac
out=$(cd "$here/../.." && pwd)/build/ubuntu
mkdir -p "$out" "${UBUNTU_CACHE:=$out/cache}"
UBUNTU_CACHE=$(realpath "$UBUNTU_CACHE")
debian=${DEBIAN_CACHE:-$out/../debian/cache}
mkdir -p "$debian"
FUSE2FS_BIN=$(realpath -m "${FUSE2FS_BIN:-$debian/fuse2fs}")
custom=${UBUNTU_ROOTFS:-}
UBUNTU_ROOTFS=$(realpath -m "${UBUNTU_ROOTFS:-$UBUNTU_CACHE/rootfs}")
export UBUNTU_CACHE FUSE2FS_BIN UBUNTU_ROOTFS
work=$(mktemp -d "$out/${PUNIX_ACCEL:-tcg}.XXXXXX")
echo "Logs: $work"
source=${ALPINE_ROOTFS:-/home/kma/src/linux-images/alpine-3.21/initramfs-virt}
disk=$work/disk.img
if [ "$boots" != "1 2" ]; then
    disk=${UBUNTU_DISK:-$disk}
    [ "$boots" = probe ] || echo 'Use exit for a clean shutdown. Ctrl-A x aborts QEMU.'
fi
# Serialize extraction and builds when two launches share a cold cache.
if [ ! -f "$FUSE2FS_BIN" ]; then
    # An existing path skips the Bookworm image stage.
    DEBIAN_CACHE=$(realpath "$debian") flock "$debian" "$here/../debian/prepare.sh" /dev/null
fi
if [ ! -e "$disk" ] && [ -z "$custom" ]; then
    flock "$UBUNTU_CACHE" sh "$here/prepare.sh"
fi
if [ ! -e "$disk" ]; then
    /usr/sbin/mke2fs -qF -t ext4 -d "$UBUNTU_ROOTFS" "$disk" "${UBUNTU_DISK_SIZE:-1G}"
    if [ -z "$custom" ]; then
        python3 "$here/../debian/owners.py" "$UBUNTU_ROOTFS" "$UBUNTU_CACHE/rootfs.tar.gz" > "$work/owners"
        /usr/sbin/debugfs -w -f "$work/owners" "$disk" >/dev/null
        rm "$work/owners"
    fi
fi
if [ "$boots" = net ] || [ "$boots" = probe ]; then
    export ALPINE_NETD=${ALPINE_NETD:-$here/../../build/netd/netd}
    if [ ! -f "$ALPINE_NETD" ]; then
        GOPROXY=off GONOPROXY=none GOMAXPROCS=${GOMAXPROCS:-2} \
            "$here/../../user/go/netd/build.sh" "$ALPINE_NETD"
    fi
fi
verify() {
    /usr/sbin/debugfs -R "cat $1" "$disk" > "$work/actual"
    printf '%s\n' "$2" | cmp - "$work/actual"
}
for boot in $boots; do
    python3 "$here/pack.py" "$source" "$work/root.cpio" "$boot"
    set -- qemu-system-x86_64 $qemu_accel -cpu max -smp 2 -m "${UBUNTU_MEM:-1G}" \
        -kernel "$kernel" -initrd "$work/root.cpio" -append "init=-ash$poison" \
        -display none -no-reboot -drive "if=none,id=d0,file=$disk,format=raw" \
        -device virtio-blk-pci,drive=d0,disable-legacy=on
    if [ "$boot" = net ] || [ "$boot" = probe ]; then
        set -- "$@" -netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0
    else
        set -- "$@" -nic none
    fi
    case "$boot" in
        shell|net) set -- "$@" -serial mon:stdio ;;
        *) set -- "$@" -monitor none -serial stdio ;;
    esac
    python3 "$here/boot.py" "$work/serial-$boot.log" "$boot" "$@"
    check=$work/e2fsck-$boot.log
    /usr/sbin/e2fsck -fn "$disk" >"$check" 2>&1 || { cat "$check"; exit 1; }
    cat "$check"
    case "$boot" in
        1) verify /var/tmp/persist-check first ;;
        2) verify /var/tmp/persist-check second ;;
    esac
done
if [ "$boots" = "1 2" ]; then
    verify /usr/share/punix-probe payload
    echo 'PASS Ubuntu 24.04 persistence'
fi
rm -f "$work/actual" "$work/root.cpio" "$work/disk.img"
