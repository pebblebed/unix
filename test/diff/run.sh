#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The differential harness (syscall/ABI.md): run a static program as
# init on the reference Linux kernel and on this one, both headless
# under QEMU, and compare the lines the program prints (those that
# begin "t: "). Exit 0 when every program's lines agree. Usage:
#   test/diff/run.sh build/kernel.bin [program...]
# The programs are user/bin/NAME.elf, embedded in the kernel and
# started by the command line "init=NAME" (which also stops the boot
# exercise's kernel threads reporting, so the console carries only
# the program's lines); on Linux the same file is
# /init of an initramfs. LINUX_KERNEL names the reference bzImage,
# default ~/src/linux-images/alpine-3.21/vmlinuz-virt
# (tools/fetch-linux.sh).
set -u
kernel=$1; shift
kernel=$(cd "$(dirname "$kernel")" && pwd)/$(basename "$kernel")
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
linux=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}
progs=${*:-t_abi t_musl t_thread}
settle=${DIFF_SETTLE:-12}     # seconds before each boot is abandoned

if [ ! -f "$linux" ]; then
    echo "no reference kernel at $linux: run tools/fetch-linux.sh"
    exit 2
fi

# boot_lines <serial file> <qemu args...>: run QEMU for $settle
# seconds at most, then print the program's lines.
boot_lines() {
    serial=$1; shift
    qemu-system-x86_64 -cpu max -smp 4 -m 128M -display none -no-reboot \
        -serial "file:$serial" -monitor none "$@" > /dev/null 2>&1 &
    qemu=$!
    waited=0
    while kill -0 $qemu 2>/dev/null; do
        if [ $waited -ge $settle ]; then
            kill $qemu 2>/dev/null
            break
        fi
        sleep 1
        waited=$((waited + 1))
    done
    tr -d '\r' < "$serial" | grep '^t: '
}

status=0
for p in $progs; do
    elf=$root/user/bin/$p.elf
    out=$(mktemp -d)
    echo "program: $p"
    if [ ! -f "$elf" ]; then
        echo "  no $elf"
        status=1
        continue
    fi
    python3 -I "$here/mkinitrd.py" "$elf" "$out/initrd.cpio"
    boot_lines "$out/linux.log" -kernel "$linux" -initrd "$out/initrd.cpio" \
        -append "console=ttyS0 rdinit=/init panic=-1 quiet" > "$out/linux.txt"
    boot_lines "$out/ours.log" -kernel "$kernel" -append "init=$p" > "$out/ours.txt"
    if [ ! -s "$out/linux.txt" ]; then
        echo "  linux printed nothing"
        status=1
    elif [ ! -s "$out/ours.txt" ]; then
        # no line at all is a boot that did not reach init within
        # $settle seconds (a loaded machine), not a divergence: the
        # serial log's tail says where it got to
        echo "  ours printed nothing in $settle s; the serial log ends:"
        tr -d '\r' < "$out/ours.log" | tail -3 | sed 's/^/    /'
        status=1
    elif diff "$out/linux.txt" "$out/ours.txt" > "$out/diff.txt"; then
        echo "  $(wc -l < "$out/linux.txt" | tr -d ' ') lines agree"
    else
        echo "  lines differ (< linux, > ours):"
        sed 's/^/  /' "$out/diff.txt"
        status=1
    fi
    rm -rf "$out"
done
[ $status -eq 0 ] && echo "PASS"
exit $status
