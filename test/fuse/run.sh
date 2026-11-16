#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The FUSE judge (PLAN.md, u1a; doc/fuse-survey.md, "4. The judge").
# Not in the gate, and not until FUSE lands: nothing in test/boot or
# test/diff names it, and this kernel has no mount call yet. Builds
# the probes (user/fuse/survey.sh's build), boots a kernel with
# /bin/finit as init and its two judge scenarios, judge-c (minfuse,
# the C daemon: one read-only file) and judge-goloop-min (go-fuse's
# loopback over a tmpfs, every INIT capability refused), and compares
# the lines t_fuse prints over each mount with test/fuse/expected.txt,
# the reference kernel's lines.
# Usage:
#   test/fuse/run.sh build/kernel.bin        this kernel (finit with
#                                            no arguments: both)
#   test/fuse/run.sh -linux [VMLINUZ]        the reference kernel
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
b=$root/build/fuse-judge
mkdir -p "$b"
if [ "${1:-}" = "-linux" ]; then
    kernel=${2:-${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}}
    append="console=ttyS0 rdinit=/bin/finit panic=-1 quiet -- judge-c judge-goloop-min"
    LINUX_KERNEL=$kernel
    export LINUX_KERNEL
else
    kernel=${1:?usage: run.sh KERNEL | run.sh -linux [VMLINUZ]}
    append="init=/bin/finit"
fi
FUSE_BUILD_ONLY=1 "$root/user/fuse/survey.sh" "$b" > "$b.build.log" 2>&1 ||
    { cat "$b.build.log"; exit 1; }
timeout 120 qemu-system-x86_64 -cpu max -smp 2 -m 512M -display none -no-reboot \
    -serial "file:$b/console.txt" -kernel "$kernel" -initrd "$b/fuse.cpio" \
    -append "$append" || true
# t_fuse's lines and the scenario headers; not finit's, not the kernel's.
tr -d '\r' < "$b/console.txt" |
    grep -E '^(=== SCENARIO |[a-z0-9 ]+: )' | grep -Ev '^(finit|syscall|proc|vm): ' > "$b/lines.txt" || true
if diff -u "$here/expected.txt" "$b/lines.txt"; then
    echo PASS
else
    echo FAIL
    exit 1
fi
