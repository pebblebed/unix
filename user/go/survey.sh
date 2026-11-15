#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The Go probes of PLAN.md's n1a (doc/net-survey.md), kept out of the
# gate: nothing in test/boot or test/diff names them. Builds the four
# programs static for linux/amd64 with cgo off, runs each on this
# machine under `strace -f` with an empty environment, summarizes the
# calls (syscalls.py), and writes an initramfs that carries them for
# a boot of this kernel or of the reference one. Usage:
#   user/go/survey.sh OUTDIR
# then, for each NAME in hello timers netstack nebsvc cpuid,
#   qemu-system-x86_64 -cpu max -smp 4 -m 512M -display none \
#     -serial stdio -no-reboot -kernel build/kernel.bin \
#     -initrd OUTDIR/go.cpio -append init=/bin/NAME
# (the reference kernel: -kernel its vmlinuz-virt and -append
# "console=ttyS0 rdinit=/bin/NAME panic=-1"). The toolchain is the
# Go module proxy's (GOTOOLCHAIN): Nebula v1.12.0 asks for Go 1.27.
set -eu
out=$(mkdir -p "$1" && cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.4} CGO_ENABLED=0 GOOS=linux GOARCH=amd64
for p in hello timers netstack nebsvc cpuid; do
    (cd "$here/$p" && go build -trimpath -o "$out/$p.elf" .)
done
for p in hello timers netstack nebsvc cpuid; do
    (cd "$out" && timeout 60 env -i strace -f -qq -s 48 -o "$out/$p.strace" "./$p.elf" > "$out/$p.out" 2>&1) || true
    echo "== $p"
    python3 -I "$here/syscalls.py" "$out/$p.strace"
done
{
    echo "dir  bin 755"
    for p in hello timers netstack nebsvc cpuid; do echo "file bin/$p 755 $out/$p.elf"; done
    echo "dir  dev 755"
    echo "chr  dev/console 600 5 1"
    echo "chr  dev/null 666 1 3"
} > "$out/go.manifest"
python3 -I "$root/tools/mkinitrd.py" "$out/go.manifest" "$out/go.cpio"
echo "initramfs: $out/go.cpio"
