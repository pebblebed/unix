#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The reference kernel's answers at the corner cases of the walk to
# the parent (PLAN.md, g6, the walk's; t_parent.c). Builds t_parent
# static against musl, boots the reference kernel with it as init and
# prints its lines. Not in the gate.
# Usage: test/parent/run.sh OUTDIR
set -eu
out=$(mkdir -p "$1" && cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
MUSL=${MUSL:-$HOME/src/musl-src/prefix}
vmlinuz=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}
mkdir -p "$out/kh"
for d in linux asm-generic; do ln -sfn "/usr/include/$d" "$out/kh/$d"; done
ln -sfn /usr/include/x86_64-linux-gnu/asm "$out/kh/asm"
clang --target=x86_64-linux-musl -std=c11 -D_GNU_SOURCE -nostdinc -isystem "$MUSL/include" \
    -isystem "$out/kh" -O2 -Wall -Wextra -Werror -fno-pie -c "$here/t_parent.c" -o "$out/t_parent.o"
ld.lld -static -o "$out/t_parent.elf" "$MUSL/lib/crt1.o" "$MUSL/lib/crti.o" \
    "$out/t_parent.o" "$MUSL/lib/libc.a" "$MUSL/lib/crtn.o"
{
    for d in dev tmp; do echo "dir  $d 755"; done
    echo "chr  dev/console 600 5 1"
    echo "file init 755 $out/t_parent.elf"
} > "$out/parent.manifest"
python3 -I "$root/tools/mkinitrd.py" "$out/parent.manifest" "$out/parent.cpio"
timeout 120 qemu-system-x86_64 -cpu max -smp 2 -m 256M -display none -no-reboot \
    -serial "file:$out/console.txt" -kernel "$vmlinuz" -initrd "$out/parent.cpio" \
    -append "console=ttyS0 rdinit=/init panic=-1 quiet" || true
grep '^t: ' "$out/console.txt" | tr -d '\r'
