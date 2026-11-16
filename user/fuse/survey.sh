#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The FUSE probes of PLAN.md's u1a (doc/fuse-survey.md), kept out of
# the gate: nothing in test/boot or test/diff names them. Builds
# minfuse, t_fuse and finit static against musl, gohello and go-fuse's
# loopback example with the module proxy's Go, takes fuse.ko out of
# Alpine's netboot initramfs (the reference kernel builds FUSE as a
# module), carries this machine's strace and the shared libraries it
# needs into an initramfs, boots the reference kernel on it with the
# scenarios given (default: all), and splits the console into
# OUTDIR/<scenario>.srv (the daemon's trace), .cli (the client's) and
# console.txt; decode.py then prints each daemon's requests.
# Usage: user/fuse/survey.sh OUTDIR [SCENARIO...]
#        FUSE_BUILD_ONLY=1: build the image only (test/fuse/run.sh)
set -eu
out=$(mkdir -p "$1" && cd "$1" && pwd)
shift
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
MUSL=${MUSL:-$HOME/src/musl-src/prefix}
vmlinuz=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}

# Linux's user headers (linux/fuse.h) beside musl's, nothing else.
mkdir -p "$out/kh"
for d in linux asm-generic; do ln -sfn "/usr/include/$d" "$out/kh/$d"; done
ln -sfn /usr/include/x86_64-linux-gnu/asm "$out/kh/asm"
for p in minfuse t_fuse finit; do
    clang --target=x86_64-linux-musl -std=c11 -D_GNU_SOURCE -nostdinc \
        -isystem "$MUSL/include" -isystem "$out/kh" -O2 -Wall -Wextra -Werror \
        -fno-pie -c "$here/$p.c" -o "$out/$p.o"
    ld.lld -static -o "$out/$p.elf" "$MUSL/lib/crt1.o" "$MUSL/lib/crti.o" \
        "$out/$p.o" "$MUSL/lib/libc.a" "$MUSL/lib/crtn.o"
done
export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.4} CGO_ENABLED=0 GOOS=linux GOARCH=amd64
(cd "$here/go" && go build -trimpath -o "$out/gohello.elf" ./gohello &&
    go build -trimpath -o "$out/goloop.elf" ./goloop)
python3 -I "$here/refmod.py" "$vmlinuz" "$out/fuse.ko"

{
    for d in bin lib lib64 lib/x86_64-linux-gnu proc sys dev tmp mnt etc; do echo "dir  $d 755"; done
    echo "text etc/motd 644 Welcome to Punix."     # the boot's mount selftest looks it up
    echo "chr  dev/console 600 5 1"
    echo "chr  dev/null 666 1 3"
    for p in minfuse t_fuse finit gohello goloop; do echo "file bin/$p 755 $out/$p.elf"; done
    echo "file lib/fuse.ko 644 $out/fuse.ko"
    echo "file bin/strace 755 /usr/bin/strace"
    ldd /usr/bin/strace | awk '$3 ~ /^\// { print $3 }' | while read -r l; do
        echo "file lib/x86_64-linux-gnu/$(basename "$l") 755 $(readlink -f "$l")"
    done
    echo "file lib64/ld-linux-x86-64.so.2 755 $(readlink -f /lib64/ld-linux-x86-64.so.2)"
} > "$out/fuse.manifest"
python3 -I "$root/tools/mkinitrd.py" "$out/fuse.manifest" "$out/fuse.cpio"
[ "${FUSE_BUILD_ONLY:-0}" = 1 ] && exit 0

[ $# -gt 0 ] || set -- c gohello gohello-min goloop goloop-min gofusermount death stall
timeout 300 qemu-system-x86_64 -cpu max -smp 2 -m 512M -display none -no-reboot \
    -serial "file:$out/console.txt" -kernel "$vmlinuz" -initrd "$out/fuse.cpio" \
    -append "console=ttyS0 rdinit=/bin/finit panic=-1 quiet -- $*" || true
python3 -I "$here/split.py" "$out/console.txt" "$out"
for s in "$@"; do
    [ -f "$out/$s.srv" ] && python3 -I "$here/decode.py" "$out/$s.srv" > "$out/$s.ops"
done
ls "$out"
