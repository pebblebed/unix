#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The tmpfs probes of PLAN.md's w2a (doc/tmpfs-survey.md), kept out of
# the gate: nothing in test/boot or test/diff names them. Builds a
# busybox 1.36.1 with the file applets surveyed (not user/bin/busybox,
# which has few of them), t_tmp and tinit static against musl, tmpgo
# with the module proxy's Go; carries this machine's strace and its
# libraries into an initramfs, boots the reference kernel on it with
# a tmpfs on /tmp, and splits the console into OUTDIR/<case>.st (each
# trace) and console.txt; calls.py then prints each case's writing
# calls (OUTDIR/calls.txt).
# Usage: test/tmpfs/survey/survey.sh OUTDIR
set -eu
out=$(mkdir -p "$1" && cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
MUSL=${MUSL:-$HOME/src/musl-src/prefix}
vmlinuz=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}
bbsrc=${BUSYBOX_FILES_SRC:-$HOME/src/busybox-files}

mkdir -p "$out/kh"
for d in linux asm-generic; do ln -sfn "/usr/include/$d" "$out/kh/$d"; done
ln -sfn /usr/include/x86_64-linux-gnu/asm "$out/kh/asm"
if [ ! -x "$out/busybox" ]; then
    [ -d "$bbsrc" ] || git clone -q --depth 1 --branch 1_36_1 https://github.com/mirror/busybox "$bbsrc"
    (
        cd "$bbsrc"
        make -s allnoconfig
        for opt in CONFIG_STATIC=y CONFIG_LFS=y CONFIG_PIE=n \
            "CONFIG_EXTRA_CFLAGS=\"-fno-pie -isystem $out/kh\"" 'CONFIG_EXTRA_LDFLAGS="-no-pie"' \
            'CONFIG_BUSYBOX_EXEC_PATH="/bin/busybox"' CONFIG_FEATURE_USE_SENDFILE=n \
            CONFIG_SHELL_ASH=y CONFIG_ASH=y CONFIG_SH_IS_ASH=y CONFIG_BASH_IS_NONE=y \
            CONFIG_ASH_ECHO=y CONFIG_ASH_PRINTF=y CONFIG_ASH_TEST=y CONFIG_ECHO=y \
            CONFIG_CAT=y CONFIG_CP=y CONFIG_MV=y CONFIG_RM=y CONFIG_MKDIR=y \
            CONFIG_RMDIR=y CONFIG_TOUCH=y CONFIG_LN=y CONFIG_CHMOD=y CONFIG_MKTEMP=y \
            CONFIG_TEE=y CONFIG_DD=y CONFIG_SED=y CONFIG_TAR=y CONFIG_VI=y CONFIG_LS=y \
            CONFIG_PRINTF=y CONFIG_SLEEP=y CONFIG_FEATURE_TAR_CREATE=y \
            CONFIG_FEATURE_DD_IBS_OBS=y; do
            name=${opt%%=*}
            sed -i "/^# $name is not set\$/d; /^$name=/d" .config
            echo "$opt" >> .config
        done
        yes "" | make -s oldconfig > /dev/null 2>&1
        make -s -j"$(nproc)" CC="$MUSL/bin/musl-clang" HOSTCC=cc busybox 2> "$out/busybox.log"
    )
    cp "$bbsrc/busybox" "$out/busybox"
    cp "$bbsrc/.config" "$out/busybox.config"
fi

for p in tinit t_tmp; do
    clang --target=x86_64-linux-musl -std=c11 -D_GNU_SOURCE -nostdinc -isystem "$MUSL/include" \
        -isystem "$out/kh" -O2 -Wall -Wextra -Werror -fno-pie -c "$here/$p.c" -o "$out/$p.o"
    ld.lld -static -o "$out/$p.elf" "$MUSL/lib/crt1.o" "$MUSL/lib/crti.o" \
        "$out/$p.o" "$MUSL/lib/libc.a" "$MUSL/lib/crtn.o"
done
export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.4} CGO_ENABLED=0 GOOS=linux GOARCH=amd64
(cd "$here/go" && go build -trimpath -o "$out/tmpgo.elf" ./tmpgo)

printf 'the tmpfs survey\nx marks a line\n' > "$out/motd"
{
    for d in bin etc lib lib64 lib/x86_64-linux-gnu proc dev tmp; do echo "dir  $d 755"; done
    echo "chr  dev/console 600 5 1"
    echo "chr  dev/null 666 1 3"
    echo "file bin/busybox 755 $out/busybox"
    for a in sh echo cat cp mv rm mkdir rmdir touch ln chmod mktemp tee dd sed tar vi ls printf sleep; do
        echo "link bin/$a bin/busybox"
    done
    for p in tinit t_tmp tmpgo; do echo "file bin/$p 755 $out/$p.elf"; done
    echo "file etc/survey.rc 644 $here/survey.rc"
    echo "file etc/motd 644 $out/motd"
    echo "file bin/strace 755 /usr/bin/strace"
    ldd /usr/bin/strace | awk '$3 ~ /^\// { print $3 }' | while read -r l; do
        echo "file lib/x86_64-linux-gnu/$(basename "$l") 755 $(readlink -f "$l")"
    done
    echo "file lib64/ld-linux-x86-64.so.2 755 $(readlink -f /lib64/ld-linux-x86-64.so.2)"
} > "$out/tmpfs.manifest"
python3 -I "$root/tools/mkinitrd.py" "$out/tmpfs.manifest" "$out/tmpfs.cpio"

timeout 300 qemu-system-x86_64 -cpu max -smp 2 -m 512M -display none -no-reboot \
    -serial "file:$out/console.txt" -kernel "$vmlinuz" -initrd "$out/tmpfs.cpio" \
    -append "console=ttyS0 rdinit=/bin/tinit panic=-1 quiet" || true
python3 -I "$root/user/fuse/split.py" "$out/console.txt" "$out"
python3 -I "$here/calls.py" "$out" > "$out/calls.txt"
ls "$out"
