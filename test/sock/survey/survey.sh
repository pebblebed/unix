#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The socket probes of PLAN.md's n2a (doc/sock-survey.md), kept out
# of the gate: nothing in test/boot or test/diff names them. Builds a
# busybox 1.36.1 with its network applets (not user/bin/busybox, which
# has none), t_resolv, t_unixfd and sinit static against musl, the Go
# probes httpget, httpserve and dnsone with the module proxy's Go;
# takes the virtio-net modules out of Alpine's netboot initramfs
# (test/netd/refmods.py); carries this machine's strace and its
# libraries into an initramfs; starts the host's peers (an HTTP
# server on 127.0.0.1:8080, a line on 127.0.0.1:7001), boots the
# reference kernel on QEMU's user network, and splits the console
# into OUTDIR/<case>.st (each trace) and console.txt. With KERNEL
# (this kernel's build/kernel.bin) it boots that instead, init=/bin/
# sinit, on an image with no strace and no modules: each case's output
# and exit status only.
# Usage: test/sock/survey/survey.sh OUTDIR [KERNEL]
set -eu
out=$(mkdir -p "$1" && cd "$1" && pwd)
punix=${2:+$(cd "$(dirname "$2")" && pwd)/$(basename "$2")}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
MUSL=${MUSL:-$HOME/src/musl-src/prefix}
vmlinuz=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}
bbsrc=${BUSYBOX_NET_SRC:-$HOME/src/busybox-net}

# busybox with the network applets: allnoconfig, the shell and a few
# utilities for survey.rc, then the applets surveyed.
# Linux's user headers (busybox's ip wants linux/ and asm/) beside
# musl's, nothing else.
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
            CONFIG_ASH_ECHO=y CONFIG_ASH_TEST=y CONFIG_ECHO=y CONFIG_CAT=y CONFIG_SLEEP=y \
            CONFIG_FEATURE_IPV6=y CONFIG_VERBOSE_RESOLUTION_ERRORS=y \
            CONFIG_IFCONFIG=y CONFIG_FEATURE_IFCONFIG_STATUS=y CONFIG_ROUTE=y \
            CONFIG_IP=y CONFIG_FEATURE_IP_ADDRESS=y CONFIG_FEATURE_IP_LINK=y \
            CONFIG_FEATURE_IP_ROUTE=y CONFIG_NETSTAT=y CONFIG_FEATURE_NETSTAT_WIDE=y \
            CONFIG_NSLOOKUP=y CONFIG_FEATURE_NSLOOKUP_BIG=y CONFIG_PING=y \
            CONFIG_FEATURE_FANCY_PING=y CONFIG_WGET=y CONFIG_FEATURE_WGET_TIMEOUT=y \
            CONFIG_NC=y CONFIG_NC_SERVER=y CONFIG_NC_EXTRA=y CONFIG_TELNET=y; do
            name=${opt%%=*}
            sed -i "/^# $name is not set\$/d; /^$name=/d" .config
            echo "$opt" >> .config
        done
        yes "" | make -s oldconfig > /dev/null 2>&1
        make -s -j"$(nproc)" CC="$MUSL/bin/musl-clang" HOSTCC=cc busybox 2> "$out/busybox.log"
    )
    cp "$bbsrc/busybox" "$out/busybox"
fi

for p in sinit t_resolv t_unixfd; do
    src=$here/$p.c
    [ $p = t_resolv ] && src=$here/../../../user/t_resolv.c   # a judge since n2c (PLAN.md)
    clang --target=x86_64-linux-musl -std=c11 -D_GNU_SOURCE -nostdinc -isystem "$MUSL/include" \
        -O2 -Wall -Wextra -Werror -fno-pie -c "$src" -o "$out/$p.o"
    ld.lld -static -o "$out/$p.elf" "$MUSL/lib/crt1.o" "$MUSL/lib/crti.o" \
        "$out/$p.o" "$MUSL/lib/libc.a" "$MUSL/lib/crtn.o"
done
export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.4} CGO_ENABLED=0 GOOS=linux GOARCH=amd64
(cd "$here/go" && go build -trimpath -o "$out/httpget.elf" ./httpget &&
    go build -trimpath -o "$out/httpserve.elf" ./httpserve &&
    go build -trimpath -o "$out/dnsone.elf" ./dnsone)
python3 -I "$root/test/netd/refmods.py" "$out/mods" "$vmlinuz" > /dev/null

mkdir -p "$out/www"
echo "a page from the host" > "$out/www/index.txt"
printf '127.0.0.1 localhost\n' > "$out/hosts"
printf 'nameserver 127.0.0.1\n' > "$out/resolv.conf"
printf 'the socket survey\n' > "$out/motd"      # this kernel's boot selftest reads /etc/motd
{
    for d in bin etc lib lib64 lib/x86_64-linux-gnu proc sys dev tmp; do echo "dir  $d 755"; done
    echo "chr  dev/console 600 5 1"
    echo "chr  dev/null 666 1 3"
    echo "file bin/busybox 755 $out/busybox"
    for a in sh echo cat sleep ifconfig route ip netstat nslookup ping wget nc telnet; do
        echo "link bin/$a bin/busybox"
    done
    for p in sinit t_resolv t_unixfd httpget httpserve dnsone; do echo "file bin/$p 755 $out/$p.elf"; done
    echo "file etc/survey.rc 644 $here/survey.rc"
    for f in hosts resolv.conf motd; do echo "file etc/$f 644 $out/$f"; done
    if [ -z "$punix" ]; then
        for m in failover net_failover virtio_net; do echo "file lib/$m.ko 644 $out/mods/$m.ko"; done
        echo "file bin/strace 755 /usr/bin/strace"
        ldd /usr/bin/strace | awk '$3 ~ /^\// { print $3 }' | while read -r l; do
            echo "file lib/x86_64-linux-gnu/$(basename "$l") 755 $(readlink -f "$l")"
        done
        echo "file lib64/ld-linux-x86-64.so.2 755 $(readlink -f /lib64/ld-linux-x86-64.so.2)"
    fi
} > "$out/sock.manifest"
python3 -I "$root/tools/mkinitrd.py" "$out/sock.manifest" "$out/sock.cpio"

python3 -I -m http.server -b 127.0.0.1 -d "$out/www" 8080 > "$out/http.log" 2>&1 &
hpid=$!
python3 -I "$root/test/netd/serve.py" 127.0.0.1 7001 "a line from the host" > "$out/line.log" 2>&1 &
lpid=$!
trap 'kill $hpid $lpid 2>/dev/null || true' EXIT
sleep 1
if [ -n "$punix" ]; then
    set -- -kernel "$punix" -append "init=/bin/sinit"
else
    set -- -kernel "$vmlinuz" -append "console=ttyS0 rdinit=/bin/sinit panic=-1 quiet"
fi
timeout 300 qemu-system-x86_64 -cpu max -smp 2 -m 512M -display none -no-reboot \
    -netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0 \
    -serial "file:$out/console.txt" -initrd "$out/sock.cpio" "$@" || true
python3 -I "$root/user/fuse/split.py" "$out/console.txt" "$out"
ls "$out"
