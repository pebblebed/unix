#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# A busybox 1.36.1 with the network applets the netd judge runs
# (wget, nc, nslookup with its own resolver, n2c's; ifconfig and
# route set up the reference kernel's own interface), static against musl, as test/sock/survey/survey.sh
# builds its larger one. user/bin/busybox has none of them. The
# source is cloned once into BUSYBOX_NET_SRC (~/src/busybox-net,
# the survey's); the binary is OUT, rebuilt only when missing. Not in
# the gate.
# Usage: test/netd/bbnet.sh OUT
set -eu
out=$1
[ -x "$out" ] && exit 0
MUSL=${MUSL:-$HOME/src/musl-src/prefix}
src=${BUSYBOX_NET_SRC:-$HOME/src/busybox-net}
root=$(cd "$(dirname "$0")/../.." && pwd)
[ -x "$MUSL/bin/musl-clang" ] || "$root/tools/musl-build.sh"
mkdir -p "$(dirname "$out")"
dir=$(cd "$(dirname "$out")" && pwd)
out=$dir/$(basename "$out")
# Linux's user headers (busybox's applets want linux/ and asm/) beside
# musl's, nothing else.
mkdir -p "$dir/kh"
for d in linux asm-generic; do ln -sfn "/usr/include/$d" "$dir/kh/$d"; done
ln -sfn /usr/include/x86_64-linux-gnu/asm "$dir/kh/asm"
[ -d "$src" ] || git clone -q --depth 1 --branch 1_36_1 https://github.com/mirror/busybox "$src"
cd "$src"
make -s allnoconfig
for opt in CONFIG_STATIC=y CONFIG_LFS=y CONFIG_PIE=n \
    "CONFIG_EXTRA_CFLAGS=\"-fno-pie -isystem $dir/kh\"" 'CONFIG_EXTRA_LDFLAGS="-no-pie"' \
    'CONFIG_BUSYBOX_EXEC_PATH="/bin/busybox"' CONFIG_FEATURE_USE_SENDFILE=n \
    CONFIG_VERBOSE_RESOLUTION_ERRORS=y CONFIG_IFCONFIG=y CONFIG_ROUTE=y \
    CONFIG_WGET=y CONFIG_FEATURE_WGET_TIMEOUT=y CONFIG_NC=y CONFIG_NC_EXTRA=y \
    CONFIG_NSLOOKUP=y CONFIG_FEATURE_NSLOOKUP_BIG=y; do
    name=${opt%%=*}
    sed -i "/^# $name is not set\$/d; /^$name=/d" .config
    echo "$opt" >> .config
done
yes "" | make -s oldconfig > /dev/null 2>&1
make -s -j"$(nproc)" CC="$MUSL/bin/musl-clang" HOSTCC=cc busybox 2> "$dir/bbnet.log"
cp busybox "$out"
echo "bbnet: $out"
