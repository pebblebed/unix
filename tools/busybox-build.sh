#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# Build busybox 1.36.1 statically against the musl prefix
# (tools/musl-build.sh) into user/bin/busybox: the shell of item 14
# (PLAN.md) and the applets its session uses, from allnoconfig plus
# the list below, so the binary carries nothing the kernel has not
# been asked for. ash is /bin/sh with job control (item 15: fg, bg,
# jobs, kill, ^C and ^Z to the foreground group, once the shell has
# a controlling terminal: `setsid -c sh`) and no line editing (the
# terminal's canonical mode edits); external commands are exec'd by
# path (the archive's hard links, user/initramfs.manifest), not run
# as applets in-process.
# Usage: tools/busybox-build.sh [srcdir] [musl prefix] [output]
set -eu
src=${1:-$HOME/src/busybox}
musl=${2:-$HOME/src/musl-src/prefix}
out=${3:-$(cd "$(dirname "$0")/.." && pwd)/user/bin/busybox}
if [ ! -d "$src" ]; then
    mkdir -p "$(dirname "$src")"
    git clone -q --depth 1 --branch 1_36_1 https://github.com/mirror/busybox "$src"
fi
[ -x "$musl/bin/musl-clang" ] || { echo "no musl prefix at $musl: run tools/musl-build.sh"; exit 1; }
cd "$src"
# The network applets want the kernel's uapi headers beside musl's
# (as test/sock/survey/survey.sh builds them): the host's, linked
# into the source tree, outside this repository.
mkdir -p kh
for d in linux asm-generic; do ln -sfn "/usr/include/$d" "kh/$d"; done
ln -sfn /usr/include/x86_64-linux-gnu/asm kh/asm
make -s allnoconfig
# Each option replaces its allnoconfig line (a duplicate appended
# after "# CONFIG_X is not set" is ignored by oldconfig). The link is
# static and not position-independent: the kernel's loader takes
# ET_EXEC (proc/exec.c), and clang's default is PIE.
set_opt() {
    name=${1%%=*}
    sed -i "/^# $name is not set\$/d; /^$name=/d" .config
    echo "$1" >> .config
}
for opt in \
    'CONFIG_STATIC=y' \
    'CONFIG_LFS=y' \
    'CONFIG_BUSYBOX_EXEC_PATH="/bin/busybox"' \
    'CONFIG_FEATURE_PREFER_APPLETS=n' \
    'CONFIG_FEATURE_USE_SENDFILE=n' \
    'CONFIG_SHELL_ASH=y' \
    'CONFIG_ASH=y' \
    'CONFIG_ASH_OPTIMIZE_FOR_SIZE=y' \
    'CONFIG_ASH_INTERNAL_GLOB=y' \
    'CONFIG_ASH_BASH_COMPAT=y' \
    'CONFIG_ASH_ECHO=y' \
    'CONFIG_ASH_PRINTF=y' \
    'CONFIG_ASH_TEST=y' \
    'CONFIG_ASH_HELP=y' \
    'CONFIG_ASH_GETOPTS=y' \
    'CONFIG_ASH_CMDCMD=y' \
    'CONFIG_ASH_ALIAS=y' \
    'CONFIG_ASH_EXPAND_PRMT=y' \
    'CONFIG_ASH_RANDOM_SUPPORT=y' \
    'CONFIG_ASH_JOB_CONTROL=y' \
    'CONFIG_ASH_IDLE_TIMEOUT=n' \
    'CONFIG_ASH_MAIL=n' \
    'CONFIG_SH_IS_ASH=y' \
    'CONFIG_BASH_IS_NONE=y' \
    'CONFIG_FEATURE_SH_MATH=y' \
    'CONFIG_FEATURE_SH_MATH_64=y' \
    'CONFIG_FEATURE_SH_STANDALONE=n' \
    'CONFIG_FEATURE_SH_NOFORK=n' \
    'CONFIG_FEATURE_SH_READ_FRAC=y' \
    'CONFIG_FEATURE_EDITING=n' \
    'CONFIG_ECHO=y' \
    'CONFIG_FEATURE_FANCY_ECHO=y' \
    'CONFIG_CAT=y' \
    'CONFIG_LS=y' \
    'CONFIG_FEATURE_LS_SORTFILES=y' \
    'CONFIG_FEATURE_LS_FILETYPES=y' \
    'CONFIG_FEATURE_LS_TIMESTAMPS=y' \
    'CONFIG_FEATURE_LS_USERNAME=y' \
    'CONFIG_PWD=y' \
    'CONFIG_TRUE=y' \
    'CONFIG_FALSE=y' \
    'CONFIG_TEST=y' \
    'CONFIG_TEST1=y' \
    'CONFIG_TEST2=y' \
    'CONFIG_UNAME=y' \
    'CONFIG_HEAD=y' \
    'CONFIG_FEATURE_FANCY_HEAD=y' \
    'CONFIG_TAIL=y' \
    'CONFIG_WC=y' \
    'CONFIG_ENV=y' \
    'CONFIG_PRINTF=y' \
    'CONFIG_SEQ=y' \
    'CONFIG_SLEEP=y' \
    'CONFIG_BASENAME=y' \
    'CONFIG_DIRNAME=y' \
    'CONFIG_CUT=y' \
    'CONFIG_TR=y' \
    'CONFIG_SORT=y' \
    'CONFIG_GREP=y' \
    'CONFIG_EXPR=y' \
    'CONFIG_EXPR_MATH_SUPPORT_64=y' \
    'CONFIG_ID=y' \
    'CONFIG_STAT=y' \
    'CONFIG_FEATURE_STAT_FORMAT=y' \
    'CONFIG_YES=y' \
    'CONFIG_XARGS=y' \
    'CONFIG_CMP=y' \
    'CONFIG_TEE=y' \
    'CONFIG_MKDIR=y' \
    'CONFIG_KILL=y' \
    'CONFIG_SETSID=y' \
    'CONFIG_DF=y' \
    'CONFIG_CP=y' \
    'CONFIG_MV=y' \
    'CONFIG_RM=y' \
    'CONFIG_RMDIR=y' \
    'CONFIG_TOUCH=y' \
    'CONFIG_LN=y' \
    'CONFIG_CHMOD=y' \
    'CONFIG_MKTEMP=y' \
    'CONFIG_DD=y' \
    'CONFIG_FEATURE_DD_IBS_OBS=y' \
    'CONFIG_SED=y' \
    'CONFIG_TAR=y' \
    'CONFIG_FEATURE_TAR_CREATE=y' \
    'CONFIG_VI=y' \
    'CONFIG_FEATURE_IPV6=y' \
    'CONFIG_VERBOSE_RESOLUTION_ERRORS=y' \
    'CONFIG_IFCONFIG=y' \
    'CONFIG_FEATURE_IFCONFIG_STATUS=y' \
    'CONFIG_ROUTE=y' \
    'CONFIG_IP=y' \
    'CONFIG_FEATURE_IP_ADDRESS=y' \
    'CONFIG_FEATURE_IP_LINK=y' \
    'CONFIG_FEATURE_IP_ROUTE=y' \
    'CONFIG_NETSTAT=y' \
    'CONFIG_FEATURE_NETSTAT_WIDE=y' \
    'CONFIG_NSLOOKUP=y' \
    'CONFIG_FEATURE_NSLOOKUP_BIG=y' \
    'CONFIG_PING=y' \
    'CONFIG_FEATURE_FANCY_PING=y' \
    'CONFIG_WGET=y' \
    'CONFIG_FEATURE_WGET_TIMEOUT=y' \
    'CONFIG_NC=y' \
    'CONFIG_NC_SERVER=y' \
    'CONFIG_NC_EXTRA=y' \
    'CONFIG_TELNET=y' \
    'CONFIG_PIE=n' \
    "CONFIG_EXTRA_CFLAGS=\"-fno-pie -isystem $src/kh\"" \
    'CONFIG_EXTRA_LDFLAGS="-no-pie"'
do
    set_opt "$opt"
done
yes "" | make -s oldconfig > /dev/null
grep -q '^CONFIG_STATIC=y' .config || { echo "busybox: CONFIG_STATIC did not take"; exit 1; }
make -s -j"$(nproc)" CC="$musl/bin/musl-clang" HOSTCC=cc busybox
file busybox | grep -q "statically linked" || { echo "busybox: not a static executable:"; file busybox; exit 1; }
mkdir -p "$(dirname "$out")"
cp busybox "$out"
echo "busybox in $out: $(ls -l "$out" | awk '{print $5}') bytes; the applets are user/initramfs.manifest's links"
