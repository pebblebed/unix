# Copyright 2026 Pebblebed Management Company, LLC.
# Run by Alpine ash as PID 1. Use explicit BusyBox invocations so each
# applet crosses exec and loads musl again, even with standalone ash.
set -eo pipefail
trap 'echo "Alpine script exited $? at line $LINENO"' EXIT
export PATH=/bin:/sbin:/usr/bin
busybox mount -t tmpfs tmpfs /mnt
cd /mnt
busybox > banner
busybox head -1 banner
busybox uname -a
busybox env | busybox grep '^PWD=/mnt$'

echo '--- proc ---'
busybox cat /proc/self/maps > maps
busybox grep 'r-xp .* /bin/busybox$' maps
busybox grep '\[stack\]$' maps
busybox cat /proc/self/status > status
busybox grep '^Name:.*busybox$' status
busybox grep '^PPid:.*1$' status
busybox readlink /proc/self/exe | busybox grep -x /bin/busybox
busybox ls -1 /proc | busybox grep -x self
busybox ps > processes
busybox grep '^PID .*COMMAND' processes
busybox wc -l processes

echo '--- pipelines and tmpfs ---'
printf 'beta\nalpha\ngamma\n' > words
( cd / && busybox sort /mnt/words ) | busybox head -2 | busybox tail -1 > result
[ "$PWD" = /mnt ]
[ "$(busybox cat result)" = beta ]
busybox grep alpha words | busybox sed s/alpha/yes/ | busybox awk '{print $1}' > result
[ "$(busybox cat result)" = yes ]
[ "$(busybox wc -l < words)" -eq 3 ]
busybox dd if=words of=copy bs=4
busybox cmp copy words
busybox ln -s copy sym
busybox ln copy hard
busybox mv hard renamed
[ ! -e hard ]
busybox truncate -s 4 renamed
busybox stat -c '%s %h' copy | busybox grep -x '4 2'
[ "$(busybox cat sym)" = beta ]
busybox --list > applets
if busybox grep -qx flock applets; then
    busybox flock -n lock /bin/ash -c 'echo locked' | busybox grep -x locked
fi
busybox tar cf archive.tar words
busybox mv words original
busybox tar xf archive.tar
busybox cmp words original

if [ -x /sbin/apk ]; then
    echo '--- apk ---'
    apk --version | busybox grep '^apk-tools .*x86_64'
    # apk-tools 2.14 prints help and returns 1.
    rc=0
    apk --help > help 2>&1 || rc=$?
    [ "$rc" -eq 1 ]
    busybox grep '^usage: apk ' help
    busybox mkdir root
    apk --root /mnt/root --initdb --no-network --no-progress add
    [ -f root/lib/apk/db/installed ]
    rc=0
    apk --root /mnt/root --no-network add busybox > missing 2>&1 || rc=$?
    [ "$rc" -eq 1 ]
    busybox grep 'busybox (no such package)' missing
    if [ -f /alpine-keys.apk ]; then
        apk --keys-dir /etc/apk/keys verify /alpine-keys.apk
        apk --root /mnt/root --keys-dir /etc/apk/keys --no-network --no-progress \
            add --force-non-repository /alpine-keys.apk
        apk --root /mnt/root --no-network info -e alpine-keys
        key=alpine-devel@lists.alpinelinux.org-6165ee59.rsa.pub
        busybox cmp "/etc/apk/keys/$key" "root/etc/apk/keys/$key"
    fi
fi

echo '--- other Alpine executables ---'
if [ -x /bin/kmod ]; then
    kmod --version | busybox grep '^kmod version'
fi
if [ -x /sbin/nlplug-findfs ]; then
    nlplug-findfs --help 2>&1 | busybox grep '^usage: nlplug-findfs'
fi
if [ -x /usr/bin/ssl_client ]; then
    ssl_client -h 2>&1 | busybox grep '^usage: ssl_client'
fi
if [ -x /usr/bin/getconf ]; then
    getconf PAGESIZE | busybox grep -x 4096
fi
if [ -x /usr/bin/getent ]; then
    getent hosts 127.0.0.1 | busybox grep '^127\.0\.0\.1 '
fi
if [ -x /usr/bin/iconv ]; then
    iconv -f UTF-8 -t UTF-8 < words > converted
    busybox cmp words converted
fi
if [ -x /usr/bin/scanelf ]; then
    scanelf -i /bin/busybox | busybox grep 'ET_DYN /lib/ld-musl-x86_64.so.1'
fi
trap - EXIT
echo ALPINE OK
