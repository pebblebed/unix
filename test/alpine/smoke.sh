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
busybox grep 'r-xp .* /lib/ld-musl-x86_64\.so\.1$' maps
busybox grep '\[stack\]$' maps
busybox cat /proc/self/status > status
busybox grep '^Name:.*busybox$' status
busybox grep '^PPid:.*1$' status
busybox readlink /proc/self/exe | busybox grep -x /bin/busybox
busybox ls -1 /proc | busybox grep -x self
busybox ps > processes
busybox grep '^PID .*COMMAND' processes
busybox awk '
    $1 == 1 && /busybox/ { init = 1; print }
    $1 ~ /^[0-9]+$/ && $1 > 1 && /busybox/ { child = 1; print }
    END { exit !(init && child) }
' processes
# free reports KiB. Allow for reserved memory in the 256 MiB VM.
busybox free | busybox awk '
    $1 == "Mem:" {
        print
        ok = $2 >= 240 * 1024 && $2 <= 256 * 1024 && $4 > 0 && $4 < $2
    }
    END { exit !ok }
'
busybox uptime | busybox grep ' up [0-9].*load average:'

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

# Grow a single awk record beyond the musl mmap threshold.
busybox head -c 524288 /dev/zero | busybox tr "\000" a |
    busybox awk '{print length}' | busybox grep -x 524288

echo '--- tmpfs FIFO ---'
busybox mkfifo channel
[ -p channel ]
( echo rendezvous > channel ) &
writer=$!
busybox cat channel > received
wait "$writer"
busybox grep -x rendezvous received

echo '--- TCP loopback ---'
wait_ready() {
    until busybox grep -q "$1" "$2"; do
        kill -0 "$3" || { busybox cat "$2"; exit 1; }
        busybox sleep 0.1
    done
}
# Keep the socket service running for the lifetime of the VM.
/bin/netd -dev none -nebula none > netd.log 2>&1 &
wait_ready 'netsock: kernel ' netd.log "$!"
echo 'Alpine TCP' > message
busybox nc -nv -l -s 127.0.0.1 -p 8123 < message > /dev/null 2> listener.log &
server=$!
wait_ready 'listening on' listener.log "$server"
busybox nc -n 127.0.0.1 8123 < /dev/null > reply
wait "$server"
busybox cmp message reply
echo 'TCP OK'

if [ -x /usr/bin/python3 ]; then
    python3 --version
    python3 -B -c 'import json, sqlite3, math
db = sqlite3.connect(":memory:")
print(json.dumps(db.execute("select ?", (math.sqrt(81),)).fetchone()))' |
        busybox grep -Fx '[9.0]'
    # A single -c argument longer than 255 bytes fails on 089b1730.
    python3 -B - <<'PY'
import os, socket, subprocess
assert os.getcwd() == "/mnt"
assert subprocess.check_output(["/bin/busybox", "echo", "child"]) == b"child\n"
with socket.socket(socket.AF_UNIX) as server, socket.socket(socket.AF_UNIX) as client:
    server.bind("/mnt/sock")
    server.listen()
    client.connect("/mnt/sock")
    peer, _ = server.accept()
    with peer:
        client.sendall(b"x")
        assert peer.recv(1) == b"x"
os.unlink("/mnt/sock")
print("AF_UNIX OK")
PY
fi
if [ -x /usr/bin/make ]; then
    make --version
fi
if [ -x /usr/bin/gcc ]; then
    gcc --version
    busybox cat > hello.c <<'EOF'
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

int main(void)
{
    int dir = open(".", O_RDONLY | O_DIRECTORY);
    if (dir < 0 || chdir("/") || fchdir(dir) || access("hello.c", R_OK))
        return 1;
    close(dir);
    puts("Hello from Alpine");
}
EOF
    # Linked by hand since before PEB-1225, when the normal collect2
    # invocation exceeded the exec argument limits.
    gcc -c hello.c -o hello.o
    ld -dynamic-linker /lib/ld-musl-x86_64.so.1 -o hello \
        /usr/lib/crt1.o /usr/lib/crti.o hello.o -lc /usr/lib/crtn.o
    readelf -l hello |
        busybox grep -F 'Requesting program interpreter: /lib/ld-musl-x86_64.so.1'
    ./hello | busybox grep -x 'Hello from Alpine'
fi

echo '--- chroot and pivot_root ---'
busybox mkdir bin lib etc old
busybox cp /bin/busybox bin/
busybox cp /lib/ld-musl-x86_64.so.1 lib/
busybox chroot /mnt /bin/busybox ash -ec '
    [ ! -e /smoke.sh ]
    echo chroot > /etc/test
'
busybox grep -x chroot etc/test
busybox pivot_root . old
cd /
[ -f /old/smoke.sh ]
/bin/busybox ash -ec '
    /bin/busybox grep -x chroot /etc/test
    echo writable > /etc/test
    /bin/busybox grep -x writable /etc/test
'
trap - EXIT
echo ALPINE OK
