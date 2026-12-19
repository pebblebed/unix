# Alpine 3.21 on Punix

## Offline smoke test

From the repository root, with Python 3.9+ and qemu-system-x86_64
on PATH, run

    LEAN_NUM_THREADS=2 LEAN_THREADS=2 make -j4 build/kernel.bin
    test/alpine/run.sh build/kernel.bin
    PUNIX_ACCEL=kvm test/alpine/run.sh build/kernel.bin

Set `PUNIX_POISON=1` to boot Punix with `poison=1` in the smoke
test or shell. The serial log reports `mem: poison on`.

TCG is the default. KVM requires read/write access to /dev/kvm.
Both use tools/accel.sh, four CPUs and no NIC. Both launchers
default to 256 MiB. Set `ALPINE_MEM` to change guest RAM, for
example `512M` or `1G`. The smoke test checks the requested size
with up to 16 MiB reserved. The default Alpine input is

    /home/kma/src/linux-images/alpine-3.21/initramfs-virt

Punix delegates TCP to netd even for loopback. The launcher uses
ALPINE_NETD or build/netd/netd. If neither is supplied, it builds
the daemon in a temporary directory using user/go/netd/build.sh
with GOPROXY=off. This needs Go with the toolchain and modules
already cached. On a cold host, stage a matching netd binary in
advance and point ALPINE_NETD at it. No guest or host downloads
are part of the test.

The packer prints SHA-256 digests and copies selected Alpine
programs, musl, shared libraries, links and signing keys into a
newc image. It checks the x86-64 ELF interpreter against
/lib/ld-musl-x86_64.so.1. The image includes console devices,
the socket service and the test script. There are no repositories
or preinstalled package database. The launcher removes its scratch
directory on exit. Redirect stdout to build/alpine-tcg.log to save
the serial transcript.

Punix passes init= as argv[0]. The relative link `-ash` selects
BusyBox login ash. Its /etc/profile execs /bin/ash /smoke.sh
before the first interactive read. The host requires ALPINE OK
and PID 1 status zero, then terminates QEMU. Timeout (300 seconds),
early EOF, panic, halt, unhandled exception, Alpine user fault or
ENOSYS for mremap (25), sysinfo (99) or mknodat (259) fails the run.
The kernel deliberately faults one thread at 0x10000000 during the
earlier ring 3 selftest.

## Interactive launcher

    test/alpine/shell.sh build/kernel.bin
    test/alpine/shell.sh build/kernel.bin --net

The shell starts offline by default. PID 1 copies the Alpine
programs, libraries, keys and any overlay onto tmpfs and runs
`pivot_root`. The original image remains under /old. Device links
point into /old/dev. The new root has its own proc mount and a
separate tmpfs on /dev/shm. The startup profile is absent from the
new /etc so a login subshell leaves the session intact.

BusyBox installs its applets under /bin. Try these at the prompt.

    ls /
    cat /proc/self/status
    ps
    free
    uptime
    echo alpine | awk '{print toupper($1)}'
    vi --help
    mkdir /root/hi
    touch /etc/foo /dev/shm/test
    ash -l -c 'ls /root /dev/shm'
    exit 0

Punix reports PID 1 status zero. Press Ctrl-A then x to quit QEMU.
Job control is disabled. All changes disappear when the VM exits.

### Networking and packages

Only `--net` attaches a virtio NIC with QEMU user networking. The
shell starts netd without Nebula and waits up to about ten seconds
for a DHCP lease and the socket service. Check /var/netd.log for
details. netd answers DNS on 127.0.0.1. The default repositories
are Alpine v3.21 main and community over HTTP.

The shell initializes an empty database offline. The files copied
from the boot image are outside apk's package database. apk-tools
2.14.13 accepts `--initdb` with `add` and rejects `apk --initdb update`
with "unrecognized option: initdb". At the prompt use

    apk update
    apk add alpine-keys
    apk info -e alpine-keys

## Live internet demo

From the host, give the writable tmpfs more room.

    ALPINE_MEM=512M test/alpine/shell.sh build/kernel.bin --net

At the ash prompt, select just the v3.21 main repository.

    repo=http://dl-cdn.alpinelinux.org/alpine/v3.21/main
    echo "$repo" > /etc/apk/repositories
    apk update && apk add python3
    python3 -c 'import json, math; print(json.dumps([math.sqrt(81)]))'
    apk add jq
    echo '{"ok":true}' | jq .ok

To build and run a C program in the same shell, use

    apk add gcc musl-dev
    echo 'int main(void){return 0;}' > /tmp/a.c
    gcc /tmp/a.c -o /tmp/a && /tmp/a && echo C-OK

### Live results on 96a1a9ab

With TCG and 512 MiB, ash reached the prompt in 1.68 s. DHCP gave
the guest 10.0.2.15. With only main enabled, apk fetched the signed
index from dl-cdn.alpinelinux.org without the earlier IO ERROR.
This boot used no overlay or local packages. Host wall times below
run from submitting each command to receiving its exit status.

| Command or probe | Seconds | Result |
| --- | ---: | --- |
| apk update | 1.19 | 5,542 packages |
| apk add jq | 1.66 | jq 1.8.2-r0, 1 MiB in 3 packages total |
| jq .ok | 0.09 | true |
| apk add python3 | 30.57 | 3.12.16-r0, 45 MiB in 23 packages total |
| Python JSON and math | 0.80 | [9.0] |
| apk add gcc musl-dev | 76.86 | 206 MiB in 34 packages total |
| Compile, link and run | 0.53 | C-OK |

All commands returned zero. We installed jq first, then Python,
then GCC 14.2.0-r4 and musl-dev 1.2.5-r12 in the same guest.
Of 524,160 KiB reported by free, 434,976 were free at the prompt,
372,632 after Python and 194,532 after the compiler install.

A fresh 512 MiB boot reached ash in 1.85 s. With both default
repositories enabled, apk update listed 25,398 packages in 5.01 s.
Installing Python first took 21.98 s (44 MiB in 21 packages).
The same JSON probe printed `[9.0]` in 0.62 s.

Python nonblocking sockets hit PEB-1242 (FIONBIO) on this kernel.
It is mended at `db826a53`. The following probe raised
`OSError: [Errno 25] Not a tty` and exited 1 in 0.21 s without an
additional ENOSYS line.

    python3 -c 'import socket; socket.socket().setblocking(False)'

### Local HTTP test

On the host, put the signed v3.21 main x86_64 index and package in
build/repo/x86_64 as APKINDEX.tar.gz and alpine-keys-2.5-r0.apk.
Start a standard Python server with no delays or chunk limits.

    python3 -m http.server 18543 --bind 127.0.0.1 --directory build/repo

In a fresh `--net` guest, use QEMU's address for the host.

    echo http://10.0.2.2:18543 > /etc/apk/repositories
    apk update
    apk add alpine-keys
    apk info -e alpine-keys

On 96a1a9ab the 512 MiB guest reached ash in 1.86 s. The server
returned HTTP 200 for both files. The 487,577-byte index yielded
5,542 packages in 2.40 s. The 13,327-byte package installed in
0.45 s. The lookup printed alpine-keys in 0.05 s. All three
commands returned zero without the old 256-byte pacing workaround.

### TCG regression checks on 96a1a9ab

All offline runs used `-nic none`. The default smoke passed in
2.37 s with 262,016 KiB reported by free. With ALPINE_MEM=512M it
passed in 1.86 s with 524,160 KiB. At 256 MiB the cached Python
and GCC overlays passed separately in 6.16 s and 2.98 s.
The offline shell reached ash in 1.51 s. An awk pipeline printed
ALPINE and a login subshell saw files created in /etc and /dev/shm.

Each smoke logged ENOSYS 40, 157 and 38. The offline shell logged
only 40. The live and local HTTP shells logged 40 and 157. All
boots ended with PID 1 status zero.

## Results on 089b1730

The full kernel build produced this SHA-256 digest.

    0ff10409a770b643479b4a577085cf6c4a0ab802f6d8a12c242ea7f5ace9c862

| Input | TCG | ENOSYS numbers |
| --- | --- | --- |
| initramfs-virt | PASS twice | 38, 40, 157 |
| minirootfs 3.21.10 + alpine-keys | PASS | 38, 40, 157, 272 |
| initramfs + Python overlay | PASS | 38, 40, 157 |
| initramfs + GCC overlay | PASS | 38, 40, 157 |

Each run ended with PID 1 status zero. None logged ENOSYS for 25,
99 or 259. On `a049913b`, ps printed only its header and sysinfo
returned ENOSYS. The smoke test now requires BusyBox rows for PID 1
and a child, a memory total of 240 to 256 MiB with some RAM in use
and some free, and uptime with a load average. It checks separate
executable mappings for /bin/busybox and /lib/ld-musl-x86_64.so.1
in /proc/self/maps.

Selected serial lines across runs follow.

    BusyBox v1.37.0 (2025-11-23 13:10:04 UTC) multi-call binary.
    Punix punix 6.12.0-punix #1 SMP Punix x86_64 Linux
    apk-tools 2.14.13, compiled for x86_64.
    OK: 0 MiB in 0 packages
    /alpine-keys.apk: 0 - OK
    (1/1) Installing alpine-keys (2.5-r0)
    OK: 0 MiB in 1 packages
    kmod version 33
    ET_DYN /lib/ld-musl-x86_64.so.1 /bin/busybox
    524288
    --- tmpfs FIFO ---
    rendezvous
    --- TCP loopback ---
    TCP OK
    --- chroot and pivot_root ---
    chroot
    chroot
    writable
    ALPINE OK
    proc: pid 1 exited with status 0 and no parent

Both inputs ran dynamic BusyBox, apk and ssl_client. The initramfs
added kmod and nlplug-findfs. The minirootfs added getconf (4096),
getent (numeric loopback), iconv (UTF-8 round trip) and scanelf.
The ssl_client and nlplug-findfs probes only checked usage text.

BusyBox exercised /proc/self/{maps,status,exe}, ps, env, pipelines,
subshells, sort, sed, awk, dd, links, rename, truncate, flock and
a tar round trip. A 512 KiB record made awk grow its input buffer.
Host strace with the same Alpine BusyBox and musl showed three
MREMAP_MAYMOVE calls growing 196608 bytes to 659456. Punix checked
the resulting length and absence of ENOSYS. Its log does not count
successful remaps or establish whether file pages were evicted.

BusyBox mkfifo created a named pipe on /mnt (tmpfs). Ash checked
its type, started a background writer, read to EOF with cat, waited
for the writer and checked the payload. For TCP, netd ran with
`-dev none -nebula none`. An nc listener bound 127.0.0.1:8123,
accepted a second nc's connection and sent a file checked by cmp.
A wildcard bind returned Address not available without an overlay.
The test waits for both services to announce readiness. It leaves
netd running until QEMU exits. An earlier attempt to terminate and
wait for netd stalled after TCP OK.

The script copied BusyBox and musl to /mnt. BusyBox chroot ran
ash there, checked that /smoke.sh was hidden and wrote /etc/test.
After `pivot_root . old`, PID 1 changed to /, found /old/smoke.sh
and executed a fresh dynamic ash. It verified the previous contents,
overwrote /etc/test and read back writable using the new BusyBox.

## Local packages and alternate roots

The host fetched the optional inputs under /tmp/alpine-probe from
`https://dl-cdn.alpinelinux.org/alpine/v3.21/`. Use releases/x86_64
for the minirootfs and main/x86_64 for APKINDEX.tar.gz and packages.
The SHA-256 digests below cover initramfs-virt, the minirootfs and
alpine-keys in that order.

    c412a2a81a042b0ca1f9bda0b4dd8c1c0073a3cab8c57a15c9efa31dc632367d
    d225c786541b5ae5ba006ef541701d9ecc7e732bd16317c08adfb93212345efa
    f68a8cf46058b77d2ebccc33fec2a645d8da9e3791ffc385cf80403ec4810512

    d=/tmp/alpine-probe
    ALPINE_ROOTFS=$d/alpine-minirootfs-3.21.10-x86_64.tar.gz \
    ALPINE_KEYS_APK=$d/alpine-keys-2.5-r0.apk \
        test/alpine/run.sh build/kernel.bin

ALPINE_ROOTFS also accepts gzip newc. Both inputs contained
byte-identical BusyBox, musl and apk. apk --help returned 1 with
usage. Offline `apk --initdb` created lib/apk/db/installed on
tmpfs. Adding busybox without an index returned the expected 1
and "busybox (no such package)". The optional signed package
passed apk verify and installed with --force-non-repository.
apk info -e found it and cmp verified an extracted key. This
package needs no dependencies or scripts. The offline test skips
repository resolution, install scripts, triggers, DNS and TLS.

## Toolchain probes

ALPINE_TOOLCHAIN_TAR adds files under usr/ and lib/ from a trusted
local tar archive. Existing Alpine files win. Use a root-relative
tree with package symlinks intact. Pack Python and GCC separately
so a Python fault cannot hide a compiler result. No program was
rebuilt on the host.

To recreate the overlays, cache these x86_64 .apk files in
/tmp/alpine-probe. Each name below omits the .apk suffix.

    python3-3.12.16-r0 sqlite-libs-3.48.0-r4 libexpat-2.11.0-r0
    libbz2-1.0.8-r6 libffi-3.8.2-r0 gdbm-1.24-r0
    readline-8.2.13-r0 xz-libs-5.8.5-r0

    gcc-14.2.0-r4 musl-dev-1.2.5-r12 binutils-2.43.1-r3
    make-4.4.1-r2 libgcc-14.2.0-r4 libstdc++-14.2.0-r4
    gmp-6.3.0-r2 isl26-0.26-r1 mpc1-1.3.1-r1 mpfr4-4.2.1-r0
    jansson-2.14-r4 zstd-libs-1.6.0-r1

With Bash and GNU tar, in a fresh directory with those packages,
extract their usr trees and select the C compiler, headers, startup
objects and linker. These are probe subsets of the packages.

    (
        set -e
        cd /tmp/alpine-probe
        mkdir -p py cc
        for a in {python3,sqlite-libs,libexpat,libbz2}-*.apk \
                 {libffi,gdbm,readline,xz-libs}-*.apk; do
            tar xf "$a" -C py usr
        done
        tar czf py.tar.gz -C py usr
        for a in {gcc,musl-dev,binutils,make,libgcc}-*.apk \
                 {libstdc++,gmp,isl26,mpc1,mpfr4}-*.apk \
                 {jansson,zstd-libs}-*.apk; do
            tar xf "$a" -C cc usr
        done
        cd cc
        tar --hard-dereference -cf ../cc.tar \
            usr/bin/{make,gcc,as,ld,readelf} usr/include \
            usr/lib/{*.so*,*.o,libssp_nonshared.a} \
            usr/lib/gcc/*/*/{*.o,*.a,include} \
            usr/libexec/gcc/*/*/{cc1,collect2} \
            usr/libexec/gcc/*/*/{liblto_plugin.so,lto-wrapper}
    )

From the repository root, run each command independently.

    ALPINE_TOOLCHAIN_TAR=/tmp/alpine-probe/cc.tar \
        test/alpine/run.sh build/kernel.bin
    ALPINE_TOOLCHAIN_TAR=/tmp/alpine-probe/py.tar.gz \
        test/alpine/run.sh build/kernel.bin

### GCC 14.2 on main

The smoke script now runs `gcc hello.c -o hello` on tmpfs. PEB-1225
raised the exec limits to 512 entries, 4096 bytes a string and
128 KiB in all. This lets collect2 link the program in one step.
On 089b1730 it failed with E2BIG and the test had to invoke ld
directly. Alpine readelf checks the interpreter before the test
runs the program. The program checks fchdir by opening the working
directory, changing to /, returning by file descriptor and finding
hello.c before printing the greeting.

    GNU Make 4.4.1
    gcc (Alpine 14.2.0) 14.2.0
          [Requesting program interpreter: /lib/ld-musl-x86_64.so.1]
    Hello from Alpine

### Python 3.12.16 on 089b1730

`python3 --version` and the following command both succeeded on TCG.
The earlier run on `a049913b` faulted before printing the result.

    python3 -B -c 'import json, sqlite3, math
    db = sqlite3.connect(":memory:")
    row = db.execute("select ?", (math.sqrt(81),)).fetchone()
    print(json.dumps(row))'

The smoke test also checks os.getcwd(), captures a BusyBox child's
output with subprocess.check_output and sends a byte through an
AF_UNIX stream bound to /mnt/sock on tmpfs. Passing this second
script as a single long `-c` argument hit E2BIG (ash status 126).
It now reads from stdin. To isolate the limit, the REPL ran
`subprocess.call(["/bin/busybox", "true", "a"*n])`. At n = 255 it
returned 0. At n = 256 it raised OSError (errno 7).

The Python overlay printed these lines.

    Python 3.12.16
    [9.0]
    AF_UNIX OK

For an interactive probe, start the shell with the same overlay.

    ALPINE_TOOLCHAIN_TAR=/tmp/alpine-probe/py.tar.gz \
        test/alpine/shell.sh build/kernel.bin

At the ash prompt, run

    cd /mnt
    python3 -B -i

The REPL returned `[9.0]` for the query above, `/mnt` for getcwd,
`b'child\n'` for a BusyBox echo subprocess and `b'unix'` for a
four-byte socket transfer. This boot logged no ENOSYS. A separate
probe committed a SQLite row to test.db, closed the database and
read back `(42,)` after reopening it. socketpair() worked too.
Starting and joining a Python thread worked despite ENOSYS 324.

The diskless shell mounts /dev/shm before the prompt. The following
queue test now returns 42. The queue feeder thread still triggers
ENOSYS 324.

    python3 -B -c 'import multiprocessing as mp
    q = mp.Queue()
    q.put(42)
    print(q.get(timeout=2))'

## Remaining ENOSYS calls

Punix logs the first unimplemented call per number below 512 per
boot. The table includes the extra interactive Python probes.

| x86-64 number | Name | Observation |
| --- | --- | --- |
| 38 | setitimer | nc transferred the complete message. |
| 40 | sendfile | cat read self/maps via fallback. |
| 157 | prctl | netd started. On minirootfs scanelf ran first. |
| 272 | unshare | scanelf still reported BusyBox's interpreter. |
| 324 | membarrier | Only in the extra Python threading probes. |
