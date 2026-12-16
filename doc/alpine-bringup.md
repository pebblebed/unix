# Alpine 3.21 on Punix

## Offline smoke test

From the repository root, with Python 3.9+ and qemu-system-x86_64
on PATH, run

    LEAN_NUM_THREADS=2 LEAN_THREADS=2 make -j4 build/kernel.bin
    test/alpine/run.sh build/kernel.bin
    PUNIX_ACCEL=kvm test/alpine/run.sh build/kernel.bin

TCG is the default. KVM requires read/write access to /dev/kvm.
Both use tools/accel.sh, four CPUs, 256 MiB and no NIC. The default
Alpine input is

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
    PUNIX_ACCEL=kvm test/alpine/shell.sh build/kernel.bin

This profile sets PATH and returns to ash. It omits the smoke
script and netd. Type Ctrl-A then x to quit QEMU via its
`-serial mon:stdio` multiplexer, even after PID 1 dies.

On `089b1730` under TCG, login ash reached the prompt with job
control disabled. The stack now grows on demand to 8 MiB. The
fault below the old 64 KiB stack on `a049913b` did not recur.
Try these commands at the prompt.

    echo ok
    busybox ps
    busybox free
    busybox uptime
    (echo pipeline) | busybox tr a-z A-Z
    exit 0

The shell printed ok, showed BusyBox at PIDs 1 and 2, reported
262016 KiB total and 243836 KiB free, showed 0 min up and printed
PIPELINE. Punix reported PID 1 status zero. Ctrl-A x then returned
host status zero.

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
package needs no dependencies or scripts. Repository resolution,
install scripts, triggers, DNS and TLS remain untested.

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

### GCC 14.2 on 089b1730

GNU Make printed its version. GCC compiled a stdio hello-world
on tmpfs inside Punix. A normal `gcc hello.c -o hello` failed at
collect2 with E2BIG ("posix_spawn: Argument list too long"). Punix
then limited argv and envp to 32 entries each and each string to
256 bytes including its terminating NUL.
PR #51 (PEB-1225), merged after this run, raises the limits to
512 entries, 4096 bytes a string and 128 KiB in all. With it
`gcc hello.c -o hello` links in one step and the program runs (the
same smoke script and overlay under TCG, its link step replaced by
that command). On 089b1730, running `gcc -c` and invoking
Alpine ld directly with the musl startup objects worked. An earlier
`ld-musl-x86_64.so.1 --list ./hello` check rejected the executable
as "Not a valid dynamic program". Alpine readelf confirmed the
interpreter and the kernel ran the program successfully.
The final TCG run also checked fchdir in the compiled program.
It opened the working directory, changed to /, returned by file
descriptor and found hello.c before printing the greeting.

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

    busybox mount -t tmpfs tmpfs /mnt
    cd /mnt
    python3 -B -i

The REPL returned `[9.0]` for the query above, `/mnt` for getcwd,
`b'child\n'` for a BusyBox echo subprocess and `b'unix'` for a
four-byte socket transfer. This boot logged no ENOSYS. A separate
probe committed a SQLite row to test.db, closed the database and
read back `(42,)` after reopening it. socketpair() worked too.
Starting and joining a Python thread worked despite ENOSYS 324.

The next failure was `multiprocessing.Queue()`. Creating its
SemLock raised `FileNotFoundError: [Errno 2] No such file or directory`.
The packed image lacks /dev/shm and its root is read-only. In a
scratch image with dev/shm added to the directory list in pack.py,
mounting tmpfs there before starting Python let the queue return
42. The queue feeder thread also triggered ENOSYS 324.

    busybox mount -t tmpfs tmpfs /dev/shm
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
