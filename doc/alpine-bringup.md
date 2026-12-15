# Alpine 3.21 on Punix

## Reproduce the runs

From the repository root, with Python 3.9+ and qemu-system-x86_64
on PATH, run

    make -j8 build/kernel.bin
    test/alpine/run.sh build/kernel.bin
    PUNIX_ACCEL=kvm test/alpine/run.sh build/kernel.bin

The default is TCG. The KVM run needs read/write access to /dev/kvm.
Both use tools/accel.sh, four CPUs, 128 MiB and no NIC. Neither
downloads anything. The default input is

    /home/kma/src/linux-images/alpine-3.21/initramfs-virt

Set ALPINE_ROOTFS to another gzip newc image or a local x86_64
Alpine 3.21 minirootfs tarball. For example, after caching the
tarball in build/alpine, repeat both commands with

    tarball=alpine-minirootfs-3.21.10-x86_64.tar.gz
    export ALPINE_ROOTFS=build/alpine/$tarball

The tarball came from the Alpine mirror under
`https://dl-cdn.alpinelinux.org/alpine/v3.21/releases/x86_64/`.
Its SHA-256 matched the adjacent .sha256 file. The two inputs had
these SHA-256 digests, initramfs first.

    c412a2a81a042b0ca1f9bda0b4dd8c1c0073a3cab8c57a15c9efa31dc632367d
    d225c786541b5ae5ba006ef541701d9ecc7e732bd16317c08adfb93212345efa

To exercise a real signed package, optionally cache
`alpine-keys-2.5-r0.apk` from
`https://dl-cdn.alpinelinux.org/alpine/v3.21/main/x86_64/`.
The tested SHA-256 was

    f68a8cf46058b77d2ebccc33fec2a645d8da9e3791ffc385cf80403ec4810512

Run with either root and either accelerator, for example

    export ALPINE_KEYS_APK=build/alpine/alpine-keys-2.5-r0.apk
    test/alpine/run.sh build/kernel.bin

Each run prints input and executable digests and leaves root.cpio
and serial.log under a unique directory in build/alpine. The packer
copies programs, the loader, shared libraries, library links and
signing keys directly from the archive. It checks each x86-64 ELF
program's PT_INTERP for /lib/ld-musl-x86_64.so.1. It uses
tools/mkinitrd.py to write deterministic newc entries.
BusyBox, musl and apk were byte-identical across the two sources.
No host or Punix programs are installed.
This is a small test root with console devices and
a script, without Alpine's package state, repositories or services.

Punix passes init= as argv[0] with no script argument. The relative
name `-ash` links to BusyBox at the root. Its leading dash selects
a login shell, so /etc/profile can exec /bin/ash /smoke.sh before
the first interactive read. Ash runs as PID 1. The host requires
both ALPINE OK and Punix's status-zero exit record before stopping
QEMU. A timeout (120 seconds), early EOF, panic, halt, unhandled
exception or user fault after the ring 3 selftest fails the run.
The kernel deliberately kills one thread at 0x10000000 during that
selftest, before starting Alpine.

## Results on 520906a4

| Input | TCG | KVM | ENOSYS numbers |
| --- | --- | --- | --- |
| initramfs-virt | PASS | PASS | 40, 99, 259 |
| minirootfs 3.21.10 | PASS | PASS | 40, 99, 157, 259, 272 |

Each cell passed with and without ALPINE_KEYS_APK (eight boots).
All eight had PID 1 status zero, no panic, halt or unhandled exception
and no Alpine user fault. The host sends QEMU SIGTERM after the guest
exit record. The SHA-256 of build/kernel.bin was

    dfbb9e750d13a7a27f02c8d670cfefd96a464ed8321b45bc5725c3e69eeefac8

Both sources ran dynamic BusyBox ash, apk and ssl_client. The
initramfs also ran kmod and nlplug-findfs. The minirootfs added
getconf (4096-byte pages), getent (numeric loopback), iconv (UTF-8
round trip) and scanelf (BusyBox interpreter). For ssl_client and
nlplug-findfs the checks cover usage output only.

BusyBox ran uname -a and env, listed /proc with ls, read self/maps
and self/status with cat, and resolved self/exe with readlink.
A subshell sorted three lines through head and tail. A second
pipeline used grep, sed and awk. wc counted three lines. On a
fresh tmpfs mounted at /mnt, dd copied 17 bytes. After ln, ln -s,
mv and truncate, stat reported four bytes and two hard links.
Reading the symlink returned beta. flock ran an ash command under
a lock. tar created and extracted an archive and cmp checked the
restored contents. Lock contention was outside this test.

Selected serial lines across runs, including the optional install

    BusyBox v1.37.0 (2025-11-23 13:10:04 UTC) multi-call binary.
    Punix punix 6.12.0-punix #1 SMP Punix x86_64 Linux
    /bin/busybox
    apk-tools 2.14.13, compiled for x86_64.
    OK: 0 MiB in 0 packages
    /alpine-keys.apk: 0 - OK
    (1/1) Installing alpine-keys (2.5-r0)
    OK: 0 MiB in 1 packages
    kmod version 33
    ET_DYN /lib/ld-musl-x86_64.so.1 /bin/busybox
    ALPINE OK
    proc: pid 1 exited with status 0 and no parent

## Gaps by impact

Punix logs the first unimplemented call per number below 512 per
boot (proc/sys.c). For example, the default run printed

    syscall: 259 is not implemented (ENOSYS), from pid 53

These are all observed numbers, ranked by likely impact on further
bring-up. A first caller does not establish a total call count.

| Risk | x86-64 syscall | First observed effect |
| --- | --- | --- |
| High | 259 mknodat | apk --initdb continued without it. |
| Medium | 99 sysinfo | ps exited zero with only a header. |
| Medium | 157 prctl | scanelf printed the interpreter anyway. |
| Medium | 272 unshare | Same scanelf run, no namespace support. |
| Low | 40 sendfile | cat still returned the maps via fallback. |

1. **Repository installs remain untested.** apk --version worked.
   apk --help printed usage and returned 1, also observed with
   Alpine musl on the host. An offline empty add with --initdb
   created lib/apk/db/installed on tmpfs and returned zero despite
   mknodat. A subsequent offline add busybox returned 1 with
   `busybox (no such package)`, expected with no index or package.
   With the optional package, apk verify passed using the root
   image's keys. A plain local add returned 99 because tmpfs would
   lose the package on reboot. With --force-non-repository, apk
   installed the signed package. apk info -e found it and cmp
   verified an extracted key. No extra ENOSYS appeared. This case
   needs no dependencies or install scripts. Next test DNS, TLS,
   index downloads, dependency resolution, scripts and triggers.
   Neither gcc nor python3 was in either input.
   Compilation, imports and extension loading remain untested.
2. **Interactive ash failed.** With init=/bin/ash, PID 1 reported
   no controlling tty and died with status b at 0x7ffffffee800
   (RIP 0x5555555e968d), just below the 64 KiB stack starting at
   0x7ffffffef000. This suggests stack exhaustion. The absolute
   spelling init=/bin/-ash gave `-ash: applet not found` (127).
   The login shell still warns that job control is off. Scripted
   execution succeeds.
3. **Process visibility is partial.** ps printed only
   `PID   USER     TIME  COMMAND`. Punix lacks /proc/PID/stat.
   The log alone cannot attribute the missing rows to sysinfo.
   Both executable ranges in self/maps carry the BusyBox path,
   including the high mapping where the interpreter is expected.
   Use PT_INTERP and scanelf to identify the loader.
4. **Mount and timing details.** Mounting tmpfs over /tmp returned
   Resource busy because Punix mounts it at boot. /proc is also
   already mounted. The short dd sometimes reported zero elapsed
   seconds and 0B/s even though cmp verified all 17 bytes.
