# Debian Bookworm on persistent ext4

PEB-1258, 2026-12-18. The amd64 Debian 12.15 slim userland runs on
Punix with glibc 2.36-9+deb12u14. PID 1 is Alpine ash. Debian bash
and its children run with the ext4 disk as their root.

## Running it

Use an x86-64 Linux host with the Punix build tools, QEMU, Python 3,
GNU tar and coreutils, curl, xz, dpkg-deb, flock and e2fsprogs
(mke2fs, debugfs and e2fsck in /usr/sbin). Building fuse2fs also
needs clang, lld, Linux UAPI headers in Debian's multiarch layout,
pkg-config, Meson, Ninja and make. No host mount or root privileges
are needed. Use the Alpine 3.21 initramfs from test/alpine. Set
ALPINE_ROOTFS if it is somewhere else.

    images=/home/kma/src/linux-images
    export ALPINE_ROOTFS=$images/alpine-3.21/initramfs-virt
    LEAN_NUM_THREADS=2 LEAN_THREADS=2 make -j4 NOCHECK=1
    test/debian/run.sh build/kernel.bin
    test/debian/shell.sh build/kernel.bin

Smoke always starts with a fresh 256 MiB raw disk. The shell uses
a throwaway disk by default. To keep changes, give it a filename.
An existing image is opened read-write. Use only one VM at a time
on that file. Type `exit` for clean shutdown. Ctrl-A x kills QEMU
without flushing the guest.

    export DEBIAN_DISK=$PWD/build/debian/bookworm.img
    test/debian/shell.sh build/kernel.bin
    test/debian/run.sh build/kernel.bin --shell --net

The optional network uses QEMU user networking and netd. Supply
ALPINE_NETD or pre-cache the Go modules for user/go/netd/build.sh.
The launcher builds with GOPROXY=off. Check /old/tmp/netd.log for
DHCP. This mode writes 127.0.0.1 to the disk's /etc/resolv.conf.

DEBIAN_MEM defaults to 1G. tools/accel.sh defaults to TCG and also
accepts PUNIX_ACCEL=kvm. Only TCG was exercised here. Each run
prints its directory under build/debian. Serial and e2fsck logs
stay there. Failed runs also keep the initramfs and scratch disk.

## Inputs and mount lifetime

DEBIAN_CACHE defaults to build/debian/cache. prepare.sh pins and
checks the four downloads by SHA-256 and caches both the static
daemon and the unpacked tree. Warm runs need no network. Override
FUSE2FS_BIN with a static binary or DEBIAN_ROOTFS with a prepared
tree containing the tools and local source below. A custom tree
keeps the ownership mke2fs copies from the host.

The daemon uses libfuse 3.16.2 and e2fsprogs 1.47.3 with the musl
prefix from tools/musl-build.sh. See fuse2fs-debian-survey.md for
the two stdout/stderr substitutions in the build copy. The pinned
docker-debian-artifacts layer is the survey's Bookworm slim image.
We unpack xz-utils alongside it without registering that extra deb
in dpkg. The source in /etc/apt/sources.list is

    deb [trusted=yes] file:/repo ./

After `mke2fs -F -t ext4 -d`, owners.py generates debugfs commands
to restore the layer's numeric owners lost in rootless extraction.
The bootstrap uses Alpine's BusyBox and loader. Login ash runs
/init, which starts a foreground, single-thread daemon in the
background and waits for /mnt/etc/debian_version.

    /fuse2fs -f -s -o rw /dev/vda /mnt &
    busybox pivot_root /mnt /mnt/old

The pivot changes all processes' roots. Device links lead back to
/old/dev. PID 1 mounts proc and waits for Debian bash. It invokes
BusyBox through /old/lib/ld-musl-x86_64.so.1 to unmount proc and
pivot back with `pivot_root /old /old/mnt`. It then unmounts /mnt
and waits for fuse2fs. Only then can the guest print DEBIAN OK.
The host waits for PID 1 status zero and stops QEMU before checking
the disk. A debug run showed FUSE DESTROY before the daemon exited.
Fuse2fs warns that it bypasses the journal. These tests establish
persistence across orderly shutdown. Power loss remains untested.

## Results on e34d1c41

QEMU TCG, CPU max, two vCPUs, 1 GiB RAM and virtio-blk-pci with
legacy mode disabled. Times below include the host checks in the
total. Boot times measure QEMU startup through the PID 1 exit line.

| Inputs | Boot 1 | Boot 2 | Total |
| --- | ---: | ---: | ---: |
| Cold | 21.07 s | 5.26 s | 73.873 s |
| Cached | 22.16 s | 2.72 s | 25.830 s |
| Cached, curl disabled | 23.81 s | 4.86 s | 29.596 s |

Boot 1 checked the loader, sorted pipeline output, pipefail status
17, a GNU tar round trip, gzip and xz. Debian dpkg-deb built both
xz and uncompressed archives with root ownership. We read the
uncompressed package name and installed the xz archive with dpkg -i.
The probe has one payload, no scripts and no dependencies.

The guest generated a Packages index with size and SHA-256 for the
actual archive and compressed the index with xz. Offline apt-get
update ignored missing InRelease and Release on the trusted file
source. apt-cache policy reported priority 500 for file:/repo.
Source parts were disabled and APT::Sandbox::User was root. This
leaves sandboxed downloads and repository authentication untested.

Both boots checked dpkg -s for installed status, the payload and
the first marker. Boot 2 wrote a second marker. Both host e2fsck
-fn runs completed all five passes with status zero. After boot 2,
debugfs and cmp verified /boot-one, /boot-two and the installed
/usr/share/punix-probe byte for byte, including final newlines.

An interactive run printed uname -a and the first five lines of
dpkg -l. A second shell with --net received 10.0.2.15/24 via DHCP
and read the first session's marker. Both modes passed e2fsck.

## Gaps and workarounds

* On this kernel, from /etc, a glibc probe using syscall 257 gave
  EBADF for `openat(0xffffff9cL, "passwd", 0)`. With -100L it
  returned fd 3. Plain glibc open("passwd", 0) gave EBADF too.
  sys_openat forwards the full dirfd through vn_resolve to
  start_dir, which compares it with 64-bit AT_FDCWD. The low
  32 bits agree. The upper bits differ. Absolute paths avoid that
  lookup. This affects bash redirects, tee, mkdir -p and tar.
* Smoke uses absolute paths and passes tar an explicit directory
  with -C. During dpkg commands a PATH wrapper runs Debian's
  `/bin/tar -C "$(pwd -P)" "$@"` so relative members use a real
  directory fd. Without it the control tar failed opening . and
  ./control with EBADF and returned 2. Both package builds and
  extraction run in the guest. Interactive bash has no wrapper.
* In two diagnostic boots that continued after the failed xz
  build, starting the uncompressed build coincided with a fault
  in fuse2fs at RIP 0x2a43eb (musl get_meta, address 0x7f2bb710).
  Bash then reported a bus error and the mount returned ENOTCONN.
  The allocator fault's cause is unresolved. The harness stops on
  command failure and treats unexpected user faults as failures.
* The console reported ENOSYS for gettimeofday (96), prctl (157),
  time (201), fadvise64 (221), sync_file_range (277),
  copy_file_range (326), statx (332), rseq (334) and clone3 (435).
  The tested commands continued. /dev/urandom was absent. Bash
  reported ENOTTY when setting its terminal process group and ran
  without job control.
* Waiting for netd after SIGTERM stalled a trial shutdown. As in
  the Alpine harness, netd now lives until VM termination. Its
  working directory and log stay on the bootstrap filesystem.
