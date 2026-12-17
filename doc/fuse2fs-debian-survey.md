# ext4 through fuse2fs and Debian Bookworm on Punix

Item 20, E1 (PEB-1253), measured 2026-12-17. A real fuse2fs mounted
a writable ext4 image on Punix, ran a binary from it and left a clean
filesystem. Debian's loader, bash and package queries ran on tmpfs.
Installing a package failed even with compression removed. APT
updated an offline index only with its sandbox user set to root.

## The two kernels

The same newc archive per comparison, QEMU 10.2.1 on x86-64 with
`-accel tcg -cpu max -smp 2 -m 1G -nic none`, serial console.
Linux was Alpine 3.21's 6.12.115-0-virt with `rdinit=/init`.
Punix was `make -j4 NOCHECK=1`, build/kernel.bin with `init=/init`,
at d64c368a (only plan and board changes since 2cb1591d). No kernel
instrumentation. The two workloads ran in separate boots.

A scratch QEMU plugin recorded x86 syscall arguments on SYSCALL
and results on SYSRETQ or return to user by IRETQ, paired by CR3
and user stack pointer. Counts below describe these runs, including
debug output. They vary with scheduling. Exec replaces the address
space, exit has no return and signals can interrupt pairing. The
client printed its own results. Libfuse debug lines give the request
counts. Sampling the daemon's read and writev buffers also gives
both words of INIT flags.

## Building the daemon

The host had mke2fs, debugfs and e2fsck 1.47.2 in /usr/sbin and
Meson and Ninja under ~/prefix/usr/bin. Inputs under ignored build/
were libfuse's GitHub tag fuse-3.16.2 and kernel.org's e2fsprogs
1.47.3 release tar.xz. Use tools/musl-build.sh's musl 1.2.5 prefix
as the sysroot. CC was a wrapper around the following, with B the
absolute build directory, M the prefix and kh holding symlinks to
the host linux, asm-generic and x86_64-linux-gnu/asm headers.

    clang --target=x86_64-linux-musl --sysroot="$M" -isystem "$B/kh" \
        -static -fuse-ld=lld -Wno-unused-command-line-argument \
        -L"$B/local/lib" -L"$M/lib" "$@"

Musl declares stdout and stderr as constant pointers. In the scratch
misc/fuse2fs.c only, replace the two pairs of assignments to them
in the logfile and ttyprintk paths with `dup2(fileno(fp), 1)` and
`dup2(fileno(fp), 2)` respectively. Neither path ran. With CC
exported, from build/ (file confirmed a static executable) run

    export PKG_CONFIG_LIBDIR=$PWD/local/lib/pkgconfig
    meson setup f libfuse-fuse-3.16.2 --prefix="$PWD/local" \
        --libdir=lib -Ddefault_library=static -Dutils=false \
        -Dexamples=false -Dtests=false -Duseroot=false \
        -Ddisable-libc-symbol-version=true -Dinitscriptdir= \
        -Dudevrulesdir="$PWD/local/rules"
    ninja -C f install
    cd e2fsprogs-1.47.3
    ./configure --disable-nls --disable-elf-shlibs --disable-uuidd \
        --enable-fuse2fs --disable-fsck --disable-e2initrd-helper
    make -j4 libs
    make -C misc fuse2fs

## The mount

Put `test\n` in seed/seed and a static musl program returning 17 in
seed/run. Run `mke2fs -F -t ext4 -d seed img 16M`. Pack img, the
daemon as /srv, /dev/fuse (10,229), console, null and fuse.ko from
user/fuse/refmod.py with tools/mkinitrd.py. PID 1 copied img into
/tmp on tmpfs (already mounted on Punix, second mount EBUSY).
Linux loaded fuse.ko with finit_module. Punix has FUSE built in.

    /srv -d -s -o rw /tmp/img /mnt

As root the daemon opened /dev/fuse O_RDWR|O_CLOEXEC and called
mount directly. No fusermount3, fork or exec. Both traces gave

    mount("/tmp/img", "/mnt", "fuse.ext4", MS_NOSUID|MS_NODEV,
          "fd=4,rootmode=40000,user_id=0,group_id=0") = 0

| INIT field (bytes)             | Linux          | Punix      |
|--------------------------------|----------------|------------|
| offered version, request size  | 7.41, 104      | 7.31, 56   |
| flags, flags2 (hex)            | 73fffffb, 1fd  | 0, absent  |
| reply version, size            | 7.38, 80       | 7.38, 80   |
| reply flags, flags2 (hex)      | 4040f039, 0    | 20, 0      |
| max_readahead, both directions | 131072         | 4096       |
| max_write in reply             | 1048576        | 131072     |

Both replies had time_gran 1, max_background and congestion_threshold
zero. The 0x20 is BIG_WRITES. The reply alone predicts neither the
size of a Punix WRITE nor the use of CREATE.

### Every request, from INIT to daemon exit

| opcode       | Linux | Punix | opcode       | Linux | Punix |
|--------------|------:|------:|--------------|------:|------:|
| INIT         | 1 | 1 | LOOKUP       | 11 | 23 |
| ACCESS       | 2 | 0 | GETATTR      | 5 | 3 |
| OPEN         | 5 | 7 | READ         | 3 | 8 |
| CREATE       | 2 | 0 | MKNOD        | 3 | 2 |
| WRITE        | 4 | 258 | FSYNC      | 4 | 3 |
| FLUSH        | 1 | 1 | RELEASE      | 7 | 7 |
| RENAME       | 1 | 1 | SYMLINK      | 1 | 1 |
| READLINK     | 1 | 2 | LINK         | 1 | 1 |
| UNLINK       | 1 | 1 | MKDIR        | 1 | 1 |
| RMDIR        | 1 | 1 | SETATTR      | 3 | 3 |
| STATFS       | 1 | 1 | GETXATTR     | 4 | 0 |
| FORGET       | 2 | 0 | DESTROY      | 0 | 1 |

Wait for access(seed, F_OK), then check R_OK and read four bytes.
Both passed. On both, the first FLUSH got ENOSYS and none followed.
Negative LOOKUPs returned ENOENT (9 Linux, 8 Punix). Linux also got
four ENODATA replies for security.capability. No other error replies.

In order, both kernels passed these client calls under /mnt.

* Open new with O_CREAT|O_EXCL|O_RDWR, write abcd, fsync, close,
  reopen O_WRONLY|O_APPEND, write ef, close. Rename to saved.
* Symlink sym to saved, readlink (5 bytes), link saved to hard,
  unlink hard, mkdir and rmdir dir.
* chmod saved to 0600, chown to 42:43, utimensat with both times
  1234567890 seconds, statfs on the mount.
* Create big and issue one 65536-byte write, fsync and close.
  Linux sent one WRITE for big. Punix sent 256 of 256 bytes each
  (336 bytes including headers). Both Punix creates used MKNOD
  then OPEN. Linux used CREATE.
* Map run privately with PROT_READ|PROT_EXEC, touch byte 0 (0x7f),
  unmap. After the shared mapping test, execve run in a child.
  Both children exited 17.

| additional client call                      | Linux | Punix  |
|---------------------------------------------|-------|--------|
| mknod reg S_IFREG and sock S_IFSOCK         | 0, 0  | EINVAL both |
| mkfifo fifo                                 | 0     | EROFS  |
| AF_UNIX stream bind /mnt/listen (extra run) | 0     | EROFS  |
| mmap saved O_RDWR, shared, read/write, 4096 | OK    | ENODEV |
| fsync saved, close, umount2("/mnt", 0)      | OK    | OK     |

Only Linux sent MKNOD for the three explicit nodes and for bind.
On Linux the client changed byte zero to Z via the mapping.
msync(MS_SYNC) succeeded and a six-byte writepage appeared. Both
daemons exited 0.

### All daemon syscalls and ioctls

Counts for the single-thread run, starting after exec. Grouped names
each have the stated count.

| syscall                                   | Linux | Punix |
|-------------------------------------------|------:|------:|
| arch_prctl chdir exit_group fcntl fstat   | 1 | 1 |
| lstat mount poll readlink set_tid_address | 1 | 1 |
| stat sysinfo uname                        | 1 | 1 |
| ioctl sched_getaffinity                   | 2 | 2 |
| open                                      | 4 | 4 |
| close                                     | 4 | 3 |
| brk rt_sigprocmask                        | 5 | 5 |
| getegid prctl                             | 6 | 6 |
| geteuid getgid                            | 7 | 7 |
| getuid                                    | 8 | 8 |
| lseek rt_sigaction write                  | 16 | 16 |
| fsync                                     | 17 | 15 |
| pread64                                   | 18 | 15 |
| pwrite64                                  | 45 | 42 |
| read                                      | 67 | 327 |
| writev                                    | 317 | 1647 |
| clock_gettime                             | 0 | 311 |
| mmap                                      | 399 | 532 |
| munmap                                    | 397 | 528 |

On both, ioctl(3, BLKROGET 0x125e) on the image gave ENOTTY,
ioctl(1, TIOCGWINSZ 0x5413) succeeded, readlink /mnt gave EINVAL,
lstat /etc/mtab ENOENT and the final device read ENODEV. Punix
also returned ENOSYS on six prctl(PR_GET_DUMPABLE) calls, ENOENT
opening /dev/urandom (absent from this archive), and EINVAL once
on a 4096-byte PROT_NONE fixed private anonymous mmap. All were
tolerated. No other negative syscall results in the daemon.

Dropping -s also passed. Both added clone, exit, futex, mprotect,
rt_sigreturn and tkill. Neither issued a clone ioctl by default.
With `-d -o rw,clone_fd`, Linux accepted FUSE_DEV_IOC_CLONE
(0x8004e500) four times. Punix gave ENOTTY once on fd 5. Libfuse
logged its fallback, shared the original fd and finished the test.

### What reached disk

After unmount and waitpid, PID 1 read /tmp/img sequentially and
issued write(999, buf, 4096) per page. The plugin copied the user
buffers to a host file at syscall entry (the fd was unused). Each
copy was 16777216 bytes. Host `e2fsck -fn` completed all five
passes and returned 0 on both, also in the two threaded variants.

| host check, single thread          | Linux     | Punix     |
|------------------------------------|-----------|-----------|
| allocated inodes of 4096           | 20        | 17        |
| allocated blocks of 4096           | 1343      | 1343      |
| debugfs cat saved                  | Zbcdef    | abcdef    |
| stat saved (mode, owner, links)    | 0600 42:43 1 | 0600 42:43 1 |
| stat big (bytes)                   | 65536     | 65536     |

The three extra inodes match the explicit node tests. This measures
a graceful shutdown on a RAM copy. Fuse2fs warned that it does not
use the journal. Crash recovery and durability across power loss
remain open.

## Bookworm on tmpfs

Debian 12.15 slim amd64, glibc 2.36-9+deb12u14. The input was
the dist-amd64 branch of debuerreotype/docker-debian-artifacts,
`bookworm/slim/oci/blobs/rootfs.tar.gz`. The layer matched the
digest in the OCI index's embedded manifest (SHA-256).

    b1dd3d113aab1041fd80cc61d9db7ffbc058f756bf46fc149a0d9aa8b85935f4

Unpack on the host. Walk parents first and pack each path, mode
and contents (target bytes for a symlink) in a flat file in newc.
A static musl PID 1 recreated 4225 entries on a new tmpfs at /mnt
as root with umask zero. This preserves modes and symlinks, loses
original ownership and expands hard links. An earlier attempt with
host BusyBox tar in the guest stopped creating etc on Punix.

Punix used pivot_root("/mnt", "/mnt/old"), chdir("/") and links
for /dev/null and /dev/console into /old/dev. Linux bind-mounted
/dev and used chroot("/mnt") and chdir("/"). Both mounted proc,
set /tmp to 01777, LC_ALL=C and HOME=/root. PID 1 ran each command
with execvp and waited for that PID. This matters for dash below.
No systemd, network, package mirrors or ext4 in this part.

### Commands and exit status

| command or check                              | Linux | Punix |
|-----------------------------------------------|-------|-------|
| /lib64/ld-linux-x86-64.so.2 --list /bin/echo | 0 | 0 |
| /bin/echo hello, ls /bin/bash                 | 0 | 0 |
| ls -l /bin/bash                               | 0 | 0, diagnostic |
| cat /etc/debian_version, uname -a             | 0 | 0 |
| bash -c 'echo bash-$BASH_VERSION'             | 0 | 0 |
| cp /etc/passwd /tmp/p, wc -l /tmp/p      | 0, 18 lines | 0, 18 lines |
| grep _apt, sed -n 1p, awk -F: on passwd      | 0 | 0 |
| gzip /tmp/p, gzip -t /tmp/p.gz               | 0 | 0 |
| tar cf /tmp/t /etc/passwd                    | 0 | 2 |
| dpkg --version, dpkg -l >/tmp/list       | 0, 93 lines | 0, 93 lines |
| dpkg -i /probe.deb (xz or uncompressed)      | 0 | 1 |
| cat /usr/share/e1                        | 0, payload | 1, ENOENT |
| apt --version, apt-get --version             | 0 | 0 |
| apt list bash, apt-get -s install bash       | 0 | 0 |
| apt-get update, default sandbox              | 0 | 100 |
| same with -o APT::Sandbox::User=root         | 0 | 0 |

The loader found libc.so.6 under /lib/x86_64-linux-gnu. Punix
reported 6.12.0-punix, bash 5.2.15(1)-release, dpkg 1.21.23 and
APT 2.6.2. Long ls printed the mode and size despite an lgetxattr
diagnostic. Awk printed root for `NR==1{print $1}`. Redirecting
dpkg -l avoids the interactive pager on both consoles.

### Four small reproducers

1. `dash -c '/bin/echo child; echo status=$?'` printed status=0 on
   Linux and 255 on Punix. In a fresh process fork one child, then
   call syscall(SYS_wait4, 0xffffffffL, &status, 0, 0) followed by
   the same call with -1L. Linux returned the child then ECHILD.
   Punix returned ECHILD then the child. Interpret pid as a signed
   32-bit value. Shell-driven tests can otherwise overlap and even
   race for the APT lock.

2. `bash -c 'echo beep | cat; echo status=$?'` printed beep only on
   Linux. Punix cat said "Not a directory" but bash printed status=0.
   On a fresh pipe, fstat(read_end) passed on both. The raw call
   `newfstatat(read_end, "", &st, AT_EMPTY_PATH)` returned 0 on
   Linux and ENOTDIR on Punix. This also explains the tar complaint
   about stdin during dpkg-deb --control. Creating a tar file hits
   another gap immediately, creat returning ENOSYS.

3. Build e1-probe version 1, Architecture all, no scripts or
   dependencies, just usr/share/e1 containing `payload\n`. Include
   Maintainer and Description in DEBIAN/control. Run
   `dpkg-deb --root-owner-group -Zxz -b pkg probe.deb` and repeat
   with -Znone on a fresh boot. For xz, two waits in one address
   space returned ENOSYS and glibc reported an unexpected futex
   error twice. With a word equal to 1, the raw call
   `futex(&word, 0x189, 0, NULL, NULL, ~0U)` gave EAGAIN on Linux
   and ENOSYS on Punix (WAIT_BITSET, PRIVATE, CLOCK_REALTIME).
   Removing compression removed those errors. Tar still got ENOTDIR
   checking fd 0 with newfstatat. Both runs lost the control
   subprocess with status 2 before installing the payload.

4. Create a readable empty /repo/Packages and put
   `deb [trusted=yes] file:/repo ./` in /etc/apt/sources.list.
   Run `apt-get -qq -o Dir::Etc::sourceparts=- update` twice,
   adding `-o APT::Sandbox::User=root` the second time. On Punix
   the first run failed to get and set groups and switch to uid 42,
   gid 65534. The file method exited 112. The override bypasses
   isolation. Success here covers only this local empty index.

### Errno ledger

Punix console ENOSYS numbers, with result counts from the trace
of the main Debian run (xz, from first exec through shutdown).
The console prints each missing number once. Linux returned no
ENOSYS in this run.

| nr  | syscall         | count | first visible use or effect |
|-----|-----------------|------:|-----------------------------|
| 334 | rseq            | 54 | glibc startup continued |
| 332 | statx           | 3 | ls still listed the file |
| 192 | lgetxattr       | 1 | ls -l diagnostic |
| 221 | fadvise64       | 4 | cat still read the file |
| 96  | gettimeofday    | 3 | bash started |
| 326 | copy_file_range | 1 | cp fell back |
| 201 | time            | 3 | awk still printed root |
| 85  | creat           | 1 | tar stopped |
| 435 | clone3          | 3 | dpkg extraction, clone followed |
| 157 | prctl           | 75 | APT probes |
| 115 | getgroups       | 1 | APT sandbox |
| 116 | setgroups       | 3 | APT sandbox |
| 119 | setresgid       | 2 | APT sandbox |
| 117 | setresuid       | 2 | APT sandbox |
| 169 | reboot          | 1 | PID 1 after DONE |

Also logged across the boots were 40 sendfile (BusyBox extraction),
289 signalfd4 (interactive pager) and 313 finit_module (Linux FUSE
setup). The two futex 202 failures above were visible in the trace
only. Punix PID 1 returned zero after the poweroff request failed.

All EPERM, EINVAL and ENOTSUP results observed in the main Debian
comparison follow. The FUSE cases are above. Counts are by return
value, so a different path can also remove a probe altogether.

| call and errno                          | Linux | Punix |
|-----------------------------------------|------:|------:|
| any EPERM                               | 0 | 0 |
| readlink EINVAL                         | 16 | 16 |
| prctl(PR_CAPBSET_READ) EINVAL           | 56 | 0 |
| ioctl FICLONE (0x40049409) ENOTSUP      | 1 | 0 |
| ioctl FS_IOC_FIEMAP (0xc020660b) ENOTSUP | 88 | 0 |

Linux rejected capability numbers 41, 42, 44 and 48 fourteen times
each. Punix returned ENOSYS for prctl (72 capability queries and
three PR_SET_NO_NEW_PRIVS), ENOTTY for FICLONE and made no FIEMAP
calls. ENOTSUP and EOPNOTSUPP are both 95 here.

## Wave 10, in order of impact

1. E2 (PEB-1254) can start now. Put the same image on virtio-blk,
   check block size, capacity, BLKROGET and flush, then unmount,
   reboot, reread saved and run host e2fsck. The tmpfs run leaves
   this entire persistence boundary untested.
2. In parallel, add differential tests for signed wait4 pid,
   AT_EMPTY_PATH on pipes, creat and futex WAIT_BITSET with the
   realtime flag. These directly affect shell, tar and dpkg tests.
   Give APT real group and uid/gid transitions before depending on
   its sandbox. Retest package installation after each fix.
3. E4 (PEB-1256) should measure requests per 64 KiB write. The
   starting point is 256 even with BIG_WRITES. E3 (PEB-1255)
   needs socket and FIFO creation first. Test bind separately from
   mknod. CLONE can follow since libfuse recovered without it.
4. E5 (PEB-1257) needs the shared Z store, msync, unmap, reopen
   and post-unmount byte check. Private executable maps and exec
   already work for this static binary.
5. E6 (PEB-1258) can stage the Bookworm checks on tmpfs today.
   Repeat on persistent ext4 with preserved ownership, device nodes,
   a populated local index and a second boot. Check output as well
   as status. A zero shell status missed a failed pipeline here.
   Track the remaining startup and metadata calls separately,
   especially time, gettimeofday and xattrs.
