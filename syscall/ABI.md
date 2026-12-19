The ABI target.

This file names the Linux the kernel is compatible with and records
what of its system-call interface is implemented, call by call, as
syscall/INVARIANTS.md's "ABI target" definition requires. Behaviour a
conforming static binary cannot observe is unconstrained.

Target (PLAN.md, decision 11, 2026-11-06): the Linux x86_64 system
call interface as of Linux 6.12, with the numbers of
arch/x86/entry/syscalls/syscall_64.tbl, the register convention
(rax, rdi, rsi, rdx, r10, r8, r9; the result in rax; rcx and r11
clobbered), the errno values and the structure layouts of the
x86_64 user ABI. The reference kernel the differential harness runs
is Alpine Linux 3.21's linux-virt, 6.12.115, under QEMU
(tools/fetch-linux.sh; test/diff). The first libc is musl 1.2.5,
linked statically (tools/musl-build.sh); a static musl binary that
runs on the reference kernel is the working definition of a
conforming binary.

Integer IDs on x86_64 (PEB-1260)
---------------------------------

Only bits 0 through 31 of a pid_t argument count. wait4 and kill
interpret 0xffffffff as -1 even when the register's upper half is
zero. Both return ESRCH for INT32_MIN. Invalid wait options take
precedence (EINVAL). The options themselves are 32 bits.

The same width applies to setpgid, getpgid, getsid, tkill, tgkill,
prlimit64 and sched_getaffinity. A negative prlimit64 pid gives
ESRCH. Signal numbers, the rt_sigprocmask operation, resource
numbers and clock IDs also use the low word. getrusage and the
interval timers already narrow their selectors. TIOCSPGRP reads
a signed four-byte group ID through a pointer.

Ordinary descriptors use the low 32 bits, including both ends of
dup2 and dup3, record locks, fchdir, file-backed mmap, socket calls
(including both connect paths), epoll_ctl, epoll_wait and epoll_pwait.
A negative descriptor is outside the table.

For every *at call the dispatcher sign-extends the low 32 bits of
each directory descriptor before lookup. This includes both paths of
linkat, renameat and renameat2, and the second argument of symlinkat.
Thus 0xffffff9c, -100 and any register with the same low word name
AT_FDCWD. A relative path uses the working directory in that case.
An absolute path ignores its directory descriptor.

There is no F_SETOWN, waitid, sched_setaffinity, queued signal
syscall, pidfd, ioprio or getpriority/setpriority implementation.
The raw register tests are in user/t_wait.c, t_job.c, t_file.c,
t_statx.c, t_tmpfs.c, t_udp.c, t_unixname.c and t_epoll.c.

/proc
-----

Boot mounts type "proc" on /proc after /tmp. mount(2) accepts it
on a directory and ignores source and data. Mounting over a proc
directory returns EBUSY. Every instance is
read-only. statfs and fstatfs report 0x9fa0 and ST_RDONLY. Writing
opens, creates and unlinks return EROFS. Linux 6.12 on a read-only
proc mount returns ENOENT for a create of a missing name.

Directories have mode 0555. The root lists cpuinfo, meminfo, self
and numeric process directories through reaping. If the covered
initramfs directory supplies a regular mounts file, proc also
exports that static table for df. self links to the
caller's decimal pid. Each process offers cmdline, comm, exe, fd,
maps, stat and status.
The fd directory lists descriptor numbers. self and exe have mode
0777 and descriptor links 0700. Links use ordinary path resolution.
A named executable or descriptor can be opened again by path.
A tmpfs hard link may yield any current name. An unavailable name
or absent executable gives ENOENT. Anonymous links report pipe or
socket identifiers, anon_inode:[eventfd] or anon_inode:[eventpoll].
They do not duplicate the descriptor on open.

Text files have mode 0444 and stat size zero. Each open snapshots
its text or directory listing. Reopen to refresh it. Reads, preads
and seeks use byte offsets for text. cpuinfo lists online CPUs.
meminfo reports total and free frames in kB and uses free memory
as available. maps lists VMAs in address order with the offset and
current path of each backing vnode, including the ELF interpreter.
Anonymous regions have no path, with labels for heap and stack.

stat has 52 fields. Its parenthesized comm and the Name field in
status show the group leader's task name. status escapes newlines
and backslashes. A worker can change its own name without changing
the leader's. comm returns the name followed by a newline.
cmdline returns this comm with a trailing NUL because
argv is not retained. A zombie has an empty cmdline.
status and stat report running if any thread is runnable or running,
sleeping otherwise, with stopped and zombie states taking precedence.
stat reports parent, group, session, tty,
live thread count, mapped bytes and resident pages excluding the
shared zero frame. Untracked counters and times read as zero.
status includes the name, ids, state and thread count.
Uid and Gid give real, effective, saved and effective again.
Groups lists supplementary groups. The leader's status is also
available as /proc/PID/task/PID/status. During exec's mm exchange a
lookup of exe or open of maps may return ENOENT.

Credentials and access control
------------------------------

PID 1 starts with all IDs zero and no supplementary groups.
Threads share process credentials. Fork and new process clones
copy them. On success execve copies the effective uid and gid to
the saved uid and gid, preserving real and effective IDs and groups.
Set-ID executables and capabilities are unsupported. AT_UID,
AT_EUID, AT_GID and AT_EGID report the IDs at exec.

IDs narrow to 32 bits. Effective uid zero grants privilege for
both user and group changes. A single-ID setter rejects -1 with
EINVAL and sets all three IDs if privileged. Otherwise it sets
only the effective ID, to the real or saved ID. In multi-ID calls,
-1 leaves that argument unchanged. Without privilege, setres*
allows each target from the old triple. The two-ID calls allow a
real ID from the old real and effective pair and an effective ID
from the old triple. Supplying the real ID or an effective ID
different from the old real ID saves the new effective ID.
Denied changes return EPERM without partial updates.

getres* writes three 32-bit words in order. getgroups takes a
signed count, zero for a count query. Negative or short nonzero
counts give EINVAL. setgroups checks privilege first, then the
64-entry kernel limit (Linux allows 65536). An invalid count or
a group of -1 gives EINVAL. Zero clears the list. Groups sort in
ascending order with duplicates preserved. Bad copy addresses
give EFAULT. See user/t_cred.c for the Linux 6.12.115 comparison.

Path walks require directory search permission, as do chdir and
fchdir. Open checks the requested read and write bits, except
O_PATH. Truncation by path needs write permission. Exec requires
a regular file and execute permission. Select owner, group
(including supplementary groups), then other, without combining
classes. Root bypasses these checks except that file execution
needs at least one execute bit. Access uses real IDs throughout
unless AT_EACCESS selects effective IDs.

Directory changes need write and search on each changed parent.
In sticky directories only root, the directory owner or the entry
owner can remove or replace an entry. New tmpfs nodes take the
effective IDs, with group inherited under a setgid directory.
Only owner or root can chmod or set explicit times. Setting both
times to now also accepts write permission. A non-root owner can
keep the uid and select a group they belong to. Mount, umount2,
chroot and pivot_root require effective uid zero.

Signal probes and sends require root or a sender real or effective
uid matching the target real or saved uid. SIGCONT also allows
a shared session. FUSE request headers carry effective IDs.

Process controls (prctl, measured on Linux 6.12.115)
----------------------------------------------------

Only the low 32 bits of the signed int option select the call. The
other four arguments are full words. Unsupported options return
EINVAL. These include PR_CAPBSET_DROP and both PDEATHSIG options.
Punix has no capability enforcement or parent death notification.

* PR_SET_NAME (15) reads up to 15 bytes, stopping at the first NUL.
  PR_GET_NAME (16) writes all 16 bytes including zero padding.
  Copy faults give EFAULT and a failed set keeps the old name.
  A new thread or process inherits the caller's name. Successful
  exec replaces it with up to 15 bytes of the path's basename.
* PR_CAPBSET_READ (23) returns 1 for capabilities 0 through 40
  and EINVAL otherwise, including values with high bits set.
* PR_SET_NO_NEW_PRIVS (38) takes exactly (1, 0, 0, 0) and returns
  zero. PR_GET_NO_NEW_PRIVS (39) takes four zeros and returns the
  bit. Other arguments give EINVAL. The bit starts clear, sticks
  to the thread across exec and passes to children on clone or
  fork. Exec cannot raise privileges via setuid or file caps.
* PR_SET_DUMPABLE (4) takes 0 or 1 and returns zero, or EINVAL for
  any other value. PR_GET_DUMPABLE (3) reads the address space's
  flag. Fork copies it and exec resets it to 1. Punix does not
  write core dumps or provide ptrace.

Name, capability and dumpable calls ignore unused arguments.
user/t_prctl.c compares these operations against Linux.

Implemented (syscall/syscall.h holds the numbers; syscall/dispatch.c,
emitted from dispatch.lean, is the table; proc/sys.c most of the
bodies):

    poll           7   at most POLL_MAX_FDS pollfds, FD_MAX = 1024,
                       RLIMIT_NOFILE (64 until c24); POLLIN when a
                       read would not wait (a pipe with a record, an
                       empty one too, a line or the bytes of the
                       terminal, a regular file always), POLLOUT when
                       a write would not (a pipe with room and a free
                       record, the terminal, a file), POLLHUP on a
                       pipe's read end with no writer, POLLERR on its
                       write end with no reader, POLLNVAL for a
                       descriptor not open; with nothing ready the
                       thread sleeps on the poll wait queue
                       (scheduler/pollwait.h) until an event wakes it,
                       the timeout runs out (in ms, negative for
                       ever) or a signal (EINTR after a handler, a
                       restart to the first call's deadline
                       otherwise); more than POLL_MAX_FDS is
                       EINVAL, as Linux's RLIMIT_NOFILE; a fault on
                       a pollfd is EFAULT. The pollfds stay in the
                       caller's memory (files/pollscan.lean): each
                       scan reads each one and writes its revents
                       back, where Linux copies the array in once
                       and the revents out at the end, so a fault
                       on a pollfd comes after the revents before
                       it were written (Linux writes none), an
                       array that can be read and not written is
                       EFAULT at the first scan (Linux's after its
                       wait), and another thread's change to a
                       pollfd during the wait is seen at the next
                       scan (Linux's never)
    select        23   n bits a set, n cut to the table's size
                       as fd_size reads it once a call (64, or
                       1024 = FD_MAX, Linux's FD_SETSIZE, once a
                       descriptor from 64 up has been open): a bit
                       from there up is neither read nor written,
                       and the sets are read and written in whole
                       words of the bits below it; negative
                       EINVAL; a descriptor ready
                       to read (data, a hang-up or an error), to
                       write (room, or an error), never exceptional;
                       one named and not open is EBADF (Linux
                       cuts n the same way to the size its table
                       has grown to: 64 at first, then 128, 256,
                       512 or 1024 once a descriptor that high has
                       been open, a forked child's cut back to
                       what it holds; so a bit from 128 up for a
                       descriptor not open, in a table grown here
                       and not there that far, is EBADF here and
                       ignored there: measured 2026-11-15,
                       PLAN.md, c21; c26c); the sets
                       rewritten to the ready ones and their count
                       returned, 0 with empty sets at the timeout;
                       the timeval rewritten to the time left, as
                       Linux does (not when the call fails before
                       its wait); the wait and its restart are
                       poll's
    pselect6     270   select with a timespec and, through its sixth
                       argument's pair {set, size}, a signal set for
                       the length of the wait: the pair is read, then
                       the set at the address read (EINVAL unless the
                       size is 8); the thread's own set is back when
                       the call returns or its handler does
    ppoll        271   poll with a timespec (rewritten to the time
                       left, after a fault on a pollfd too, as
                       Linux's) and a signal set, as pselect6's but
                       given directly; the pollfds as poll's
    read           0   any open descriptor with the read mode; the
                       whole range checked, then moved in chunks
                       by the file layer (files/rw.lean); a short
                       count at the end of a file; on the
                       console, a line of the discipline (canonical)
                       or the bytes there (raw), blocking until
                       one is, EINTR on a signal, EAGAIN
                       non-blocking. A read waits only for its
                       first byte (PLAN.md, p3): past it, a pipe or
                       a stream socket with no more answers what it
                       has, as Linux's (a read of more than
                       SYS_WRITE_MAX waited again after a full chunk
                       before); the terminal, which has no poll
                       operation here, still may. A copy out that faults
                       (PLAN.md, p2; user/t_rdfault.c, measured
                       on both kernels): the bytes copied are the
                       count, EFAULT if none. TCP instead keeps
                       the whole reply on EFAULT (see socket).
                       A regular file's
                       position moves by the bytes copied only, as
                       Linux's. The terminal and /dev/zero count
                       the bytes copied; the terminal's line or
                       bytes not copied are gone, as on Linux
                       (its n_tty takes them into a kernel buffer
                       first). An eventfd's read is whole or EFAULT,
                       and its count is taken either way, as on
                       Linux. A pipe's read counts and takes whole
                       pieces, as Linux's page buffers (PLAN.md,
                       p3; files/pipe2.lean): a piece, the rest of
                       the oldest record (a write's buffer) or of
                       the bytes the call still wants, is copied
                       out before it is taken, so a copy that
                       faults leaves it in the pipe, the pieces
                       before it counted, EFAULT with none
                       (pipe2_bytes.lean, `efault_keeps`); the call
                       holds the pipe's call mutex throughout, as
                       Linux's pipe mutex, and gives it up while
                       it waits
    write          1   any open descriptor with the write mode, the
                       same way; EBADF otherwise. To a file of a
                       tmpfs: at the position, or at the end under
                       O_APPEND, whole against every other read
                       and write of the file; bytes between the
                       old end and the position read as zeros;
                       EFBIG at 1 GB (TMPFS_FILE_MAX; Linux's
                       tmpfs allows more), ENOSPC at the mount's
                       limit (half of memory), ENOMEM when no frame
                       is to be had, a short count when some bytes
                       were taken first. FUSE keeps the copied
                       prefix on a fault. Other files discard
                       the faulting chunk or pipe piece. With
                       no progress the usual error is EFAULT.
                       Here /dev/null and /dev/zero copy in
                       first, so a bad source is EFAULT where Linux,
                       which never reads it, answers the count
    open           2   see openat
    creat         85   open(path, O_CREAT | O_WRONLY | O_TRUNC, mode)
                       with the same umask and symlink handling.
    close          3
    stat           4   struct stat as Linux fills it (files/vfs.h,
                       struct kstat): the mount's st_dev, the
                       filesystem's inode, nlink (2 plus the
                       subdirectories for a directory), mode, uid
                       and gid (0 on the initramfs), rdev for a
                       device, size, blksize 4096, blocks by 512
                       (the tmpfs's: 8 for each page a file holds,
                       as Linux's), times (zero on the initramfs;
                       the tmpfs's from the wall clock, at tick
                       resolution T)
    fstat          5   As stat for the open file. Both ends of a
                       pipe report S_IFIFO 0600 and one inode.
                       Sockets report S_IFSOCK 0777. Epoll and
                       eventfd share an anonymous inode with mode
                       0600 and no type bits. These files have
                       device zero, synthetic inode numbers, one
                       link, block size 4096, zero length, zero
                       blocks and zero timestamps.
    lstat          6   as stat, but a symbolic link that is the
                       path's last component is answered itself
                       (mode 0120777, size the target's length), as
                       newfstatat's AT_SYMLINK_NOFOLLOW, readlinkat
                       and openat's O_NOFOLLOW or exclusive create.
                       stat, faccessat, chdir, execve and other
                       opens follow it (PLAN.md, F4f). A lookup
                       follows a link before a slash, but a create
                       with a trailing slash stops at the parent.
                       The target is read from the root or
                       from the link's directory, at most 40 in one
                       lookup, ELOOP for the next and for a loop
    lseek          8   SEEK_SET, SEEK_CUR, SEEK_END on a regular
                       file (EINVAL on a negative result), SET and
                       CUR on a directory's entry index, 0 on the
                       memory devices, ESPIPE on the console. On
                       /dev/vda the range is 0 through disk size
                       inclusive, with END at disk size
    readv         19   as read over at most WRITEV_IOV_MAX iovecs,
                       one read a vector; a vector that faults ends
                       the call with the count before it (on a
                       pipe, Linux's single copy of the whole call
                       answers EFAULT with the bytes left: p3)
    access        21   see faccessat
    pipe          22   see pipe2
    dup           32   the lowest free descriptor
    dup2          33   EBUSY onto a descriptor another thread has
                       reserved and not yet installed (a pipe2 or
                       an open in flight), as on Linux; musl's dup2
                       and dup3 retry on it
                       ; ENOMEM when the descriptor is at or above
                       64 in a table that has not grown (it grows
                       once, to 1024 slots: PLAN.md, c26b) and
                       there is no memory to grow it, as Linux's
                       when its table cannot be expanded; so too
                       F_DUPFD, dup3 and every call that installs
                       a descriptor (open, pipe2, socket, eventfd2,
                       epoll_create1, the rest), where the lowest
                       free slot is that high
    fcntl         72   F_DUPFD, F_DUPFD_CLOEXEC (the minimum cut to
                       32 bits, EINVAL from RLIMIT_NOFILE, the
                       table's size), F_GETFD, F_SETFD,
                       F_GETFL, F_SETFL (O_APPEND, O_NONBLOCK,
                       O_NOATIME),
                       F_GETLK (5), F_SETLK (6), F_SETLKW (7).
                       Other commands give EINVAL. A closed fd
                       gives EBADF, as does O_PATH except for the
                       dups, F_GETFD, F_SETFD and F_GETFL. Record
                       commands first copy in struct flock, so a
                       bad address can give EFAULT before EBADF.
                       On x86-64 the record is 32 bytes. Type and
                       whence are shorts at 0 and 2, start and len
                       signed longs at 8 and 16, pid an int at 24.
                       SEEK_SET, SEEK_CUR and SEEK_END are valid.
                       Zero length extends to infinity, negative
                       length ends just before the specified byte.
                       A negative first byte gives EINVAL, signed
                       offset overflow EOVERFLOW. F_RDLCK requires
                       read access and F_WRLCK write access when
                       setting. F_UNLCK removes a range. F_GETLK
                       returns F_UNLCK or the conflicting type,
                       SEEK_SET, start, length and holder PID.
                       F_SETLK gives EAGAIN on conflict. F_SETLKW
                       waits, with EINTR on signal and EDEADLK
                       for a direct two-owner cycle. Locks belong
                       to the process sharing the descriptor table.
                       Fork starts with none. Closing any fd on the
                       vnode releases all its owner's ranges there.
    flock         73   LOCK_SH (1), LOCK_EX (2) or LOCK_UN (8),
                       optionally with LOCK_NB (4). Invalid modes
                       give EINVAL. A closed or O_PATH fd gives
                       EBADF. Independent of record locks. Dup and
                       fork share the open description's lock until
                       unlock or final put. A conversion can lose
                       the old lock. Conflicts wait interruptibly
                       (EINTR) or give EAGAIN with LOCK_NB.
                       Both families require a vnode here. Anonymous
                       streams without one give EBADF.
    getcwd        79   the length with the NUL, ERANGE when the
                       buffer is too small (a size of 0 too);
                       at most SCRATCH_LEN bytes of path; across
                       mounts, ENOENT for a removed cwd and EFAULT
                       for a buffer not mapped as Linux's (measured,
                       user/t_getcwd.c); ENOENT, where Linux
                       answers the path, for a cwd under a mount
                       made over a directory above it
                       (PLAN.md, x-getcwd-vnode-path)
    chdir         80   a directory, by path; ENOTDIR otherwise
    fchdir        81   directory fd including O_PATH, EBADF for a
                       missing fd and ENOTDIR for another file
    chroot       161   replace the caller's filesystem root, preserve
                       cwd and open fds. Outside the new root getcwd
                       answers ENOENT. Requires root.
    pivot_root   155   move a mounted root under the new root at a
                       directory below it. Also supports moving the
                       initial image. Stacking on the mount root
                       itself is unsupported. See user/t_chroot.c.
    mknod        133   S_IFIFO on tmpfs or FUSE, masked by umask
    mknodat      259   likewise relative to dirfd. Other types EINVAL.
    readlink      89   as readlinkat with AT_FDCWD
    getdents64   217   linux_dirent64 records, "." and ".." first,
                       in the filesystem's order; EINVAL when the
                       first does not fit
                       (a call ends at the first chunk of
                       SYS_WRITE_MAX bytes that whole records do
                       not fill, files/rw.lean's loop, so it
                       returns about that much where Linux fills
                       the buffer; a reader that loops to 0 sees
                       every entry on both; measured
                       2026-11-15, PLAN.md f4a)
    openat       257   O_RDONLY, O_WRONLY, O_RDWR and the fourth
                       access mode (neither), O_PATH, O_CLOEXEC,
                       O_DIRECTORY, O_NONBLOCK and O_APPEND kept.
                       O_NOATIME (01000000) is visible in F_GETFL
                       unless O_PATH discarded it. Adding it at
                       open or F_SETFL requires owner or root
                       (EPERM otherwise).
                       On a tmpfs (/tmp) as Linux: O_CREAT makes a
                       missing regular file (the mode's permission
                       bits masked by umask), with O_EXCL
                       EEXIST where the name is there; O_TRUNC
                       empties a regular file whatever the access
                       mode (O_PATH drops both); O_CREAT with
                       O_DIRECTORY EINVAL before the path is
                       looked at. O_CREAT with a trailing slash
                       gives EISDIR (EEXIST with O_EXCL for just
                       slashes or a final dot or dot-dot). A
                       missing parent gives ENOENT. A
                       directory under O_CREAT or O_TRUNC, or
                       opened to write, EISDIR. O_CREAT through a
                       dangling link (PLAN.md, w2f) makes the link's
                       target, its text walked from the link's
                       directory, a link found there followed in
                       turn (40 in all, then ELOOP): its missing
                       parent ENOENT, a slash after its name
                       EISDIR; O_EXCL is EEXIST and O_NOFOLLOW
                       ELOOP, the link itself not followed, as
                       Linux's (user/t_tmplink.c). One difference: a
                       full descriptor table (EMFILE) is found
                       after O_TRUNC has emptied the file, where
                       Linux finds it before. On the initramfs,
                       read-only here where Linux's is writable
                       (the one deliberate divergence of the file
                       calls): O_CREAT of a missing name in a
                       directory that is there, O_TRUNC of a
                       regular file and the write mode on one are
                       EROFS; O_EXCL on an existing file
                       EEXIST; a path through a file ENOTDIR, a
                       missing one ENOENT, a component over
                       NAME_MAX or a path over EXEC_STR_MAX
                       ENAMETOOLONG (Linux allows 4096); O_NOFOLLOW
                       on a last link ELOOP, after O_DIRECTORY's
                       ENOTDIR as Linux orders them, and with
                       O_PATH the link itself (fstat is the link's,
                       readlinkat(fd, "") its target)
    newfstatat   262   stat relative to a directory descriptor or
                       AT_FDCWD. With AT_EMPTY_PATH, "" gives
                       fstat of the descriptor, including O_PATH,
                       or stat of the cwd for AT_FDCWD. A bad fd
                       gives EBADF. Without the flag, "" gives
                       ENOENT. A nonempty relative name still
                       requires a directory (ENOTDIR). Also accepts
                       AT_SYMLINK_NOFOLLOW and AT_NO_AUTOMOUNT
                       (no effect here for the latter). Other bits
                       give EINVAL. A bad output address gives
                       EFAULT.
    statx        332   newfstatat lookup and flags. AT_EMPTY_PATH
                       also accepts NULL for a nonnegative fd.
                       Either AT_STATX_FORCE_SYNC or
                       AT_STATX_DONT_SYNC uses normal getattr.
                       Both together, unknown flags or mask bit 31
                       give EINVAL before pathname input. Lookup
                       errors precede EFAULT on the 256-byte result.
                       The mask includes BASIC_STATS and MNT_ID
                       even for a zero request. MNT_ID_UNIQUE
                       replaces MNT_ID when requested. Mount IDs
                       use the mount's device counter, with separate
                       IDs for pipes, sockets and anonymous inodes.
                       Requested BTIME is the creation time on
                       tmpfs and zero on the read-only initramfs,
                       including device nodes. Other filesystems
                       omit it. Unsupported fields are zero.
    readlinkat   267   a link's target, at most the size's bytes,
                       no NUL, and the count copied; EINVAL for a
                       path that is no link; a size of zero or less
                       (an int: the register's low 32 bits) EINVAL
                       before the path is looked at, as Linux; the
                       buffer is checked at the copy, after the
                       lookup (EFAULT; a missing path ENOENT
                       first); links are the image's
                       (tools/mkinitrd.py) and a tmpfs's
                       (symlinkat), a target at most
                       PATH_MAX_KERNEL - 1 (255) bytes where Linux
                       allows 4095; an empty path names dirfd's own
                       file, as Linux: EBADF for a bad dirfd, the
                       target of an O_PATH|O_NOFOLLOW descriptor of a
                       link, else ENOENT
    faccessat    269   F_OK for existence. R_OK, W_OK and X_OK
                       check permissions. W_OK can give EROFS.
                       Syscall 269 takes no flags.
    faccessat2   439   As faccessat with three optional flags.
                       AT_SYMLINK_NOFOLLOW tests the last link
                       itself, even if dangling. A trailing slash
                       still requires a directory. AT_EACCESS
                       uses effective IDs. With
                       AT_EMPTY_PATH, "" names dirfd's file
                       (including O_PATH) or the cwd for AT_FDCWD.
                       Both ends of a pipe, sockets, epoll and
                       eventfd pass F_OK, R_OK and W_OK. Only
                       sockets among these pass X_OK. As for
                       newfstatat, "" without the flag gives
                       ENOENT and a nonempty relative name on
                       these files gives ENOTDIR.
                       Other flag or mode bits give EINVAL before
                       the pathname is read. A null pointer gives
                       EFAULT even with AT_EMPTY_PATH.
    dup3         292   O_CLOEXEC; the same descriptor EINVAL; EBUSY
                       as dup2
    pipe2        293   O_CLOEXEC and O_NONBLOCK, others EINVAL; the
                       two descriptors are reserved, their numbers
                       copied out, and only then installed, as on
                       Linux: a pointer that faults is EFAULT with
                       no descriptor left installed and both files
                       put (until 2026-11-14 both stayed installed);
                       while reserved a descriptor names no file
                       (EBADF to a read or a close, EBUSY to a dup2
                       onto it) and no other call is handed it; the
                       ring holds PIPE_SIZE (4096) bytes where
                       Linux's holds 65536; a read returns what is
                       there, the end of the file once no write end
                       is open, EAGAIN non-blocking; a write takes
                       every byte, sleeping for room; a chunk of at
                       most PIPE_BUF waits for room for all of it
                       and goes in whole (EAGAIN non-blocking if it
                       does not fit), where until 2026-11-12 it put
                       in what fitted; the ring's bytes are records
                       of the writes, at most PIPE_RECS (16), as
                       Linux's page buffers: a write of less than
                       PIPE_BUF merges into the newest record whose
                       page has room, else takes a record, waiting
                       for one as for room (EAGAIN non-blocking); a
                       write whose copy in faults takes an empty
                       record where Linux's takes its empty buffer,
                       or answers EFAULT where it would have
                       merged (user/t_rdfault.c's pipe buffers); a
                       read end polls readable with a record held,
                       an empty one too; a write of more than
                       SYS_WRITE_MAX to a pipe takes one frame for
                       the write's length (the stage, files/rw.lean)
                       and hands the pipe pieces of PIPE_BUF through
                       it, so a write of up to PIPE_BUF is whole
                       against other writers as on Linux (until
                       2026-11-12 the file layer handed a pipe chunks
                       of SYS_WRITE_MAX and a write was whole per
                       such chunk; user/t_file.c's two writers); no
                       frame for the stage is ENOMEM, nothing having
                       been written, as Linux's pipe_write returns
                       when its alloc_page fails (fs/pipe.c, v6.12:
                       `ret = ret ? : -ENOMEM`); with no read end
                       open SIGPIPE to the caller's group and EPIPE
                       (the count so far when some bytes went);
                       fstat says a fifo, lseek ESPIPE
    eventfd2     290   a counter as a descriptor (files/eventfd.c,
                       emitted from files/eventfd.lean): initval is
                       Linux's unsigned int; EFD_CLOEXEC and
                       EFD_NONBLOCK, any other bit EINVAL, and
                       EFD_SEMAPHORE among them (Linux takes it: a
                       read takes one). A write of eight bytes adds
                       them as a number, all ones EINVAL, a sum past
                       2^64 - 2 EAGAIN non-blocking and otherwise a
                       sleep until a read; any other length EINVAL.
                       A read into at least eight bytes takes the
                       whole count and leaves zero, EAGAIN on a
                       count of zero non-blocking and otherwise a
                       sleep until a write; a shorter buffer EINVAL.
                       poll: POLLIN with a count, POLLOUT below
                       2^64 - 2. A read or a write of no bytes is 0,
                       the file layer's answer before the file is
                       asked, where Linux says EINVAL. eventfd (284)
                       stays ENOSYS (musl calls eventfd2 first)
    epoll_create1 291  an epoll as a descriptor (files/epoll.c, emitted
                       from files/epoll.lean); EPOLL_CLOEXEC, any other
                       bit EINVAL. epoll_create (213) stays ENOSYS
    epoll_ctl    233   ADD, MOD, DEL of a registration for fd. Errors in
                       Linux's order: EFAULT (the event, for ADD and
                       MOD; a NULL event too), EBADF (either
                       descriptor), EPERM (a file with no poll
                       operation, as for regular files, directories,
                       /dev/null, /dev/zero and /dev/urandom), EINVAL
                       (epfd not an epoll or fd its own file),
                       EEXIST, ENOENT. Differences.
                       A registration is of the descriptor, not of
                       the open file: it leaves when the descriptor
                       is closed, even with a duplicate still open
                       (Linux's stays, reported with the old number
                       and beyond reach of DEL, until the last
                       duplicate closes), and a descriptor a child
                       closes after fork leaves the epoll they
                       share. An epoll holds at most EPOLL_WATCH_MAX,
                       64, registrations of open descriptors: ENOSPC
                       at the next ADD (Linux's limit is per user and
                       high); those of closed descriptors leave at a
                       scan, and an ADD that finds the list full runs
                       one before it answers. An epoll
                       cannot be registered in an epoll: EINVAL
                       (Linux nests them, ELOOP for a cycle).
                       EPOLLONESHOT and EPOLLEXCLUSIVE are EINVAL;
                       EPOLLRDHUP is reported for a local socket
                       whose peer wrote its last (no other file
                       here half-closes); a DEL whose event
                       pointer is not NULL and faults is EFAULT
                       (Linux does not read it)
    epoll_pwait  281   the events ready, at most maxevents, a timeout
    epoll_wait   232   in milliseconds (negative: forever); the same
                       call, epoll_wait with no signal set. EINVAL
                       for maxevents not in 1..INT_MAX/16 and for a
                       set whose size is not 8, EBADF, EINVAL for a
                       descriptor that is no epoll, EFAULT for the
                       set, and for the array only when there is an
                       event to deliver, as Linux. Level-triggered:
                       reported while the file's poll operation
                       answers an event asked, EPOLLERR or EPOLLHUP.
                       Edge-triggered (EPOLLET): reported once when
                       added or modified while ready, then once
                       after each event on the file: a write to a
                       pipe or its writer's close for the read end, a
                       read or the reader's close for the write end
                       (Linux counts a read only when the pipe was
                       full), a change of an eventfd's count, input
                       for the terminal; two events between two waits
                       are one report. With more ready than
                       maxevents the next wait starts after the last
                       slot reported. Two waiters on one epoll: an
                       edge is reported to one. A signal ends the
                       wait as it ends poll's. poll on an epoll's
                       descriptor: POLLIN when a wait would report.
                       Cost: every event on any file wakes every
                       waiter, which scans its whole list, at most
                       EPOLL_WATCH_MAX probes
    mmap           9   Anonymous memory or regular files.
                       The kernel ignores the hint and allocates down
                       toward the heap ceiling. MAP_FIXED replaces only
                       covered mmap space. A hole or an address outside
                       that space gives EINVAL. The process can hold
                       USER_VMA_MAX (65536) runs, including image, heap
                       and stack. Splits that exceed the limit give
                       ENOMEM. Adjacent equivalent runs merge.
                       Select one sharing mode. Zero length or an
                       unaligned file offset gives EINVAL. The rounded
                       extent must fit below the signed offset limit
                       (EOVERFLOW). A missing descriptor or O_PATH
                       gives EBADF. All file maps require read access.
                       Shared write requires O_RDWR. Missing rights give
                       EACCES even on a read-only mount, where a writer
                       open fails with EROFS. Files without a pager
                       and direct FUSE handles on shared mappings
                       give ENODEV. W+X gives EPERM. PROT_NONE
                       reserves addresses.

                       MAP_SHARED maps tmpfs and buffered FUSE
                       directly. Initramfs sharing is read-only.
                       Independent opens, fork and aliases see
                       the same bytes. Close and unlink
                       preserve mappings. A writer open retained by a
                       mapping still excludes exec and read-only
                       remount.

                       Interrupted FUSE exit writeback continues
                       in the kernel. Normal unmount waits for
                       queued writes and handle release. Forced
                       unmount aborts the connection first and
                       can lose outstanding writes.

                       MAP_PRIVATE supports all three. Cached pages
                       detach on private write. A tmpfs or FUSE
                       shrink revokes even private copies of whole
                       pages beyond EOF. The last cached page has
                       a zero tail. Detached copies of that page
                       survive. Shared tmpfs holes consume quota on
                       first access. Quota exhaustion, access wholly
                       beyond EOF and backing errors give SIGBUS with
                       BUS_ADRERR and the fault address. A kernel copy
                       can return a short count or EFAULT. Memory
                       pressure can evict clean archive and FUSE
                       pages.
                       Anonymous pages start untouched. Reads use the
                       shared zero frame and writes allocate private
                       frames. Page tables for these runs are reserved
                       up front. Writable requests larger than physical
                       memory give ENOMEM unless MAP_NORESERVE is set.
                       The faulting group takes SIGKILL on frame
                       exhaustion. The last USER_FRAME_RESERVE frames
                       are kept for kernel use.
    mprotect      10   Require complete coverage or return ENOMEM.
                       Keep bytes across PROT_NONE and respect W^X and
                       fork sharing on later widening. Check allocation
                       and overcommit before changing the range.
                       Preserve MAP_NORESERVE. File pages stay absent
                       until touched. A shared mapping without
                       write rights cannot gain them (EACCES).
    munmap        11   whatever is mapped in the range, and the
                       reservations trimmed; 0 for a range with
                       nothing in it, as Linux. The cost is the
                       mappings and the page tables the caller
                       has under the range, not its length, and
                       the call makes no page table (PLAN.md, m3;
                       user/t_range.c). A page table whose last
                       page went goes back to the kernel with
                       the call, and the tables above it that
                       this empties (PLAN.md, m3b;
                       user/t_trim.c; until then it stayed the
                       caller's until its exit); brk's shrink
                       and an mmap of PROT_NONE over mapped
                       pages likewise, in a space that two
                       processes share too (clone with CLONE_VM
                       and without CLONE_THREAD; until m6 such
                       a space kept its emptied tables until
                       its last exit)
    brk           12   a heap of at most USER_BRK_MAX bytes above the
                       image, below the stack guard, grown by
                       untouched zero pages (no
                       frame until a page's first write, as
                       mmap's); the unchanged break on any refusal,
                       too few frames for the page tables among
                       them, with none kept
    rt_sigaction  13   handler, flags, restorer and mask; SA_SIGINFO
                       (the handler always gets all three arguments),
                       SA_ONSTACK, SA_NODEFER and SA_RESETHAND act as
                       on Linux; SA_RESTART is accepted and restarts
                       nothing; SIGKILL and SIGSTOP are EINVAL;
                       sigsetsize must be 8
    rt_sigreturn  15   the frame at the stack pointer: every register,
                       the mask and the floating-point image as the
                       ucontext says; of its flags the arithmetic
                       ones, TF, DF, RF and AC (Linux's FIX_EFLAGS),
                       ID and NT staying the handler's; a frame that
                       cannot be read, whose rip is not a user
                       address, whose cs (or, with
                       UC_STRICT_RESTORE_SS, ss) is not the user
                       selector, or whose floating-point image has
                       reserved MXCSR bits set, is SIGSEGV
    rt_sigprocmask 14  per thread; a blocked fatal signal waits for a
                       thread that does not block it; SIGKILL and
                       SIGSTOP cannot be blocked; sigsetsize 8
    ioctl         16   Only the low 32 request bits count, including
                       for structure sizes. FIONBIO (0x5421) works
                       on every open file. A missing
                       or O_PATH descriptor gives EBADF before arg
                       is read. Read one int at arg (EFAULT on a
                       bad address, no write back). Zero clears
                       O_NONBLOCK and any other value sets it on
                       the open file shared by duplicates.
                       The console's requests: TCGETS, TCSETS, TCSETSW
                       and TCSETSF (the 36-byte kernel termios;
                       TCSETSF flushes the input), TIOCGWINSZ and
                       TIOCSWINSZ (zero rows and columns, as the
                       reference kernel's serial console answers),
                       TIOCGPGRP, TIOCSPGRP and TIOCGSID (the
                       foreground process group and the session, for
                       a caller whose controlling terminal it is,
                       else ENOTTY; TIOCSPGRP wants a group of the
                       caller's session, else EPERM, or ESRCH for
                       none, and stops a background caller with
                       SIGTTOU first unless it ignores or blocks it),
                       TIOCSCTTY (a session leader without a terminal
                       takes it; arg 1 steals it from another
                       session) and TIOCNOTTY (gives it up; a leader's
                       hangs the session up), FIONREAD, TCFLSH;
                       TCSETS and its forms and TCFLSH from a
                       background caller stop it with SIGTTOU.
                       FIONREAD (0x541b) writes one int. Either end
                       of a pipe or FIFO reports unread bytes, as
                       do AF_UNIX streams and sequenced packets.
                       AF_UNIX datagrams and UDP report the first
                       payload length, zero for an empty queue.
                       TCP includes bytes saved after a read fault.
                       TCP and UDP need netsock 1.4 (else ENOTTY).
                       Regular files give the low 32 bits of size
                       minus offset, possibly negative past EOF.
                       Bad and O_PATH descriptors give EBADF,
                       listeners and epoll EINVAL, directories,
                       eventfd and /dev/null ENOTTY, all before
                       a bad output pointer gives EFAULT.
                       Unsupported requests give ENOTTY except
                       on /dev/random and /dev/urandom, which give
                       EINVAL for them and for FIONREAD.
                       /dev/vda takes output-only queries listed
                       below. Other device structures are copied in
                       and back out whole. On /dev/net0 two
                       requests of this kernel's own, in its private
                       range (Linux's SIOCDEVPRIVATE..+15, 0x89f0 to
                       0x89ff, which Linux gives no character
                       device): NETDEV_GETMAC 0x89f0, the device's
                       MAC, 6 bytes at arg; NETDEV_GETMTU 0x89f1, the
                       MTU, 1500, an int at arg; NETDEV_GETTXCOUNT
                       0x89f2, the frames offered to the device since
                       boot, 8 bytes at arg (files/netdev.h). On
                       /dev/null one more, which Linux answers
                       ENOTTY: MEM_GETFRAMES 0x89f8, the frame
                       allocator's free count and a census of the
                       frame table by owner, MEM_FRAMES_WORDS words
                       of 8 bytes at arg (files/mem.h; PLAN.md, m2);
                       and MEM_GETTOUCH 0x89f9, three words: the
                       pages given a frame by a first write, those
                       given the zero frame by a first read, and
                       the flush cross-calls run for user memory
                       (PLAN.md, m5b); and MEM_GETSCHED 0x89fa,
                       four words: the ticks since boot, every
                       CPU's together, those that found a thread
                       of a better level queued on the CPU than
                       the one running, those at which a thread
                       ran on past its slice over a worse level
                       (PEB-1137), and the scheduler's passes
                       that took a CPU from a thread that stays
                       runnable for one of a worse level
                       (PEB-726)
    writev        20   descriptors as write; at most WRITEV_IOV_MAX
                       iovecs, else EINVAL; a vector outside the
                       user half is EFAULT;
                       the count written so far on a fault (one
                       write a vector: a good vector then a bad one
                       puts the first in and answers its count, where
                       Linux, whose pipe copies the call's bytes into
                       one page buffer, answers EFAULT with nothing
                       in; measured, user/t_rdfault.c); on a
                       record file (including UDP sockets) the
                       iovecs gathered into one write of their
                       total: at most the device's message size
                       (/dev/net0 NET_FRAME_MAX, 1514, else
                       EMSGSIZE; /dev/fuse FUSE_REPLY_MAX, 32784,
                       else EINVAL; IPv4 UDP 65507 with wire 1.2,
                       else EMSGSIZE), ENOMEM when the frames a
                       message over RECORD_SCRATCH (2048) is
                       staged in cannot be had, and a fault
                       anywhere EFAULT with nothing written; on
                       any other file each iovec is a write of its
                       own, so to a tmpfs file each is whole and
                       an O_APPEND writev's iovecs each land at the
                       end, but another writer's bytes may come
                       between two of them, where Linux's writev
                       is one write
    sched_yield   24   gives the CPU to a queued thread of the
                       caller's priority level or a better one,
                       and returns at once if there is none: a
                       thread of a worse level is not run by a
                       yield (strict priority; Linear PEB-726,
                       scheduler/INVARIANTS.md, "Liveness").
                       Linux's SCHED_OTHER yield has no such
                       line to draw; a program that yields to
                       let a nicer process run will spin here
    mremap        25   old_address, old_size, new_size, flags
                       (0, MREMAP_MAYMOVE, MREMAP_FIXED,
                       MREMAP_DONTUNMAP), new_address. Shrinks in
                       place (including across multiple VMAs), grows
                       in place when the range ends at the VMA end
                       and the gap is free, moves with MREMAP_MAYMOVE,
                       and relocates with MREMAP_FIXED (into a free
                       range or replacing existing mappings, including
                       fixed-shrink). MREMAP_DONTUNMAP requires
                       MREMAP_MAYMOVE, old_len == new_len, and an
                       anonymous private mapping, leaving the source
                       VMA mapped with lazy zero pages. old_size == 0
                       duplicates a MAP_SHARED mapping (EINVAL on
                       private). Page tables and frames move verbatim
                       (preserving COW, PROT_NONE, lazy entries, and
                       W^X) with SMP TLB shootdown before destination
                       publication (vm/mremap.c) and full rollback on
                       mid-move OOM. MREMAP_FIXED destinations must
                       lie within the mmap arena [brk_start +
                       USER_BRK_MAX, USER_MMAP_TOP].
    msync         26   Page-aligned address, length rounded up.
                       Unknown flags, misalignment or combining
                       MS_ASYNC and MS_SYNC give EINVAL. A hole
                       gives ENOMEM. MS_SYNC writes dirty shared
                       FUSE pages in range then sends data-only
                       FSYNC. MS_ASYNC and MS_INVALIDATE alone
                       require no transfer. Unmapping, exit and
                       last writable release also request a drain.
                       Writeback stops at EOF. Errors can reach
                       sync callers. An aborted request returns
                       ENOTCONN here, ECONNABORTED on Linux 6.12
                       when the daemon had read the request.
    madvise       28   MADV_NORMAL and MADV_FREE do nothing.
                       MADV_DONTNEED drops file translations. The
                       next access fetches current backing data.
                       Anonymous pages return to zero. Permissions stay
                       unchanged. Holes give ENOMEM after applying the
                       advice to covered runs. Other advice gives
                       EINVAL.
    nanosleep     35   rounded up to ticks of TICK_MS; EINTR when a
                       handler is run, noticed within two ticks;
                       restarted to its first deadline otherwise (a
                       stop and a continue); rem is not written
    getitimer     36   ITIMER_REAL (0), shared by the thread group.
                       The 32-byte itimerval has interval then value,
                       each in signed 64-bit seconds and microseconds.
                       Invalid selectors give EINVAL before copyout.
                       ITIMER_VIRTUAL and ITIMER_PROF give ENOSYS
                       for both calls.
    setitimer     38   Copy in first. A null input or zero value
                       disarms and clears the interval. Negative
                       fields or microseconds above 999999 in either
                       timeval give EINVAL. Copy the previous timer
                       out last if requested. EFAULT there leaves the
                       change in force. Delays saturate at INT64_MAX
                       nanoseconds truncated to microseconds.
                       The monotonic tick clock drives SIGALRM.
                       A nonzero interval repeats, coalescing missed
                       periods. A new group starts disarmed and exec
                       preserves the timer. musl alarm uses this call.
    getpid        39
    clone         56   CLONE_THREAD | CLONE_VM a thread; CLONE_VM a
                       group sharing the space, and with it one
                       break, one mmap area and its reservations,
                       as the reference kernel's one mm (PLAN.md,
                       m6; user/t_vmshare.c: until then each group
                       kept its own account and lock, and the two
                       could panic the kernel); neither, a copy; with
                       CLONE_VFORK the parent waits; CLONE_SETTLS
                       sets the child's FS base; CLONE_PARENT_SETTID
                       writes the child's id to ptid before the
                       child can run, as Linux does, and a store
                       that cannot land (a read-only page, nothing
                       mapped) is ignored, the clone made and its
                       id answered, as Linux does; a new thread is
                       found by its id (tkill) from clone's return
                       (proc/INVARIANTS.md, "The tid word before
                       the child"; user/t_clonetid.c). Differences,
                       written (PEB-1164): a ptid in the
                       kernel's half answers EFAULT with nothing
                       made, and so does a ctid there whatever the
                       flags, where Linux makes the clone and
                       leaves the word alone; and for a few
                       instructions after the word is written the
                       new thread is not yet found by its id, so a
                       tkill by another thread that read the word
                       then answers ESRCH, where Linux delivers;
                       CLONE_CHILD_CLEARTID makes ctid the
                       word zeroed and futex-woken at the child's
                       exit; CLONE_CHILD_SETTID stores the child's id
                       at ctid at the child's first run, before its
                       first instruction in ring 3, as Linux does, a
                       store that cannot land ignored (musl does not
                       ask; PEB-1164); the other flags are accepted
                       and mean nothing yet; EAGAIN when
                       thread_cap threads are alive (a number
                       fixed at boot from memory, at most 1024,
                       threads/thread.h) or no thread unit can be
                       had, as Linux answers at threads-max;
                       ENOMEM for the other resources
    clone3       435   64 through 4096 bytes. Smaller gives EINVAL,
                       larger E2BIG. An unreadable buffer gives
                       EFAULT. Missing fields are zero. Bytes past
                       the 88-byte v2 prefix must be zero or the
                       call gives E2BIG. Stack base and size are
                       both zero or both nonzero. Their sum gives
                       the initial stack pointer in the user half.
                       The exit signal is separate and at most 64.
                       THREAD needs SIGHAND and no exit signal.
                       SIGHAND needs VM and excludes CLEAR_SIGHAND.
                       Invalid combinations give EINVAL.
                       Uses clone's TLS and tid rules above and
                       accepts VM, FS, FILES, SIGHAND, VFORK,
                       THREAD, SYSVSEM, SETTLS, PARENT_SETTID,
                       CHILD_SETTID and CHILD_CLEARTID. All names
                       here have the CLONE_ prefix. CLEAR_SIGHAND
                       resets caught handlers in the new group.
                       As for clone, groups have private signal
                       tables and exit notification uses SIGCHLD.
                       There are no SysV semaphore adjustments.
                       Punix returns EINVAL for other flags,
                       including PIDFD, namespaces and INTO_CGROUP,
                       and for a set_tid pointer or nonzero count.
    fork          57
    vfork         58
    execve        59   a regular file with an execute bit, by path
                       (ENOENT, EACCES for a directory or a file
                       without one); at most EXEC_ARGV_MAX pointers
                       (512 including the null) per vector.
                       Each argument or environment string fits
                       EXEC_ARG_STR_MAX (4096 bytes) and all fit
                       EXEC_ARG_MAX (128 KiB), counting NULs.
                       Exceeding these limits returns E2BIG.
                       Paths retain EXEC_STR_MAX (256 bytes).
                       Null argv or envp means an empty vector.
                       Up to five #! scripts may precede the
                       ELF image. Further recursion gives ELOOP.
                       Spaces and tabs separate the interpreter
                       from one optional argument. Internal
                       whitespace and CR survive. The first 256
                       bytes must delimit the path (ENOEXEC
                       otherwise). An argument can be truncated
                       at offset 255. Each hop replaces argv[0]
                       with the interpreter, optional argument
                       and script path, even for empty argv.
                       AT_EXECFN and comm use the original path
                       and its basename respectively.
                       ET_EXEC or ET_DYN, static or with one
                       PT_INTERP. The interpreter needs the same
                       permissions and writer exclusion at open.
                       Its file mappings retain ordinary pins.
                       A name needs 2 to 4096 bytes including
                       the final NUL. ENOEXEC for bad length,
                       empty or unterminated name, EIO for a
                       short read, ELIBBAD for bad ELF magic.
                       Punix refuses duplicate and nested names
                       with ENOEXEC. Linux 6.12 uses only the
                       first name and ignores nested names.
                       ET_DYN mains use a fixed bias. The heap
                       follows the main image. The interpreter
                       sits above the heap limit and ordinary
                       mmap area. It starts at its own entry.
                       AT_BASE gives its bias or zero. AT_ENTRY,
                       AT_PHDR, AT_PHENT and AT_PHNUM describe
                       the main program. Also supplied are
                       AT_PAGESZ, AT_RANDOM, AT_EXECFN, AT_SECURE
                       and real and effective user and group IDs.
                       Writable executable segments are refused.
                       Private PT_LOAD mappings replace whole pages
                       in header order. They are readable, with
                       write or execute from p_flags. The first page
                       includes the file prefix before p_offset.
                       Equal sizes leave the final file page whole.
                       With more memory than file bytes, zero the
                       suffix from p_offset + p_filesz on fault,
                       even for a read-only segment (Linux 6.12
                       can leave file bytes there). Further pages
                       and pure bss are demand zero, with segment
                       permissions (Linux makes bss writable).
                       A file page starting at or beyond EOF gives
                       SIGBUS on access, including instruction
                       fetch. Partial EOF pages end in zeros.
                       Exec reserves an 8 MiB private stack and
                       maps only the initial arguments, environment
                       and auxiliary data. Deeper pages read as
                       zero and take frames on write. The guard
                       page below the stack faults with SIGSEGV.
                       The virtual address range and
                       USER_VMA_MAX bound placement.
                       ENOMEM during construction leaves the old
                       image intact. Faults need memory for only
                       the touched pages and tables. FUSE mappings
                       keep the open handle for later reads. Exec
                       also keeps a counted reference to the
                       executable's vnode held on the address space
                       (`mm->exe`, `[PEB-1121]`, user/t_execimg.c)
                       until the address space is freed (unmounting
                       the mount under a running program answers
                       EBUSY). ETXTBSY for execve with a writer
                       open, or for a write open, O_TRUNC (even
                       with O_RDONLY) or truncate while the image
                       is held. Local execute permission and
                       read-only mount checks come first. FUSE
                       refreshes mode and length under the hold.
                       Rename and unlink
                       remain possible (`[PEB-1198]`). Exec resets
                       the dispositions (SIG_IGN kept), the FS base
                       and the tid word, keeps the mask; the
                       group's other threads are gone before the
                       image runs, and its one thread's id is the
                       pid, whichever thread called. Threads of
                       one group that call it at once: one call
                       gets past its point of no return (the last
                       of what can fail) and its image runs; a
                       call that reaches that point after it, or
                       after an exit_group or a fatal signal, does
                       not return: the thread exits there, as the
                       reference kernel's does (de_thread), and a
                       thread that had not got so far leaves as
                       every other thread does. A call that fails
                       (ENOENT and the rest) fails before that
                       point and ends no thread (PLAN.md,
                       x-exec-two-threads; user/t_execrace.c)
    exit          60
    wait4         61   pid > 0 a child, -1 any, 0 the caller's
                       process group, < -1 the group -pid; WNOHANG,
                       WUNTRACED (a child stopped since the last
                       report, once) and WCONTINUED (continued, once);
                       __WALL, __WCLONE and __WNOTHREAD accepted;
                       the status word is Linux's (exit code << 8,
                       the signal number, stop signal << 8 | 0x7f,
                       0xffff), written only when a pid is the
                       answer (not on WNOHANG's 0); a child that
                       has exited is collected only once its
                       memory, descriptors and working directory
                       are let go, and its SIGCHLD comes then too,
                       as on Linux (proc/INVARIANTS.md, "A wait
                       follows the release"; user/t_exitwait.c);
                       a signal to take
                       restarts the wait or returns EINTR, as its
                       handler's SA_RESTART says. A rusage, when
                       given, is written after the status and only
                       if a pid is still the answer, as Linux's
                       wait4 orders it: a bad one is EFAULT with the
                       child reaped and its status written; WNOHANG
                       with none ready leaves it untouched. Every
                       field is zero, the two times included: no
                       time is counted per thread or per process
                       (the tick counts per CPU) and no fault,
                       switch, block or signal count is kept. A
                       status pointer outside the user half is
                       EFAULT before the wait (Linux waits first);
                       one inside it that faults is EFAULT after.
                       waitid (247) and pidfd_open (434) are ENOSYS
                       (Go's os/exec falls back to wait4)
    kill          62   pid > 0 a group, 0 the caller's process group,
                       -1 every group but init and the caller's, < -1
                       the process group -pid (ESRCH when none); the
                       signal is pending for each unless ignored as
                       it is sent (SIG_IGN, or SIG_DFL for SIGCHLD,
                       SIGURG, SIGWINCH, SIGCONT; for pid 1, SIG_DFL
                       for any, see "Signals"); SIGKILL is fatal at
                       once; SIGCONT continues a stopped group as it
                       is sent and cancels pending stop signals, and
                       a stop signal cancels a pending SIGCONT; 0 is a
                       probe; the handler's si_code is SI_USER, si_pid
                       the sender's pid, si_uid its real uid
    uname         63   Punix, punix, 6.12.0-punix, x86_64 (the
                       differential programs print only whether
                       sysname is Linux or Punix)
    getrusage     98   RUSAGE_SELF, RUSAGE_CHILDREN, RUSAGE_THREAD
                       (who an int), every field zero as wait4's;
                       any other who EINVAL before the pointer is
                       looked at, then EFAULT, in Linux's order.
                       times (100) is ENOSYS
    sysinfo       99   112 bytes on x86-64. Boot seconds rounded up,
                       total and free RAM in bytes, live threads,
                       mem_unit 1. Other fields zero. A bad
                       destination gives EFAULT.
    getuid       102   real uid
    getgid       104   real gid
    setuid       105   set user ID (see Credentials above)
    setgid       106   set group ID
    geteuid      107   effective uid
    getegid      108   effective gid
    setreuid     113   set real and effective uid
    setregid     114   set real and effective gid
    getgroups    115   read supplementary groups
    setgroups    116   replace supplementary groups
    setresuid    117   set real, effective and saved uid
    getresuid    118   read real, effective and saved uid
    setresgid    119   set real, effective and saved gid
    getresgid    120   read real, effective and saved gid
    getppid      110   0 for init and for an orphan
    pause         34   until a handled signal: EINTR; a signal that
                       is dropped or stops the process leaves it
                       waiting (the call restarts)
    setpgid      109   the caller or a child that has not exec'd (else
                       ESRCH, EACCES) joins a process group of its
                       session that exists or is its own pid (else
                       EPERM); a session leader may not move (EPERM);
                       a negative group EINVAL
    getpgrp      111   the caller's process group (init's is 0 until
                       it calls setsid, as on Linux)
    setsid       112   a new session and process group named by the
                       caller's pid, no controlling terminal; EPERM
                       for a process group leader
    getpgid      121   pid 0 the caller's, else that group's (a
                       zombie's still); ESRCH
    getsid       124   the same for the session
    rt_sigsuspend 130  the mask for the wait, the old one restored
                       when the handler has run (its frame carries
                       it) and after; EINTR; a dropped signal leaves
                       it waiting
    sigaltstack  131   per thread; SS_DISABLE, or a stack of at least
                       MINSIGSTKSZ inside the user half (ENOMEM,
                       EFAULT); other flags EINVAL; EPERM while on it;
                       a fork keeps it, a thread or an exec does not
    prctl        157   task names, bounding set probes, dumpable
                       and no_new_privs (details above)
    arch_prctl   158   ARCH_SET_FS (below USER_TOP, else EPERM) and
                       ARCH_GET_FS; the GS codes are EINVAL
    gettid       186   the pid for a group's first thread; a thread
                       made by clone gets the next number from the
                       pids' counter; the pid again after an
                       execve, whichever thread called it
    tkill         200  a signal to one thread, by its id, which
                       takes it before the group's and is woken out
                       of a wait; 0 probes; SIGKILL is the group's
    futex         202  FUTEX_WAIT with a relative timeout (EAGAIN,
                       ETIMEDOUT, EINTR, EFAULT as on Linux),
                       FUTEX_WAKE, FUTEX_WAIT_BITSET, FUTEX_WAKE_BITSET,
                       FUTEX_REQUEUE and FUTEX_CMP_REQUEUE.
                       With FUTEX_PRIVATE_FLAG the key is the space and
                       virtual address. Without it shared file words use
                       object identity and byte offset. Other mappings
                       use private keys. Missing mappings during lookup
                       give EFAULT. WAIT compares under the queue lock.
                       A missing translation can be prepared after
                       unlock and retried.

                       WAIT_BITSET takes an absolute CLOCK_MONOTONIC
                       deadline, or CLOCK_REALTIME with the flag
                       FUTEX_CLOCK_REALTIME. NULL waits indefinitely.
                       A bad timeout pointer gives EFAULT. A negative
                       field or nanoseconds above 999999999 give EINVAL.
                       Both bitset operations reject a zero low word
                       of val3 with EINVAL before word access. A word
                       mismatch gives EAGAIN even at expiry. A match
                       at expiry gives ETIMEDOUT.

                       WAKE_BITSET selects waiters sharing any set bit
                       with its mask. WAIT and WAKE match all bits.
                       Moves preserve masks. Both wakes test the signed
                       32-bit count after a match, so even a count of
                       zero or less can wake one waiter.

                       CMP_REQUEUE compares the low 32 bits of val3
                       before the first batch. A mismatch gives EAGAIN
                       without wakes or moves. Batches of FUTEX_BATCH
                       can interleave with other calls. Requeue to an
                       alias of the same word counts remaining waiters
                       up to the move limit. A move can finish a marked
                       wait in place and count it. WAKE_OP and PI
                       operations give ENOSYS. Only WAIT_BITSET accepts
                       FUTEX_CLOCK_REALTIME here. Other supported
                       commands with that flag give ENOSYS.
    set_tid_address 218  the word is zeroed and futex-woken when the
                       thread leaves its group; a pointer that fails
                       the check is kept as NULL
    clock_nanosleep 230  REALTIME and MONOTONIC, relative or
                       TIMER_ABSTIME, as nanosleep, an absolute time
                       on the clock named; rem is not written
    tgkill        234  tkill with the group checked
    clock_gettime 228  MONOTONIC and BOOTTIME read the boot CPU's
                       tick count (TICK_MS resolution); REALTIME is
                       the CMOS clock's epoch at boot plus the same
                       ticks (time/INVARIANTS.md, "Wall clock");
                       others EINVAL.
    time         201   REALTIME seconds, also written as a 64-bit
                       word if tloc is non-NULL. EFAULT on a bad
                       destination.
    gettimeofday  96   REALTIME seconds and truncated microseconds
                       as two 64-bit words, then UTC timezone as
                       two zero 32-bit words. Either or both outputs
                       may be NULL. Returns zero or EFAULT at the
                       first bad copy. A timezone fault leaves a
                       completed timeval in place.
    sched_getaffinity 204  the online CPUs (0 to the count online,
                       at most MAX_CPUS) for the caller (pid 0) or
                       any live thread by its id; nothing pins a user
                       thread, so every thread's mask is the same.
                       The raw call answers the bytes written: len
                       (an unsigned int) cut to CPUMASK_LEN, 32, the
                       reference kernel's cpumask_size() (its NR_CPUS
                       is 256), the bytes past the CPUs zero; EINVAL
                       for len too short for the online CPUs or not a
                       multiple of 8, ESRCH for a pid (a pid_t) that
                       names no live thread, then EFAULT, in Linux's
                       order. Linux checks len against the possible
                       CPUs, this kernel against the online ones: the
                       same under the harness (-smp 4).
                       sched_setaffinity (203) stays ENOSYS: there is
                       nothing to pin to yet
    exit_group   231
    set_robust_list 273  accepted and kept nowhere (no futexes)
    prlimit64    302   pid 0 or the caller's; RLIMIT_STACK is the
                       8 MiB exec stack, RLIMIT_NOFILE the descriptor
                       table's size (FD_MAX, 1024), soft and hard
                       alike (the differential test compares the
                       soft limit), the rest
                       infinite; a new limit is accepted and not
                       enforced
    getrandom    318   flags first: GRND_NONBLOCK, GRND_RANDOM,
                       GRND_INSECURE and their pairs but RANDOM
                       with INSECURE are taken, the register's
                       upper 32 bits ignored (an unsigned int);
                       any other is EINVAL before the buffer is
                       looked at, as on the reference kernel. Then
                       the range (EFAULT), then any length in
                       chunks of SYS_WRITE_MAX, each one request
                       of the kernel's ChaCha20 generator under
                       fast key erasure, keyed from RDSEED at boot
                       and every RANDOM_RESEED_REQUESTS requests
                       (random/INVARIANTS.md). Seeded before any
                       user program, so no flag waits and none is
                       EAGAIN: the reference kernel's answers once
                       its pool is ready. Divergence: on a CPU with
                       neither RDSEED nor RDRAND the key is seeded
                       from the time stamp counter, the boot prints
                       a warning, and the answers are the same,
                       where the reference kernel would wait for
                       its pool (GRND_NONBLOCK: EAGAIN); the
                       dispatcher's arm reads no kernel state, and
                       a wait here could never end, there being no
                       other source. Not under the gate's QEMU
                       (-cpu max: RDSEED on both kernels)
    socket       41    AF_INET, SOCK_STREAM, protocol 0 or
                       IPPROTO_TCP, or SOCK_DGRAM, protocol 0 or
                       IPPROTO_UDP (n2c), with SOCK_NONBLOCK and
                       SOCK_CLOEXEC: a descriptor whose calls are
                       requests to the network daemon behind
                       /dev/netsock (files/sock_glue.c; doc/
                       netsock.md; PLAN.md, n2b); the kernel has no
                       protocol. A type bit unknown EINVAL; any
                       other family EAFNOSUPPORT (AF_INET6,
                       AF_NETLINK), another type
                       ESOCKTNOSUPPORT (raw; datagrams with a 1.0
                       daemon),
                       another protocol EPROTONOSUPPORT (MPTCP):
                       the reference kernel's answers when it lacks
                       the thing. With no daemon, one that has not
                       answered INIT, or from the daemon's own
                       process: EAFNOSUPPORT. ENFILE with 1024
                       sockets. On a stream, read, readv, write
                       and writev are RECV and SEND (a read takes at
                       most 2048 bytes a call, a write goes in
                       pieces of 2040). A read drains its reply
                       across chunks and iovecs even if POLLIN
                       clears. A TCP payload fault gives EFAULT
                       even after a full chunk or iovec was copied.
                       The whole reply remains readable (POLLIN).
                       The next read, readv, recvfrom or recvmsg
                       takes its prefix before newer data. MSG_PEEK
                       leaves it queued. The unit here is one reply,
                       which may differ from a Linux TCP segment.
                       One reader at a time takes a reply. Blocking
                       readers wait for their turn or for socket
                       readiness. A signal can interrupt either
                       sleep. fcntl and FIONBIO set O_NONBLOCK.
                       poll, select and epoll read the readiness
                       (before a connect, POLLOUT|POLLHUP as on Linux).
                       fstat S_IFSOCK 0777. lseek ESPIPE. EPIPE with
                       SIGPIPE; dup, fork and close-on-exec as any
                       file; the last close tells the daemon. After
                       the daemon's exit: ECONNRESET (ENOTCONN on a
                       socket never connected), POLLIN|POLLOUT|
                       POLLERR|POLLHUP, close 0. A reply the daemon
                       gets wrong is EIO.
                       IPv4 UDP (wire 1.2, doc/netsock.md section 10,
                       user/t_udp.c): sendto, sendmsg, write and
                       writev send one datagram up to 65507 bytes,
                       EMSGSIZE beyond. A late copy fault returns
                       EFAULT without sending a prefix. recvfrom,
                       recvmsg, read and readv consume one datagram,
                       cut to the combined buffer space, discarding
                       the rest (MSG_TRUNC in recvmsg's output).
                       A large transfer can fail with ENOMEM for
                       staging frames. With a 1.1 daemon the send
                       limit is 2024 and a receive copies at most
                       2048 bytes. Poll and waits use the socket's
                       readiness from creation. listen, accept
                       and accept4 on these sockets are EOPNOTSUPP
                       until n2e.
                       AF_UNIX (n2f.3; files/unix_glue.c over the
                       emitted files/unixname.c; measured, user/
                       t_unixname.c): SOCK_STREAM, SOCK_SEQPACKET
                       and SOCK_DGRAM (SOCK_RAW is taken as
                       SOCK_DGRAM), protocol 0 or 1; a type of 11
                       or more EINVAL, another type
                       ESOCKTNOSUPPORT, another protocol
                       EPROTONOSUPPORT: a local socket not yet
                       connected, in the kernel, no daemon.
                       Before connection a stream read gives
                       EINVAL, a seqpacket read ENOTCONN and
                       either polls POLLOUT|POLLHUP. A datagram
                       socket can receive as soon as it binds.
                       A send with no destination or peer gives
                       ENOTCONN. All three types support abstract
                       and filesystem names.
    connect      42    the socket looked up (EBADF, ENOTSOCK), the
                       address copied in: addrlen bytes, as bind's
                       (negative or over 128 EINVAL; a fault
                       EFAULT), but for an addrlen of exactly 16,
                       a struct sockaddr_in's, which an arm of its
                       own copies whole, NULL EFAULT (n2f.2: the
                       two arms; before it 16 bytes were checked
                       whatever addrlen said). Then the family.
                       For AF_UNIX datagrams, AF_UNSPEC with
                       at least two bytes disconnects the caller,
                       even on a socketpair. It succeeds with no
                       peer too. Then getpeername and sends with
                       no destination give ENOTCONN. Streams and
                       seqpackets reject AF_UNSPEC with EINVAL.
                       Leaving a datagram peer by AF_UNSPEC or
                       connecting elsewhere drops unread incoming
                       messages and their SCM_RIGHTS. Connecting
                       to the same peer or disconnecting with no
                       peer preserves the queue. If any messages
                       were dropped and the old peer still points
                       back, it gets POLLERR and ECONNRESET once
                       through SO_ERROR or recv. It can still send
                       after the caller disconnects. A send racing
                       the change may be dropped or remain queued
                       because the pipe drain runs after the name
                       lock is released.
                       Otherwise AF_UNIX needs 3 through 110 bytes
                       of the right family, else EINVAL. Paths
                       follow links. Missing names give ENOENT,
                       and connect and datagram send by path
                       require write access (EACCES) before
                       checking type or liveness. A live path
                       of another type gives EPROTOTYPE,
                       stale nodes ECONNREFUSED. Abstract names
                       are separate by type. A datagram connect
                       remembers the peer without a handshake.
                       A connect or send to a datagram socket
                       connected to someone else gives EPERM,
                       including a bound end of a socketpair.
                       A stream or seqpacket needs a listener
                       (ECONNREFUSED), then a listening caller
                       gets EINVAL and a connected one EISCONN.
                       The caller can write immediately,
                       before the listener accepts. At a listener
                       whose backlog is full a non-blocking socket
                       answers EAGAIN and another sleeps until an
                       accept makes room (a signal ends the
                       sleep; the listener's close ECONNREFUSED).
                       Two threads binding, listening or
                       connecting one socket at one moment: the
                       second is refused (EINVAL; a connect
                       EALREADY), where Linux has it wait.
                       AF_INET: a struct sockaddr_in;
                       EINVAL for addrlen under 16, EAFNOSUPPORT for
                       another family (AF_UNSPEC too: no
                       disconnect), then the daemon's answer. On a
                       datagram socket the peer is set at once (0
                       or the refusal) and AF_UNSPEC with any
                       length of two bytes or more forgets it, as
                       Linux
                       Non-blocking: EINPROGRESS, then POLLOUT and
                       SO_ERROR. Blocking: a sleep until the
                       readiness shows the outcome, then 0 or the
                       error; a signal in that sleep is EINTR and
                       the connect goes on
    mount        165   the filesystem type "fuse" or "fuse.NAME"
                       over a /dev/fuse descriptor (files/
                       mountcall.c, files/fuse_mount.c; PLAN.md,
                       u1d), "proc" (see /proc above) and "tmpfs",
                       requiring root. As the
                       reference kernel orders it, measured
                       (user/t_fusemount.c): the type, the source
                       and the data copied (EFAULT; each may be
                       NULL), the target walked (ENOENT, ENOTDIR,
                       ...), the flags, the type (NULL or "fuse."
                       EINVAL, any other ENODEV), the data string
                       (files/fuse_opts.lean: fd=, rootmode=
                       (octal), user_id=, group_id=, max_read=,
                       default_permissions, allow_other, subtype=,
                       source=, the superblock's flag words; an
                       empty option or key skipped; a number as
                       kstrtouint reads it, base 0; anything else,
                       or one of the four missing, EINVAL), the
                       descriptor (not open, not /dev/fuse, O_PATH:
                       EINVAL, never EBADF), ENOTCONN for one
                       mounted before whose connection has ended
                       (an unmount or a refusal ends it), then
                       ENOTDIR for a target or a rootmode that is no
                       directory, the connection ended with it.
                       Then 0, at once: INIT (protocol 7.31,
                       max_readahead 4096, no flag) is queued for
                       the daemon, and every operation on the mount
                       waits for its answer, as on the reference
                       kernel (PLAN.md, u1e; files/fuse_vnops.c).
                       Existing regular files allow O_WRONLY and
                       O_RDWR unless MS_RDONLY. On a writable mount
                       truncate, ftruncate, chmod, chown and
                       utimensat use SETATTR, as do fchmod, fchown
                       and the *at forms (t_fusesetattr). O_TRUNC
                       sends SETATTR size zero before OPEN (Linux
                       sends OPEN first, so a refused OPEN here may
                       have already truncated the file). ftruncate
                       sends FATTR_FH with the open handle; path
                       SETATTR and O_TRUNC omit it. The daemon
                       maintains ctime and the mtime of a
                       truncation. NOW includes the time and its
                       NOW bit. A chown of a non-directory asks
                       GETATTR first to clear set-id bits by mode
                       where needed. Unless MS_RDONLY, the daemon
                       also handles name changes
                       (user/t_fusedir.c): O_CREAT of a missing file
                       sends MKNOD with S_IFREG, then OPEN (retrying
                       LOOKUP once on EEXIST without O_EXCL); MKNOD
                       and MKDIR get the masked mode and zero umask.
                       MKNOD also makes sockets and named pipes.
                       Neither sends OPEN. FIFO ends share a kernel
                       pipe. Socket opens require O_PATH or fail
                       with ENXIO.
                       LINK names the old node in the new directory;
                       SYMLINK sends the name then target, both NUL
                       terminated (ENAMETOOLONG beyond FUSE_ARG_MAX);
                       UNLINK, RMDIR, RENAME and RENAME2 require
                       empty replies. Open files survive unlink
                       and replacement. With flags zero, rename
                       sends RENAME (12). RENAME_NOREPLACE sends
                       RENAME2 (45) for a missing target. ENOSYS
                       on RENAME2 gives EINVAL. A moved directory
                       keeps its new parent for "..". getcwd uses
                       READDIR and needs stable inode numbers and
                       increasing cookies across directory opens.
                       MS_RDONLY refuses changes with EROFS.
                       Names and stat results are uncached.
                       Each ordinary component needs a LOOKUP,
                       each stat a GETATTR (all attributes from
                       the daemon, the root's too), an open OPEN or
                       OPENDIR, a getdents64 READDIR (including
                       "." and ".." only if the daemon supplies
                       them). Buffered reads, mmap and exec share
                       cached pages. A miss asks for 4096 bytes.
                       FOPEN_KEEP_CACHE (2) preserves pages on
                       reopen. Without it even a direct open
                       invalidates clean pages. FOPEN_DIRECT_IO (1)
                       bypasses the cache for read and write.
                       Direct reads use 256-byte chunks within
                       max_read (4096 to 32768, default 32768).
                       A direct private mmap invalidates the
                       cache and faults through the open handle.
                       Writes are synchronous. Acknowledged bytes
                       invalidate clean pages or update dirty
                       pages in place. Each write,
                       pwrite64 or writev element sends up to
                       32768 bytes per WRITE, further limited by
                       INIT's max_write (zero means 4096). A short
                       reply stops the call. O_APPEND uses GETATTR
                       per batch, including for pwrite64.
                       Appends serialize per node and batch.
                       Last put sends FLUSH before RELEASE for a
                       regular file (FLUSH errors ignored, ENOSYS
                       suppresses later FLUSH on that mount). An
                       open gets one RELEASE, also when its closer
                       is killed while the daemon holds it. A
                       directory gets RELEASEDIR, a link's target
                       READLINK; FORGET when a vnode nothing holds
                       makes room; a statfs STATFS (statfs, below);
                       DESTROY at the unmount (umount2, below); no
                       POLL or INTERRUPT is sent. Errors: the
                       daemon's own; EIO for a reply the kernel
                       refuses (of another length than its
                       structure's, a child with the root's node
                       id, a mode with no file type, a size past
                       INT64_MAX, a node that changed its type, a
                       directory record with no name, a name over
                       NAME_MAX or with a '/' or a NUL, cut short,
                       or with bytes left over, a READ or WRITE
                       reporting more than asked); ENOTCONN once
                       the daemon's descriptor is closed, for a
                       call waiting and for every
                       later one (the reference kernel: ECONNABORTED
                       for a request the daemon had read);
                       ECONNREFUSED after an INIT answered with an
                       error, another major, a minor under 23 or
                       not 64 bytes (the reference kernel takes
                       older minors and shorter answers); ENFILE
                       with FUSE_NODES_MAX (1024) non-root vnodes
                       held; EROFS for a write open or O_TRUNC on
                       MS_RDONLY; EACCES for an
                       open of a device node and for an exec of a
                       file of the mount. A thread killed while it
                       waits for the daemon leaves at once (the
                       reference kernel's stays until the answer or
                       the connection's end); a caught signal does
                       not end a wait. Differences besides, each a
                       refusal: a reply's records after a
                       malformed one (the reference kernel stops
                       its walk at a record cut short and answers
                       the end of the directory; here EIO); an
                       empty symbolic link (ENOENT for the link
                       itself; there the directory it is in); the
                       flags that remount, bind, move or change
                       propagation EINVAL; a data string over
                       SCRATCH_LEN - 1 bytes EINVAL and a source
                       over EXEC_STR_MAX - 1 ENAMETOOLONG (Linux
                       takes a page); a connection mounted and live
                       EINVAL (Linux mounts its filesystem again); a
                       target that is a mount's root or covered
                       EBUSY (Linux stacks); a rootmode that is no
                       directory over a target that is none ENOTDIR
                       (Linux mounts a file over a file). Any other
                       type ENODEV (Linux knows others). For
                       "tmpfs" (PLAN.md, w2g; files/tmpfs_opts.lean;
                       measured by user/t_tmpmount.c): after the target,
                       the flags and the type, the data string (NULL is
                       the empty one): size= (memparse's number: base 0
                       digits, a K M G T P E suffix of either case, then
                       a '%' of memory's pages; rounded up to a page),
                       nr_blocks= (pages), nr_inodes= (nodes, the root
                       one of them), each 0 for no limit, the last of
                       size= and nr_blocks= kept; mode= (octal, its low
                       12 bits), uid= and gid= (kstrtouint, base 0;
                       4294967295 refused) for the root; huge= (never,
                       always, within_size, advise), inode32, inode64
                       and noswap taken and ignored; source= once; the
                       superblock's flag words taken with any value: ro
                       (rw after it undoes it, not MS_RDONLY), sync
                       and async, mand and nomand kept, the last of
                       each pair, over MS_SYNCHRONOUS and MS_MANDLOCK
                       (statfs's ST_RDONLY, ST_SYNCHRONOUS,
                       ST_MANDLOCK), the others ignored; a
                       comma before a digit part of the option before
                       it; an empty option skipped, an empty key
                       refused; anything else EINVAL. Then ENOTDIR for a
                       target that is no directory, then the mount: the
                       limits not given half of memory's frames (pages
                       and nodes), the root 1777 and uid 0's. A full
                       mount's write ENOSPC (a write cut short answers
                       what it took), a create or mkdir past nr_inodes
                       ENOSPC (a name that is there is still answered:
                       EEXIST, or the file for O_CREAT); statfs and
                       umount2 below. A read-only mount (MS_RDONLY or
                       ro; x-tmpfs-rdonly): every writing call EROFS
                       where the reference kernel answers it, after
                       EEXIST, EISDIR, a path's dots (EINVAL, EBUSY) and
                       a missing parent's ENOENT, and before a missing
                       name's ENOENT for unlink and rmdir (an O_CREAT
                       open, through a dangling link too, mkdir, link
                       and symlink of a missing name EROFS, a link's
                       before EXDEV and EPERM; chmod,
                       chown, utimensat, truncate, a writing or
                       truncating open, access W_OK); reads, stat,
                       readdir and statfs as before. A fresh mount holds
                       only its root; a filled one is made read-only
                       by a remount. mount(2) with MS_REMOUNT (PEB-
                       1109): the target walked first (ENOENT for a
                       missing one), then the mount it names — EINVAL
                       for no mount's root and for any mount but a
                       tmpfs's; the type string is ignored, as the
                       reference kernel ignores it (measured), and so
                       are MS_BIND and MS_MOVE beside it (measured).
                       The data is read as at a mount's: size= and
                       nr_inodes= taken, an option not given keeping
                       the mount's limit; uid=,
                       gid= and mode= parsed and not applied
                       (measured); MS_RDONLY beside the data's ro and
                       rw, rw in the data not undoing MS_RDONLY.
                       On tmpfs a file read, getdents64, readlink
                       and following a link update atime according
                       to the mount flags (PEB-1237). MS_NOATIME
                       suppresses updates and MS_NODIRATIME does
                       so for directories. MS_STRICTATIME overrides
                       MS_NOATIME and updates even a fresh atime.
                       Read-only mounts suppress all such updates.
                       O_NOATIME suppresses updates on read,
                       pread64, readv and getdents64. A zero-byte
                       read or pread64 counts even at EOF or with
                       a null buffer. Empty readv elements do
                       not count. A zero-byte directory read
                       returns EISDIR.
                       The default MS_RELATIME updates atime when
                       at least a day old or no later than mtime
                       or ctime. A remount with none of these four
                       atime flags keeps the policy. MS_RELATIME
                       explicitly restores the default. statfs
                       reports strict with both ST_NOATIME and
                       ST_RELATIME clear (user/t_tmpmount.c).
                       A remount may lower size=, nr_blocks= or
                       nr_inodes= to the amount charged, including
                       equality. Below that amount it answers EINVAL.
                       Zero removes a limit. Adding a finite limit
                       over none answers EINVAL for either. A mixed
                       refusal leaves both limits and flags unchanged
                       (measured, user/t_tmpmount.c, PEB-1196).
                       statfs counts reserved pages as used, including
                       room held by a resize. Its free counts can
                       reflect different instants and are capped at
                       their totals. A shrink can encounter an
                       in-flight charge even if it is later refunded.
                       One difference is a spurious ENOSPC during
                       a concurrent shrink of the page limit.
                       After TMPFS_RESIZE_TRIES failed reservation
                       swaps with enough room still observed, the
                       remount takes all remaining room and returns
                       the balance by addition. Writers can see zero
                       in between, even if the shrink fails or would
                       leave space. A read-only remount answers EBUSY
                       while a file of the mount is open for writing.
                       A reader or open directory does not prevent a
                       remount. Once it has answered 0, no file is open
                       for writing and none can be opened until a
                       remount back, and no changing call that starts
                       after the return succeeds — a changing call by
                       path that had already read the read-only word
                       may still complete (the reference kernel waits
                       the in-flight changes out; files/INVARIANTS.md,
                       "A tmpfs's remount", PEB-1195). Back to
                       read-write answers 0. Between a read-only
                       remount's provisional seal and its rollback
                       on EBUSY or EINVAL, a racing change or writing
                       open can see EROFS even though the mount ends
                       up writable (files/INVARIANTS.md, "A tmpfs's
                       remount"). Differences, each a refusal or
                       an omission: a size, nr_blocks
                       or nr_inodes past 2^52, or a percentage past
                       2^20, EINVAL (the reference kernel keeps it
                       modulo 2^64); a FUSE mount's remount EINVAL (the
                       reference kernel reconfigures it); and as for
                       "fuse", MS_REMOUNT
                       EINVAL, a data string over SCRATCH_LEN - 1 bytes
                       EINVAL and a target that is a mount's root or
                       covered EBUSY
    umount2      166   a flag but MNT_FORCE, MNT_DETACH, MNT_EXPIRE
                       and UMOUNT_NOFOLLOW EINVAL first; the target
                       walked; EINVAL for no mount's root and for the
                       root; EBUSY while a file, a context's cwd or
                       root, a walk, or a running program's address
                       space (`mm->exe`, `[PEB-1121]`) holds a vnode
                       of the mount (a tmpfs's: by a count of the
                       nodes held from outside, PLAN.md, x-tmpfs-busy;
                       judged with every kind of hold, a running
                       program, a descriptor in flight on an AF_UNIX
                       socket and a walk parked in a FUSE daemon among
                       them, user/t_tmpmount.c and user/t_execimg.c);
                       then DESTROY, when INIT was answered, waited
                       for until the daemon answers (anything: an
                       error or a body is ignored), closes its
                       descriptor, or the caller is killed (the
                       mount is gone from the namespace meanwhile);
                       then 0, the connection aborted (its daemon's
                       reads ENODEV). The reference kernel sends
                       DESTROY for fuseblk only, so its daemon sees
                       none and its umount2 never waits (measured,
                       u1e2). MNT_FORCE aborts the
                       connection before the check, as Linux's
                       umount_begin does; MNT_EXPIRE EINVAL with
                       either other, EBUSY when held, else EAGAIN
                       on marking an idle mount and an unmount on
                       the next call if unused. Walking into it
                       clears the mark, even for stat of its root
                       or a lookup that later fails. umount2's own
                       lookup preserves it (t_tmpmount, t_fusemount,
                       t_fusehello). MNT_DETACH unmounts what nothing
                       holds,
                       and is EBUSY where Linux would detach a held
                       mount lazily (u1h). A tmpfs (w2g): EBUSY
                       while a file (an unlinked one too), a cwd, a
                       mount on a directory of it or a walk holds a
                       node of it; then 0, every node and page of it
                       freed; MNT_EXPIRE as for FUSE, MNT_FORCE an
                       unmount
    rename        82   renameat with both dirfds AT_FDCWD
    renameat     264   renameat2 with flags 0
    renameat2    316   move a name in one tmpfs name-lock section
                       or one FUSE rename request after lookup
                       (user/t_fusedir.c). RENAME_NOREPLACE (1)
                       refuses an existing target with EEXIST, even
                       the same inode. With flags 0 two names of one
                       node succeed unchanged. RENAME_EXCHANGE and
                       RENAME_WHITEOUT return EINVAL here (both work
                       on Linux tmpfs), as do other unsupported flags,
                       before the path copies. Both parents walked
                       from their dirfds as for mkdirat. EXDEV across
                       mounts, then EBUSY for a final dot, dot-dot
                       or root (EEXIST for such a destination with
                       NOREPLACE), then EROFS on a read-only mount
                       or filesystem without rename, before either
                       final lookup. Final symlinks never followed.
                       Missing source ENOENT, slash on either path
                       with a non-directory source ENOTDIR. A move
                       below oneself EINVAL, over an ancestor or a
                       non-empty directory ENOTEMPTY, file over
                       directory EISDIR, directory over file ENOTDIR,
                       mount point EBUSY (user/t_tmprename.c)
    unlink        87   see unlinkat, with AT_FDCWD and no flag
    mkdir         83   see mkdirat, with AT_FDCWD
    mkdirat      258   a new directory on tmpfs, mode masked by umask;
                       caller's setuid/setgid bits dropped, sticky
                       kept; a setgid parent supplies its group and
                       the child's setgid bit (regular files made
                       under it inherit the group too).
                       EEXIST for an existing name (including ".",
                       ".." and "/"), ENOENT for an empty path or a
                       missing parent, ENOTDIR for a file as parent;
                       trailing slashes accepted. Relative paths
                       use dirfd (EBADF for a bad descriptor),
                       absolute paths ignore it. EROFS for a new
                       name on the initramfs
    rmdir         84   an empty tmpfs directory's name removed;
                       ENOTEMPTY while it has entries, ENOTDIR for
                       a file, ENOENT for a missing name or empty
                       path; "." EINVAL, ".." ENOTEMPTY, "/" and a
                       mount point EBUSY. A removed directory held
                       by cwd or a dirfd has nlink 0, an empty
                       listing, and takes no new names (ENOENT);
                       ".." still names its parent, even after that
                       parent is removed, until the last reference
                       releases it. The initramfs is read-only
    unlinkat     263   a name that is not a directory's, out of its
                       directory; the file lives while a descriptor
                       names it and its memory goes back at the
                       last close. As Linux, measured on its tmpfs
                       (user/t_tmpfs.c): a missing name ENOENT; a
                       directory, a path of slashes, and a last
                       name "." or ".." EISDIR; a file's name
                       before a slash ENOTDIR; a flag but
                       AT_REMOVEDIR EINVAL. AT_REMOVEDIR is rmdir,
                       relative to dirfd as mkdirat is. On the initramfs
                       EROFS, after the answers above, where
                       Linux's read-only answer comes before the
                       name is looked up
    link          86   see linkat, with AT_FDCWD and no flag
    linkat       265   one more name for a node (PLAN.md, w2f), as
                       Linux's do_linkat orders it, measured on its
                       tmpfs (user/t_tmplink.c): a flag but
                       AT_SYMLINK_FOLLOW and AT_EMPTY_PATH EINVAL
                       before the paths; the old path's walk (its
                       last link followed only with
                       AT_SYMLINK_FOLLOW, else the link itself is
                       named; with AT_EMPTY_PATH and an empty path
                       the file olddirfd names, as root may: EBADF,
                       EXDEV for a pipe's); the new name's: a
                       missing parent ENOENT, a file ENOTDIR, an
                       existing name, ".", ".." or "/" EEXIST, a
                       missing name before a slash ENOENT, then
                       EROFS on the initramfs; two mounts EXDEV;
                       a directory EPERM; a node with no name
                       ENOENT (an unlinked open file's), a removed
                       directory ENOENT, nr_inodes ENOSPC: a name
                       past a node's first is charged one node, as
                       Linux's shmem_link charges it, and an unlink
                       of a name that is not the last gives it
                       back. The node's ctime and the directory's
                       mtime and ctime move. Differences: the paths
                       are copied before either is read, so a bad
                       new pointer is EFAULT where Linux answers
                       the old path's walk first; a path of 256
                       bytes or more ENAMETOOLONG (PATH_MAX_KERNEL;
                       Linux's is 4096); at a full nr_inodes limit
                       the name charge runs before the insert, so
                       linking an unlinked node (nlink 0, via
                       AT_EMPTY_PATH) to a free name answers ENOSPC
                       where Linux answers ENOENT (EEXIST for an
                       existing name still precedes ENOSPC; pinned
                       as a "d: " line in user/t_tmplink.c)
    symlink       88   see symlinkat, with AT_FDCWD
    symlinkat    266   a new symbolic link (w2f): its text, the
                       target's bytes, never read as a path here
                       (an empty one ENOENT, as Linux's getname);
                       the new name's answers as linkat's, EROFS
                       on the initramfs; nr_inodes ENOSPC. The link
                       has mode 0777 whatever the umask, nlink 1,
                       st_size its text's length, st_blocks 8 for
                       a text of 128 bytes or more and 0 below.
                       A long text takes one page of size= until
                       the node is freed (ENOSPC if full). The
                       directory's mtime and ctime move. Following
                       the link and reading it with readlink both
                       use the mount's atime policy. O_CREAT through
                       a dangling link makes its target (openat).
                       PEB-1106 items 3 and 4 remain deferred.
                       The proved copy bounds limit paths and
                       link texts to 255 bytes (Linux allows 4095).
                       The dispatcher copies the first string via
                       vfs_path2_in and the second via vfs_path_in
                       (exec_path) before processing either, so
                       a fault on the second can precede an error
                       on the first (see linkat).
    socketpair   53    AF_UNIX only (any other family
                       EAFNOSUPPORT), SOCK_STREAM, SOCK_SEQPACKET,
                       SOCK_DGRAM (and SOCK_RAW, a datagram socket,
                       as Linux has it), protocol 0 or 1, with
                       SOCK_NONBLOCK and SOCK_CLOEXEC; Linux's
                       errors in its order (EINVAL for a flag or a
                       type past SOCK_MAX, EPROTONOSUPPORT,
                       ESOCKTNOSUPPORT); a faulting sv leaves no
                       descriptor (pipe2's two halves). A pair's
                       directions are pipes (files/unix_glue.c over
                       the emitted files/pipe.c): a stream direction
                       holds PIPE_SIZE (4096) bytes where Linux's
                       holds its SO_SNDBUF; a write of at most
                       PIPE_BUF waits for room for all of it, so a
                       non-blocking one is EAGAIN where Linux
                       writes a part; a datagram or seqpacket
                       direction holds 512 messages of at most 2048
                       bytes (EMSGSIZE beyond; Linux's limit is its
                       SO_SNDBUF). read, write, readv, writev, poll,
                       epoll, fcntl, fstat (S_IFSOCK), close as on
                       Linux for a pair (user/t_unix.c compares
                       them): end of file, ECONNRESET once after a
                       peer that closed with bytes unread, EPIPE
                       (SIGPIPE for a stream), ECONNREFUSED then
                       ENOTCONN for a datagram socket whose peer is
                       gone, POLLRDHUP and POLLHUP. Differences: a
                       write(2) of no bytes sends no empty
                       datagram (the file layer calls no file for
                       none; send and sendmsg do send it); a writer
                       blocked for room when its peer closes, and a
                       reader blocked when its own socket is shut
                       down for reading by another thread, are not
                       woken by that (the writer goes on when the
                       closing peer's drain makes room, and its
                       bytes are dropped)
    shutdown     48    SHUT_RD, SHUT_WR, SHUT_RDWR (other EINVAL);
                       ENOTSOCK for a file that is no socket. After
                       SHUT_RD bytes already queued are still read,
                       then 0, as Linux
    sendto       44    write and read with flags: MSG_DONTWAIT and
    recvfrom     45    MSG_NOSIGNAL are honoured. On UDP recvfrom
                       and recvmsg, MSG_PEEK leaves the whole datagram
                       queued and MSG_TRUNC returns its full length
                       even with zero room. They combine. A short
                       buffer sets MSG_TRUNC in msg_flags regardless
                       of the input flags. TCP MSG_PEEK with netd
                       1.3 copies the prefix without consuming it.
                       An empty stream with MSG_DONTWAIT gives
                       EAGAIN, EOF gives 0. Older daemons and local
                       sockets give EOPNOTSUPP for peek. Both TCP
                       and local sockets ignore input MSG_TRUNC.
                       MSG_OOB gives EOPNOTSUPP. Other
                       flags are ignored. The address (n2c, user/
                       t_udp.c compares the AF_INET lines): sendto's
                       is copied in after the socket is looked up,
                       its length an int (negative or over 128
                       EINVAL, a fault EFAULT); a datagram socket
                       sends to it (EINVAL under 16 bytes,
                       EAFNOSUPPORT for a family not AF_INET,
                       AF_UNSPEC taken as AF_INET, as Linux's UDP),
                       a TCP socket ignores it, a local stream one
                       answers EISCONN, a seqpacket one ignores it
                       and a local datagram uses the supplied
                       address or its connected peer. A closed
                       peer gives ECONNREFUSED. recvfrom reports
                       the sender address saved at send time,
                       zero bytes for an unnamed sender. The
                       length is read (EFAULT, negative EINVAL),
                       the source cut to it copied out and its
                       whole length written back, an error there
                       the call's in place of the count with the
                       datagram gone, as Linux; a source with none
                       (e.g. a TCP socket) writes length 0
    sendmsg      46    one message of the iovecs (at most
    recvmsg      47    WRITEV_IOV_MAX, 16; Linux 1024) and control
                       of at most SOCK_CTL_MAX (2048) bytes (ENOBUFS
                       beyond). SCM_RIGHTS: up to 253 descriptors a
                       message (EINVAL for more, EBADF for one not
                       open), each received as a new descriptor,
                       close-on-exec with MSG_CMSG_CLOEXEC; a
                       control buffer too short takes what fits,
                       the rest are released and MSG_CTRUNC is set;
                       a read or a recvmsg with no control buffer
                       releases them all; MSG_TRUNC for a record
                       longer than the buffers. A message never
                       received releases its files when its
                       receiver closes. On a stream the files
                       arrive with the first byte sent with them
                       and a read stops at the end of those bytes,
                       as Linux; with several threads sending or
                       receiving on one end at once a file may
                       arrive a read early or late. Differences: a
                       descriptor that is itself a local socket is
                       refused, ETOOMANYREFS (Linux passes it and
                       collects cycles; here no socket travels in a
                       socket, so there is no cycle to collect:
                       files/INVARIANTS.md); SCM_CREDENTIALS is
                       accepted and not delivered, SO_PASSCRED is
                       stored and has no effect; a sendmsg that
                       wrote its bytes and whose wait to queue the
                       files a signal ended returns the count with
                       the files dropped. msg_name (n2c): sendmsg's
                       as sendto's address (a length over 128 is
                       cut to 128, as Linux's copy_msghdr; negative
                       EINVAL); recvmsg's as recvfrom's, the
                       msghdr's msg_namelen the source's whole
                       length (unchanged with no msg_name)
    getsockopt   55    SOL_SOCKET (another level EOPNOTSUPP): SO_TYPE,
    setsockopt   54    SO_ERROR (read and cleared), SO_DOMAIN,
                       SO_PROTOCOL, SO_ACCEPTCONN (0), SO_PEERCRED
                       (maker's pid, euid and egid), SO_PASSCRED,
                       SO_SNDBUF and SO_RCVBUF (212992, Linux's
                       default, whatever was set: the bounds are
                       the pipes'); another option ENOPROTOOPT. The
                       value is cut to the caller's length and that
                       length written back. setsockopt takes
                       SO_PASSCRED, SO_SNDBUF and SO_RCVBUF (a value
                       shorter than an int EINVAL). An AF_INET
                       UDP socket stores IPPROTO_IP IP_RECVERR as a
                       boolean for glibc resolver compatibility. No
                       extended error queue is available. An AF_INET
                       socket accepts SOL_SOCKET options SO_TYPE,
                       SO_ERROR (read once, including after poll
                       for a nonblocking connect),
                       SO_REUSEADDR and SO_BROADCAST (set and read,
                       the daemon's), SO_BINDTODEVICE (set only,
                       name copied up to 15 bytes). "lo" selects
                       loopback, "eth0" the wire, "nebula1" the
                       overlay, "" clears the restriction. UDP sends
                       and receives use that NIC. Changing it drops
                       queued datagrams. Unknown or absent device
                       ENODEV, incompatible local address EADDRNOTAVAIL,
                       otherwise switching stacks after endpoint
                       creation EINVAL. With netd 1.3, SOL_SOCKET
                       also accepts SO_KEEPALIVE, SO_REUSEPORT,
                       SO_SNDBUF and SO_RCVBUF (cap at 212992,
                       double, floors 4608 send and 2304 receive),
                       SO_LINGER (two ints) and SO_RCVTIMEO and
                       SO_SNDTIMEO (16-byte timeval, invalid usec
                       EDOM). Zero disables the timeout. Read,
                       recv, write, send and connect wait for
                       readiness up to the corresponding timeout
                       rounded up to timer ticks. Expiry gives
                       EAGAIN or the partial count. Connect uses
                       the send timeout: its expiry is EINPROGRESS
                       (Linux's inet_stream_connect) and the
                       connect goes on.
                       IPPROTO_TCP on streams takes TCP_NODELAY,
                       TCP_KEEPIDLE and TCP_KEEPINTVL (1..32767
                       seconds), TCP_KEEPCNT (1..127). Out of
                       range or short input gives EINVAL. Other
                       options give ENOPROTOOPT.
    bind         49    the socket looked up (EBADF, ENOTSOCK), the
                       address copied in (its length an int:
                       negative or over 128 EINVAL; a fault EFAULT),
                       then the family: AF_INET (n2c) under 16
                       bytes EINVAL, a family not AF_INET
                       EAFNOSUPPORT (AF_UNSPEC with INADDR_ANY
                       taken as AF_INET, as Linux), then the
                       daemon's answer (EINVAL bound already,
                       EADDRINUSE, EADDRNOTAVAIL). Which network
                       the address names is netd's rule (doc/
                       netd.md). Decided difference (PEB-1113):
                       without SO_BINDTODEVICE a UDP bind to
                       INADDR_ANY with a nonzero port receives on
                       the overlay alone if up at bind, otherwise
                       on loopback alone (clearing SO_BINDTODEVICE
                       keeps that confinement). Linux accepts on
                       all interfaces. The unauthenticated eth0
                       must be named by address or device to expose
                       a service there. getsockname after bind says
                       0.0.0.0 and the requested port. A stream
                       bind to INADDR_ANY with a nonzero port and
                       no device still needs the overlay (otherwise
                       EADDRNOTAVAIL). One to
                       INADDR_ANY port 0 draws a port at the bind,
                       as Linux does (PEB-1113): getsockname says
                       the drawn port at once, two sockets bound so
                       draw different ports, and the drawn port is
                       the socket's source port. Differences: the
                       endpoint is the overlay's while Nebula is up,
                       so a datagram to the drawn port arrives
                       before the socket's first send only over the
                       overlay; with no overlay the port is drawn
                       and kept but nothing is received until the
                       first device binding, connect or send, where Linux
                       receives at any time (decided: route.go's
                       rule 3 serves nothing on the unauthenticated
                       underlay for a bind that names no address;
                       doc/netsock.md, 9). The overlay-at-bind path
                       is judged by netd's Go test (test/netd/run.sh,
                       outside the gate); the differential judge
                       (user/t_udp.c) runs netd with no device and no
                       Nebula, so it judges the no-overlay path.
                       AF_UNIX accepts a family and up to 108
                       name bytes. Wrong family, invalid length
                       or rebinding gives EINVAL. Family alone
                       autobinds a NUL and five hex digits
                       (ENOSPC after 64 collisions), succeeding
                       unchanged for an already named socket.
                       An initial NUL selects an abstract name.
                       All bytes count, separately by type.
                       Otherwise bind creates an S_IFSOCK node
                       on tmpfs or FUSE, mode 0777 masked by umask.
                       Existing names give EADDRINUSE, missing
                       parents ENOENT, a non-directory ENOTDIR
                       and a read-only mount EROFS. Directory
                       entries report DT_SOCK. Ordinary opens
                       give ENXIO. Rename preserves the binding,
                       unlink leaves existing connections intact
                       and close leaves a stale node until unlink.
                       The binding keeps the mount busy through
                       last close. At most UNIX_NAMES_MAX (64)
                       bindings, ENOMEM beyond.
    listen       50    the socket looked up (EBADF, ENOTSOCK), then
                       the family. AF_UNIX (n2f.3): a socket with
                       no name, or connected, EINVAL; a datagram
                       socket EOPNOTSUPP; else 0, and again to
                       change the backlog. backlog + 1
                       connections may wait to be accepted (0 and
                       a negative one as Linux: 1, and its
                       maximum), at most UNIX_BACKLOG_MAX (32)
                       where Linux's limit is somaxconn (4096).
                       shutdown(SHUT_RD) of a listener stops it:
                       connect ECONNREFUSED, accept EINVAL.
                       AF_INET: EOPNOTSUPP until n2e
    accept       43    the descriptor (EBADF), accept4's flags
    accept4      288   (SOCK_NONBLOCK and SOCK_CLOEXEC, which are
                       the new descriptor's; any other EINVAL), a
                       socket (ENOTSOCK), a descriptor reserved
                       (EMFILE), then the family. AF_UNIX (n2f.3):
                       a socket that does not listen EINVAL; the
                       connection that waited longest, or, with
                       none, EAGAIN on a non-blocking listener and
                       a sleep until a connect on another (a
                       signal ends it). Then, addr not NULL, the
                       peer's address as getpeername writes it
                       (an unnamed client: two bytes, the family)
                       through the length word; a fault there, or
                       a negative length, is the call's error and
                       the connection is closed, as Linux loses
                       it. The accepted socket's own name is its
                       listener's. A client that closed before the
                       accept is still accepted, with what it
                       wrote, then end of file; the listener's
                       close resets the clients still waiting
                       (ECONNRESET once, then end of file; EPIPE)
                       and leaves the accepted ones. AF_INET:
                       EOPNOTSUPP until n2e
    getsockname  51    the socket looked up, the family's name
    getpeername  52    (ENOTCONN for no peer), then the length word
                       read (EFAULT; negative EINVAL), the name cut
                       to it copied out and its whole length written
                       back, as Linux. AF_INET: 16 bytes, 0.0.0.0:0
                       for an unbound socket. AF_UNIX (n2f.3): a
                       struct sockaddr_un's first bytes, the
                       family and original bound name (including
                       a path's terminating NUL), two bytes
                       for a socket with no name (a pair's, a
                       client's); getsockopt's SO_ACCEPTCONN says
                       whether the socket listens and SO_PEERCRED
                       the pid, euid and egid of the connecting
                       caller or listener at listen time
    statfs       137   the path walked as stat's (EFAULT, ENOENT,
                       ENOTDIR, ...), its last link followed; then
                       the filesystem's struct statfs (120 bytes;
                       a fault on it EFAULT): f_frsize f_bsize's
                       where the filesystem gives none, f_flags
                       ST_VALID and the mount's flags, as the
                       reference kernel's (u1e2, measured). A FUSE
                       mount: STATFS of the path's node, its reply
                       of 80 bytes taken as numbers, f_type
                       FUSE_SUPER_MAGIC, fsid 0, f_flags the
                       mount(2) flags' (ST_NOSUID, ST_NODEV,
                       ST_MANDLOCK, ...,
                       ST_RELATIME unless MS_NOATIME or
                       MS_STRICTATIME); the daemon's error (ENOSYS
                       too) as it is; EIO for a reply of another
                       length; ENOTCONN once the daemon is gone
                       (the reference kernel: ECONNABORTED for a
                       request it had read). The initramfs, and
                       the device nodes in it: ramfs's answer
                       (RAMFS_MAGIC, f_bsize 4096, f_namelen 255,
                       no counts, fsid the mount's st_dev). A
                       difference: the reference kernel's
                       initramfs is a tmpfs (TMPFS_MAGIC and its
                       counts of blocks and inodes, fsid a
                       number of its own), which this kernel's
                       read-only archive is not. A tmpfs (w2c):
                       TMPFS_MAGIC, f_bsize 4096, f_blocks the
                       mount's limit and f_bfree and f_bavail what
                       is not charged, f_files the node limit and
                       f_ffree the nodes not made (the root is one
                       made), each 0 with no limit (size=0,
                       nr_inodes=0), f_namelen 255, fsid the mount's
                       st_dev, f_flags mount(2)'s as for FUSE with
                       the data's ro, sync and mand (the boot's /tmp
                       ST_RELATIME) (w2g, x-tmpfs-rdonly)
    fstatfs      138   statfs of a descriptor's file, an O_PATH one
                       too (EBADF for none); a pipe's pipefs's
                       (PIPEFS_MAGIC) and an eventfd's or an
                       epoll's anon_inodefs' (ANON_INODE_FS_MAGIC),
                       each f_bsize 4096, f_namelen 255, no counts,
                       as on the reference kernel, but fsid 0 (st_dev
                       is 0 for them here; Linux numbers its pseudo
                       filesystems)
    chmod         90   see fchmodat, with AT_FDCWD
    fchmod        91   the descriptor's file's permission bits
                       (07777 of mode; the type kept); EBADF for no
                       descriptor and an O_PATH one; EINVAL for a
                       pipe or a socket
    fchmodat     268   the path's last link followed (Linux's call
                       has no flags argument; musl's NOFOLLOW is its
                       own), the bits set and the ctime now; EROFS
                       on the initramfs, where the reference
                       kernel's root, a tmpfs, is writable (every
                       attribute call below likewise)
    chown         92   see fchownat, with AT_FDCWD and no flag
    fchown        93   as fchmod, the ids
    lchown        94   see fchownat, AT_SYMLINK_NOFOLLOW
    fchownat     260   uid and gid set, each (uint32_t)-1 kept; a
                       flag but AT_SYMLINK_NOFOLLOW and AT_EMPTY_PATH
                       EINVAL, after the path is copied in (Linux:
                       before); a non-directory loses S_ISUID, and
                       S_ISGID where the group may execute, whatever
                       the ids. See Credentials for restrictions.
    utimensat    280   the two timespecs, NULL or 32 bytes copied
                       first (EFAULT); both UTIME_OMIT 0 with
                       nothing done; NULL times or UTIME_NOW the
                       clock's now (CLOCK_REALTIME at tick
                       resolution T); a nanosecond word otherwise
                       10^9 or more EINVAL, after the path is
                       resolved, as Linux's; a NULL path the dirfd's
                       own file (any flag EINVAL; AT_FDCWD EFAULT);
                       a flag but AT_SYMLINK_NOFOLLOW and
                       AT_EMPTY_PATH EINVAL; the ctime now
    umask         95   the process's mask (its filesystem context's
                       word, 022 at boot, inherited by fork and kept
                       by exec) set to mask & 0777, the old one
                       answered; a create's mode is masked by it
    truncate      76   the path's last link followed; a negative
                       length EINVAL, a directory EISDIR, another
                       file that is not regular EINVAL; then as
                       ftruncate's
    ftruncate     77   a negative length EINVAL; EBADF for no
                       descriptor and an O_PATH one; EINVAL for a
                       file that is not regular or not open for
                       writing (so EINVAL on a FUSE read descriptor,
                       even on MS_RDONLY). On tmpfs the size is
                       set, the frames past it given back and the
                       bytes past it reading zeros after any
                       extension; mtime and ctime now even where
                       the size does not change, as measured; the
                       position kept. A size past
                       TMPFS_FILE_MAX (1 GB) EFBIG, where Linux's
                       tmpfs takes any size to 2^63 - 1
    pread64       17   n bytes at off, the range checked whole as
                       read's, the position neither read nor moved,
                       and no wait for another thread's read of the
                       same descriptor (its position lock is not
                       taken: files/calls.c); a negative off EINVAL,
                       no descriptor EBADF, a pipe or a socket
                       ESPIPE, not open for reading EBADF, a
                       directory EISDIR. Major 1 devices use their
                       own read. /dev/vda reads at off. Other
                       character devices give ESPIPE. FUSE
                       regular files send READ at off.
    pwrite64      18   as pread64, writing; an O_APPEND file at its
                       end, as Linux's
    fadvise64    221   Hints 0 through 5 succeed without changing
                       caching. EBADF for bad or O_PATH descriptors,
                       ESPIPE for a pipe or FIFO, then EINVAL for
                       negative length or unknown advice. Sockets
                       and directories accept hints. Offset ignored.
    sync_file_range
                 277   EBADF as above, then EINVAL for flags outside
                       bits 0..2, negative ranges or signed overflow.
                       Regular files, directories and block devices
                       accept the call. Other types give ESPIPE.
                       WRITE or WAIT_AFTER asks for a full data sync
                       on files and block devices. WAIT_BEFORE alone
                       and directory calls need no work here.
    copy_file_range
                 326   Checks both descriptors, reads both optional
                       64-bit offsets, then rejects nonzero flags
                       with EINVAL. Bad descriptors and O_PATH give
                       EBADF. Directories give EISDIR, other special
                       files EINVAL. Input must allow reads, output
                       must allow writes without O_APPEND (EBADF).
                       Different mounts give EXDEV. Unsigned end
                       wrap gives EOVERFLOW before negative offsets
                       give EINVAL. Same-file overlap after clipping
                       to EOF gives EINVAL. Copies at most 0x7ffff000
                       bytes, possibly fewer on EOF or interruption.
                       Each NULL offset uses the open file position.
                       Each supplied offset advances in memory alone.
                       A fault gives EFAULT even if data moved before
                       offset writeback. There is no atomic snapshot
                       across chunks. FUSE uses READ and WRITE.
    fsync         74   FUSE writes dirty shared pages first.
                       It sends FSYNC or FSYNCDIR with the open
                       handle, returning the daemon's error except
                       ENOSYS, which succeeds and suppresses that
                       opcode on the mount. Other regular files
                       and directories return 0. EINVAL for a pipe,
                       a socket or a character device. /dev/vda
                       flushes if supported, else succeeds. EBADF
                       for no descriptor and an O_PATH one
    fdatasync     75   as fsync, with FUSE fsync_flags set to 1

Everything else is ENOSYS. Files: the root is the initramfs the
boot loader placed in memory, the same archive the reference kernel
boots (user/initramfs.manifest), read-only here; on its /tmp a
tmpfs is mounted at boot (files/tmpfs.c: files in one directory,
created, written, truncated and unlinked, their attributes set
(times from the wall clock, a read's atime by relatime's rule as
Linux's default mount, owner, group, mode, st_blocks the pages held);
directories inside it, hard and symbolic links, rename and private
file mappings). Init starts with
argv {its path} and the environment the reference kernel gives its
init, HOME=/ and TERM=linux; init's descriptors
Unix98 PTYs. Open /dev/ptmx (5:2) for a locked master. TIOCGPTN,
TIOCSPTLCK and TIOCGPTLCK each transfer four bytes. Mount devpts
(0x1cd1) at /dev/pts to expose ptmx and active slaves (136:N).
The default slave mode is 0600, or mount with mode=620 for 0620.
Mounts share 64 slots. Independent instances, ownership options
and TIOCGPTPEER are unsupported. The input queue holds 4096 bytes
and the output queue 16384. Both ends share the window size and
changes send SIGWINCH to the foreground group. A last slave close
gives the master POLLHUP and EIO after output drains. Master close
removes the name and gives the slave POLLIN, POLLOUT, POLLERR and
POLLHUP. A blocked read returns EIO, subsequent reads return EOF
and writes fail with EIO.

0, 1 and 2 are /dev/console, the console's terminal
(devices/tty/tty.c: the serial port's input through the line
discipline with the reference kernel's default termios, ICANON,
ECHO, ICRNL, OPOST and ONLCR among them; ^C and ^\ signal the group
TIOCSPGRP named, none by default; a raw read keeps VMIN and VTIME
as termios(3) defines them, and goes by the two as they were when
its call began, whatever another thread sets while it waits, as the
reference kernel's n_tty_read does, ICANON being read each time it
looks; no differential test reaches that: it wants a second thread
changing the settings under a blocked read and a byte typed after,
and the harness types its one line when the program starts, so the
case is covered by proof alone, devices/tty/ldisc_latch.lean); the device nodes carry
Linux's numbers (/dev/null 1:3, /dev/zero 1:5, /dev/random 1:8,
/dev/urandom 1:9, /dev/console 5:1, /dev/tty 5:0, /dev/fuse 10:229).

Both random devices are character nodes of mode 0666 and size zero.
Reads use getrandom's seeded generator, including its fallback on
CPUs without hardware randomness. Neither device waits, with or
without O_NONBLOCK. Writes return the count and discard the input.
They do not mix it into the generator. Positioned I/O ignores the
offset after validation. All three seeks return zero. With IN and
OUT requested, Linux 6.12.115 after seeding and Punix report only
IN for /dev/random in poll and epoll. For /dev/urandom poll reports
both and epoll_ctl ADD gives EPERM. No RND* ioctls are implemented.

/dev/fuse is the kernel's end of a
FUSE daemon (files/fuse_glue.c; PLAN.md, u1c, u1d: mount takes it,
above; on this kernel as on Linux every read and write of an
unmounted descriptor is EPERM and its poll POLLERR; once mounted the
first request is INIT, and the rest are the mount's operations
(mount, above; PLAN.md, u1e); what follows is the descriptor's
queue, proved and exercised by the boot test). Each open starts
unbound. fstat reports S_IFCHR. read and readv take a whole request (a
40-byte fuse_in_header and its argument): EINVAL when the call's
buffers together are under 8192 bytes or under the daemon's
advertised max_write plus 80 bytes for both headers. This check
precedes dequeue, so a larger buffer can retry the read. EAGAIN
on an O_NONBLOCK file with none queued, else a sleep (EINTR or a
restart for a signal), ENODEV once the connection is aborted. write
and writev give one whole reply (a 16-byte fuse_out_header and its
bytes): EINVAL for fewer than 16 bytes, a header length that is not
the call's, an error not in (-512, 0], unique 0, a body with an
error or longer than the request allows; ENOENT when unique names no
request waiting (never read, answered already, taken back by a dying
sender, expecting no reply, or after the abort). A reply is at most
FUSE_REPLY_MAX, 32784 bytes including the header. Both write and
writev gather up to this limit. A larger record fails with EINVAL
and leaves the request awaiting a reply. Within the limit, a body
larger than requested ends the request with EIO. A WRITE request
can carry 32768 bytes after its two 40-byte headers. Other requests
fit in 2088 bytes.
poll: POLLOUT, and POLLIN with a request queued; POLLERR alone
before the mount and after the abort. lseek ESPIPE. Alongside
FIONBIO, ioctl(new, FUSE_DEV_IOC_CLONE, &old) binds a fresh open
to the connection of old. A bad uint32_t pointer gives EFAULT.
An invalid fd, O_PATH file, other device or unbound source gives
EINVAL, as does a bound destination. Workers share the queue and
can answer by unique id on any bound file of that connection.
Closing the last such file aborts the connection.
Differences from Linux 6.12, each deliberate
(doc/fuse-survey.md's recommendations): requests are read in the
connection's slot order, not first in, first out; a waiter on a
request the daemon has read is killable (Linux's is not), its
request forgotten and a late reply ENOENT; no FUSE_INTERRUPT is ever
sent; no notification is accepted; a request read into a buffer that
faults is not ended with EIO (its sender waits for the abort or its
own death).

/dev/vda (block 254:0, mode 0600) opens with ENXIO if absent.
As on Linux 6.12, O_WRONLY and O_RDWR opens succeed even on a
read-only disk. Writes then fail with EPERM, including at the end
of the disk. A descriptor opened O_RDONLY gives EBADF on write.
Stat and fstat report size zero. Reads and writes, including
vectors and explicit offsets, stop at capacity. A read there or
beyond returns zero. On a writable disk a nonempty write there
or beyond gives ENOSPC.
Negative offsets give EINVAL. Both sync calls issue FLUSH when
negotiated. A failed request returns EIO. The following ioctls use
the low 32 bits of the request and write to arg (EFAULT on a bad
output range, ENOTTY for an unknown request).

    BLKGETSIZE64  0x80081272   uint64_t capacity in bytes
    BLKGETSIZE    0x1260       unsigned long count of 512-byte sectors
    BLKSSZGET     0x1268       int logical sector bytes (default 512)
    BLKBSZGET     0x80081270   int block bytes (4096, also st_blksize)
    BLKROGET      0x125e       int read-only flag (0 or 1)

/dev/net0 (10:0, Linux's misc
major; no node of
Linux's) is this kernel's frame descriptor over the virtio network
device (files/netdev_glue.c): open O_RDWR by one file at a time, a
second open EBUSY until the first is closed, ENXIO with no device;
fstat S_IFCHR; read and readv take one received frame a call (its
length; a frame longer than the call's buffers cut and the rest
discarded, as Linux's TAP does), EAGAIN on an O_NONBLOCK file with
none, else a sleep; write sends one frame a call, below the 14 bytes
of an Ethernet header EINVAL, above 1514 (the MTU and the header)
EMSGSIZE, EAGAIN on an O_NONBLOCK file with every transmit buffer
out, else a sleep; writev sends one frame of all its iovecs in order,
as Linux's TAP does, its return the total, a total below the header
or above 1514 refused as write refuses it (EINVAL, EMSGSIZE), and a
bad iovec pointer or a fault part-way EFAULT with nothing sent (the
dispatcher gathers a record file's writev, syscall/dispatch.lean,
`gather`; a writev racing a close or dup2 of its descriptor in
another thread can answer EBADF having sent nothing, where Linux
writes to the file it looked up); readv scatters the one frame
across its iovecs in order and returns its length; poll POLLIN with
a frame
waiting, POLLOUT with a transmit buffer free, and epoll's edges
(EPOLLET) at each frame received and each buffer returned; the close
drops the frames waiting. No test/diff program can compare it: the
reference kernel's machine has no such device; its judge is
user/t_net.c in test/boot. clone shares the descriptor table with
CLONE_FILES and the filesystem context with CLONE_FS and copies them
otherwise;
exec closes the close-on-exec descriptors. Addresses: mmap hands out
addresses
downward and never reuses one, where Linux fills holes, so a
program that compares addresses across a munmap sees a difference;
MAP_FIXED, which names an address, is taken only inside the
caller's own mappings and reservations, so the kernel never hands
an address out twice (user/t_mmap.c);
a fault on a reserved page is SEGV_ACCERR as on Linux, on a hole
SEGV_MAPERR.

The user floating-point state (x87, SSE, MXCSR) is a process's own,
as on Linux: kept across every crossing and switch
(arch/x86_64/hal/fpu.h). XSAVE is not enabled, so the AVX state does
not exist to a program: CPUID reports OSXSAVE clear and an AVX
instruction is SIGILL. A binary built for the x86-64 baseline (SSE2)
runs; musl's own code is baseline.

Signals. A signal sent to a process is taken by a thread of it that
does not block it, when that thread next returns to user mode:
dropped if ignored, fatal to the process by default (ignored by
default for SIGCHLD, SIGURG and SIGWINCH), or delivered to its
handler on a frame laid out as Linux's rt_sigframe, with the
handler's mask and the signal itself blocked meanwhile and the old
mask restored by rt_sigreturn. A fault in user mode (SIGSEGV with
si_addr and SEGV_MAPERR or SEGV_ACCERR, SIGILL, SIGFPE, SIGBUS) goes
to the faulting thread's handler at once when there is one and it is
not blocked, and is fatal otherwise. A child's exit sends SIGCHLD to
a parent that handles it. A signal sent to one thread (tkill,
tgkill) is taken by that thread, before any of the group's. A
handler with SA_SIGINFO sees the sender: si_code SI_USER for kill
and for SIGPIPE (sent by the writer to itself), SI_TKILL for tkill
and tgkill, with si_pid the sender's pid and si_uid its real uid.
Terminal signals and hangup have SI_KERNEL and pid 0. SIGCHLD
carries the child's pid and real uid with SI_KERNEL. One
sender is kept per pending signal number, the first's, so a signal
sent again while pending is merged with its first instance, as Linux
does for the standard signals. A thread that does not block the
signal is woken in wait4, nanosleep, clock_nanosleep, either futex
wait, poll, pause, rt_sigsuspend, a read of the terminal or a read
or write of a pipe. As on Linux, vfork and exec are uninterruptible.
Restart: wait4, the terminal's
read and the pipe's read and write return EINTR when the handler was
installed without SA_RESTART and are restarted after it otherwise,
and are restarted when no handler runs (the signal stopped the
process, or was dropped); poll, pause and rt_sigsuspend return EINTR
after a handler and are restarted otherwise; nanosleep and
clock_nanosleep return EINTR after a handler and are restarted
otherwise; a restarted sleep or poll waits to the deadline of the
first call, not for the whole time again (a stop and a continue
cost a sleep no time, as Linux's restart block); FUTEX_WAIT returns
EINTR either way. FUTEX_WAIT_BITSET restarts without a handler.
With a handler it returns EINTR unless the timeout was NULL and the
handler has SA_RESTART, in which case it restarts.

Stop and continue: SIGSTOP, SIGTSTP, SIGTTIN and
SIGTTOU by default stop the process (every thread parks at its next
return to user mode, so one spinning in user mode stops within a
tick), its parent getting SIGCHLD and a wait4 with WUNTRACED the
report; SIGCONT continues it as it is sent, whatever its disposition
(then is delivered to a handler if there is one), the parent getting
SIGCHLD and a WCONTINUED report; with SA_NOCLDSTOP in the parent's
SIGCHLD action neither a stop nor a continue sends it (an exit still
does), the wait4 reports unchanged. Job control: a process is in a
process group and a session (setsid, setpgid), copied by fork and
kept by exec. A session leader can acquire a PTY slave by opening
it without O_NOCTTY or use TIOCSCTTY for a slave or the console.
/dev/tty follows this choice. Interrupt, quit and suspend characters
send SIGINT, SIGQUIT and SIGTSTP to the foreground group; a read of
it from another group of its session stops that group with SIGTTIN
(EIO when the signal is blocked or ignored), as do a write with
TOSTOP, TIOCSPGRP, TCSETS and TCFLSH with SIGTTOU (allowed when it
is blocked or ignored); the leader's exit
sends SIGHUP and SIGCONT to the foreground group and frees the
terminal. Orphaned process groups, as POSIX and Linux have them (no
member has a parent in another group of its session, init not
counting as a parent): SIGTSTP, SIGTTIN and SIGTTOU taken by default
do not stop a member (SIGSTOP does); where another group would be
stopped, its background read of the terminal, its write with TOSTOP
and its change of the terminal fail with EIO instead (TIOCSPGRP
with ENOTTY, as Linux turns it); and an exit that leaves a group
orphaned with a stopped member sends every member SIGHUP, then
SIGCONT. The first process (pid 1) takes no signal whose action is
the default, as on Linux: one sent to it with SIG_DFL, by itself, a
child, another of its threads or the terminal, SIGKILL and SIGSTOP
included, is dropped as it is sent (kill, tkill and tgkill return 0,
nothing is pending after) unless the thread it is sent to blocks it
(for a send to the process, its first thread); one kept because it
was blocked is dropped when it is taken with its action still
SIG_DFL, and delivered if a handler was installed meanwhile; one
dropped is not delivered to a handler installed after. A signal it
handles or ignores is as for any process, and so is a fault it
handles. A fault it does not handle ends it, as any process (the
console says "proc: pid 1 exited with status N and no parent" and
the kernel goes on); Linux ends it too and then panics, "Attempted
to kill init!". That difference is a decision (PLAN.md, s3): what
follows init's exit is the exit path's, not this rule's. Not yet:
job control on a descriptor opened as /dev/console (Linux exempts
it: its reads and writes are never stopped or refused; here they are
/dev/tty's), SIGCHLD's siginfo (Linux's CLD_EXITED,
CLD_KILLED, CLD_STOPPED and CLD_CONTINUED codes with the child's pid
and status; here SI_KERNEL and 0), queued real-time signals (Linux
queues one siginfo per instance; here a real-time signal is merged
like a standard one and keeps its first sender), and the remaining
time written to nanosleep's and clock_nanosleep's rem after a
handler (the dispatcher copies rem out for neither).
