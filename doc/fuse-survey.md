The FUSE survey (PLAN.md, u1a).

The owner's word of 2026-11-16: "Let's also have enough support for
FUSE so that we can have userspace filesystems." A survey, measured
on 2026-11-16, with no kernel change: what a FUSE daemon asks of a
kernel, what the protocol asks of the kernel's side, what this kernel
has and lacks, the judge, and the grains cut.

How it was measured. Every daemon ran on the reference kernel (Alpine
linux-virt 6.12.115 under QEMU -cpu max -smp 2 -m 512M) as part of an
initramfs that user/fuse/survey.sh builds; its init is user/fuse/
finit.c. The reference kernel builds FUSE as a module: fuse.ko is in
Alpine's netboot initramfs for the same version (the one test/netd's
refmods.py fetches), so user/fuse/refmod.py takes it out and finit
loads it with finit_module (answer 0), then mounts fusectl on
/sys/fs/fuse/connections. The guest's strace is this machine's
(strace 6.8, glibc, dynamic): the binary and the five libraries ldd
names are copied into the image, since the reference image has no
strace and a build of strace from its source tree was refused by
this session's policy. Each daemon ran under `strace -f -tt -xx`
and its client, user/fuse/t_fuse.c, under strace too; user/fuse/
decode.py reads the daemon's trace and prints every request read
from /dev/fuse and every reply written, by decoding the bytes of the
reads and writes. t_fuse does an lstat of "MNT/.u1a-CASE" before
each case, a name no daemon has, so the daemon's stream splits by
case at those LOOKUPs. The probes, none in the gate:

    (c)  minfuse       user/fuse/minfuse.c, written for this survey:
                       mount(2) and /dev/fuse with no library, one
                       directory holding one file "hello", read-only
                       (EROFS to every change), zero timeouts, every
                       INIT flag refused; 169 lines of C, musl,
                       static
    (b1) gohello       go-fuse's example/hello (hanwen/go-fuse/v2
                       v2.12.1) with -direct (DirectMountStrict:
                       mount(2), no helper); user/fuse/go/gohello
    (b2) gohello-min   the same with every INIT capability refused
                       (DisabledCapabilities all ones), as a kernel
                       offering no flag would make it run
    (b3) goloop        go-fuse's fs.NewLoopbackRoot over a tmpfs
                       directory, direct mount; user/fuse/go/goloop
    (b4) goloop-min    the same, every capability refused
    (-)  gofusermount  gohello with go-fuse's default mount (the
                       fusermount helper), to see what it asks for

Go is go1.27.4 from the module proxy (GOTOOLCHAIN), static, cgo off,
as in doc/net-survey.md. (a), libfuse's hello and passthrough
examples, was not measured: libfuse 3.16.2's source tree fetched
(from the project's release), but this session's policy refused to
run its meson build, and refused `apt-get install fuse3
libfuse3-dev`. So libfuse's part below (fusermount3, its mount path
as root, FUSE_DEV_IOC_CLONE) is read from that source tree
(lib/mount.c, util/fusermount.c, lib/fuse_loop_mt.c), not traced;
every other row was traced. A session whose policy lets it run a
meson build can add (a) to survey.sh in a few lines (a cross file
naming musl's clang, default_library=static, examples=true).

The protocol's version: the reference kernel offers 7.41 (the INIT
request's major.minor, measured), the version of 6.12's include/uapi/
linux/fuse.h, which section 2 reads. minfuse answers 7.31, go-fuse
7.28.


1. Measured
-----------

1.1 The mount. No daemon forks a helper when it mounts as root:

| daemon     | source    | type          | flags              | data                                                              |
|------------|-----------|---------------|--------------------|-------------------------------------------------------------------|
| minfuse    | minfuse   | fuse.minfuse  | MS_NOSUID|MS_NODEV | fd=3,rootmode=40000,user_id=0,group_id=0                          |
| gohello    | rawBridge | fuse.rawBridge| MS_NOSUID|MS_NODEV | fd=6,rootmode=40000,user_id=0,group_id=0,max_read=131072          |
| goloop     | /tmp/src  | fuse.loopback | MS_NOSUID|MS_NODEV | fd=6,rootmode=40000,user_id=0,group_id=0,max_read=131072          |

Each opens /dev/fuse O_RDWR (minfuse with O_CLOEXEC, Go's openat
with it too), stats the mount point for rootmode (octal, the file
type bits only), and calls mount(2) with the descriptor's number in
the data string; the mount call returns 0 at once and the kernel's
INIT is the first thing the daemon reads. go-fuse mounts directly
only when asked (MountOptions.DirectMount, or DirectMountStrict,
which does not fall back); its default, and so every go-fuse program
that does not set it, runs the helper: gofusermount stopped with
"mount: exec: "/bin/fusermount": stat /bin/fusermount: no such file
or directory" (it looks for fusermount3, then fusermount, on PATH
and in /bin) and never called mount. The helper's protocol (read in
go-fuse's fuse/mount_linux.go and libfuse's lib/mount.c and util/
fusermount.c): the library makes a socketpair (go-fuse SOCK_DGRAM,
libfuse SOCK_STREAM), runs `fusermount3 MOUNTPOINT -o OPTIONS` with
the environment _FUSE_COMMFD=N naming its end, the helper (setuid
root) opens /dev/fuse, calls mount(2) with the same data string, and
sends the descriptor back by sendmsg with SCM_RIGHTS; the library
receives it by recvmsg. libfuse as root calls mount(2) itself first
(fuse_mount_sys) and runs fusermount3 only when that fails with
EPERM. With auto_unmount the helper stays and unmounts when the
socket closes. So with one user, root, the helper is not needed by
libfuse and is needed by go-fuse only when DirectMount is unset; the
helper would need AF_UNIX sockets and SCM_RIGHTS (absent here,
doc/net-survey.md).

1.2 The calls on the /dev/fuse descriptor:

| daemon      | read                     | write            | other on the fd                                   | threads reading |
|-------------|--------------------------|------------------|---------------------------------------------------|-----------------|
| minfuse     | 50, buffer 73728         | 49 write         | fcntl F_SETFD                                     | 1               |
| gohello-min | 64, buffer 131200        | 60 writev        | fcntl F_GETFL, close                              | several         |
| goloop      | 80, 131200 and 131280    | 70 writev        | F_GETFL; 6 ioctl FUSE_DEV_IOC_BACKING_OPEN/CLOSE  | several         |
| goloop-min  | 80, 131200 and 131280    | 74 writev        | F_GETFL; 1 ioctl BACKING_OPEN (EPERM); splice in  | 6               |

Every read returns one whole request (the kernel's read never
splits one, and refuses a buffer under FUSE_MIN_READ_BUFFER, 8192);
every write or writev is one whole reply, its length the out
header's. No daemon polls or epolls the descriptor: go-fuse reads it
from several OS threads at once with blocking reads (goloop-min: six
threads made the 80 reads), each read handing out a different
request, so the kernel's queue has many concurrent readers on one
descriptor. Nothing uses FUSE_DEV_IOC_CLONE; libfuse's multithreaded
loop does with -o clone_fd (lib/fuse_loop_mt.c: a new open of
/dev/fuse and the ioctl, so each thread reads its own descriptor of
the same connection). go-fuse's loopback uses the passthrough ioctls
when the kernel grants FUSE_PASSTHROUGH: BACKING_OPEN registers the
backing file and the OPEN reply names it, after which the kernel
reads and writes the backing file itself and READ and WRITE never
reach the daemon (goloop's table below has none). With passthrough
refused (goloop-min) it still tried BACKING_OPEN once (EPERM) and
fell back to READ and WRITE. goloop-min answered a READ by splice: the
reply's header written into a pipe, the file's bytes spliced into
the pipe, the pipe spliced into /dev/fuse; go-fuse does this only if
fcntl F_GETPIPE_SZ and F_SETPIPE_SZ work on a pipe (splice.Resizable,
checked at start), which this kernel answers EINVAL, so here it would
write the reply whole. At the unmount every reader's read returns
ENODEV (go-fuse: "received ENODEV (unmount request), thread
exiting"), and the daemon closes the descriptor and exits 0.

1.3 INIT. The kernel's offer is the same for every daemon: 7.41,
max_readahead 131072, flags 0x73fffffb and flags2 0x1fd, that is
every flag of section 2's list but FILE_OPS, MAP_ALIGNMENT,
INIT_RESERVED and HAS_INODE_DAX. The replies:

| daemon      | version | max_write | flags taken                                                                                         |
|-------------|---------|-----------|-----------------------------------------------------------------------------------------------------|
| minfuse     | 7.31    | 4096      | none                                                                                                |
| gohello     | 7.28    | 131072    | ASYNC_READ BIG_WRITES AUTO_INVAL_DATA DO_READDIRPLUS NO_OPEN_SUPPORT PARALLEL_DIROPS MAX_PAGES INIT_EXT SECURITY_CTX |
| gohello-min | 7.28    | 131072    | INIT_EXT SECURITY_CTX                                                                               |
| goloop      | 7.28    | 131072    | as gohello                                                                                          |
| goloop-min  | 7.28    | 131072    | INIT_EXT SECURITY_CTX                                                                               |

(go-fuse's passthrough is not a reply flag at 7.28; it is taken by
the BACKING_OPEN ioctl.) With every capability disabled go-fuse
still sets INIT_EXT and bit 32 in its reply: a kernel must read the
reply's flags only where it offered them (Linux's offer covers them;
a kernel offering none must ignore them).

1.4 The requests, case by case. The client's calls (t_fuse, musl;
the same on every daemon) and what each produced, in order, from the
daemon's stream. "statroot" is t_fuse's first case, after the mount
and the daemon's own start (mount's row).

| case (client call)                      | minfuse (c)                 | gohello-min (b2)                 | goloop (b3)                       | goloop-min (b4)                    |
|-----------------------------------------|-----------------------------|----------------------------------|-----------------------------------|------------------------------------|
| mount (daemon's mount(2), its start)    | INIT GETATTR                | INIT GETATTR LOOKUP OPEN POLL FLUSH RELEASE | INIT GETATTR LOOKUP INTERRUPT OPEN INTERRUPT POLL FLUSH RELEASE | INIT GETATTR LOOKUP OPEN POLL FLUSH RELEASE |
| stat root: stat(MNT)                    | GETATTR                     | GETATTR                          | GETATTR                           | GETATTR                            |
| lookup: stat(MNT/file)                  | LOOKUP GETATTR              | LOOKUP GETATTR                   | LOOKUP GETATTR                    | LOOKUP GETATTR                     |
| missing: stat(MNT/u1a.new)              | LOOKUP (ENOENT)             | LOOKUP (ENOENT)                  | LOOKUP (ENOENT)                   | LOOKUP (ENOENT)                    |
| open: open(O_RDONLY)                    | LOOKUP OPEN                 | LOOKUP OPEN                      | LOOKUP OPEN                       | LOOKUP OPEN                        |
| read: read 4096 twice                   | GETATTR READ GETATTR        | GETATTR READ GETATTR             | (passthrough: none)               | GETATTR READ GETATTR               |
| close                                   | FLUSH RELEASE               | FLUSH RELEASE                    | FLUSH RELEASE                     | FLUSH RELEASE                      |
| readdir: open(O_DIRECTORY), getdents64  | OPENDIR READDIR READDIR     | OPENDIR READDIR READDIR          | OPENDIR READDIRPLUS READDIRPLUS   | OPENDIR READDIR READDIR            |
| close dir                               | RELEASEDIR                  | RELEASEDIR                       | RELEASEDIR                        | RELEASEDIR                         |
| statfs(MNT)                             | STATFS                      | STATFS                           | STATFS                            | STATFS                             |
| write: open(O_WRONLY), pwrite 1 byte    | LOOKUP OPEN (EROFS)         | LOOKUP OPEN GETXATTR WRITE       | LOOKUP OPEN GETXATTR (passthrough)| LOOKUP OPEN GETXATTR WRITE         |
| fsync, close                            | (open failed)               | FSYNC FLUSH RELEASE              | FSYNC FLUSH RELEASE               | FSYNC FLUSH RELEASE                |
| create: open(O_CREAT|O_EXCL), write 9   | LOOKUP CREATE (EROFS)       | LOOKUP CREATE (EROFS)            | LOOKUP CREATE GETXATTR          | LOOKUP CREATE GETXATTR WRITE       |
| ftruncate(fd, 4), close                 | (create failed)             | (create failed)                  | GETXATTR SETATTR FLUSH RELEASE    | GETXATTR SETATTR FLUSH RELEASE     |
| truncate(path, 2)                       | LOOKUP (ENOENT)             | LOOKUP (ENOENT)                  | LOOKUP GETXATTR SETATTR           | LOOKUP GETXATTR SETATTR            |
| chmod(path, 0600)                       | LOOKUP (ENOENT)             | LOOKUP (ENOENT)                  | LOOKUP SETATTR                    | LOOKUP SETATTR                     |
| utimensat(path, NULL)                   | LOOKUP (ENOENT)             | LOOKUP (ENOENT)                  | LOOKUP SETATTR                    | LOOKUP SETATTR                     |
| rename(new, renamed)                    | LOOKUP (ENOENT)             | LOOKUP (ENOENT)                  | LOOKUP LOOKUP RENAME              | LOOKUP LOOKUP RENAME               |
| unlink(renamed)                         | LOOKUP (ENOENT)             | LOOKUP (ENOENT)                  | LOOKUP UNLINK FORGET              | LOOKUP UNLINK FORGET               |
| mkdir(MNT/u1a.dir)                      | LOOKUP MKDIR (EROFS)        | LOOKUP MKDIR (EOPNOTSUPP)        | LOOKUP MKDIR                      | LOOKUP MKDIR                       |
| rmdir(MNT/u1a.dir)                      | LOOKUP (ENOENT)             | LOOKUP (ENOENT)                  | LOOKUP RMDIR FORGET               | LOOKUP RMDIR FORGET                |
| umount2(MNT, 0)                         | (none: reads ENODEV)        | (none)                           | (none)                            | (none)                             |

gohello's one file is go-fuse's MemRegularFile, which takes writes in
memory; its root takes no new names (CREATE EROFS, MKDIR
EOPNOTSUPP). What
the rows say:

- Zero timeouts (every daemon's entry and attribute timeouts are 0)
  mean a LOOKUP for every component of every path and a GETATTR for
  every stat; and a read asks GETATTR before and after the READ (the
  page cache's size check: the kernel reads ahead in pages and needs
  the size). With the size known nothing more: a 4096-byte read of a
  12-byte file is one READ of 4096 at offset 0, the second read
  answered at end of file from the size.
- close sends FLUSH then RELEASE; RELEASE is asynchronous (its reply
  arrives after the client's close returned).
- READDIRPLUS replaces READDIR whenever the daemon takes it, and the
  READDIRPLUS reply carries an entry (a lookup) per name, each
  counted as a lookup; refused, READDIR is plain.
- GETXATTR "security.capability" precedes the first WRITE to a file
  (the kernel's file_remove_privs), answered ENODATA by go-fuse.
- truncate, ftruncate, chmod and utimensat are all SETATTR, with the
  valid mask saying which: 0x248 ftruncate (SIZE|FH|LOCKOWNER), 0x208
  truncate (SIZE|LOCKOWNER), 0x1 chmod (MODE), 0x1b0 utimensat with
  NULL (ATIME|MTIME|ATIME_NOW|MTIME_NOW).
- rename LOOKUPs the target first; RENAME (12), not RENAME2, for
  flags 0.
- FORGET came only after an unlink or rmdir, for the node removed;
  never at the unmount, never for the root, never BATCH_FORGET.
  DESTROY was never sent: Linux sends it only for fuseblk mounts (a
  block device's), so a plain fuse mount ends with the daemon's read
  answering ENODEV.
- POLL: go-fuse opens a name of its own, ".go-fuse-epoll-hack", at
  start and polls it once, so the kernel sends POLL and go-fuse
  answers ENOSYS, after which Linux never sends POLL again (the
  daemon's own Go netpoller would otherwise deadlock on a poll of its
  own mount). A kernel that never sends POLL serves it as well.
- INTERRUPT: goloop's start had two (unique 7 and 9, the requests'
  6 and 8 with the low bit set): the Go runtime preempts its threads
  with SIGURG, and a thread blocked in a request on its own mount
  takes the signal; go-fuse ignored them and answered the requests.
- No ACCESS, no STATX, no OPEN for a directory's stat, no READLINK.

1.5 Unmount, death and a stalled daemon (finit's death, stall and
stall-death scenarios, minfuse; the client's lines as finit printed):

| event                                                          | reference kernel's answer                                       |
|----------------------------------------------------------------|-----------------------------------------------------------------|
| umount2(MNT, 0), no open file                                  | 0; every daemon read then ENODEV; no request sent               |
| daemon killed (SIGKILL), then stat(MNT/hello)                  | -1 ENOTCONN; open(MNT) ENOTCONN; umount2 0                      |
| read with the daemon never answering READ                      | the reader sleeps, state S (interruptible)                      |
| then a caught signal (SIGUSR1, handler, no SA_RESTART)         | INTERRUPT sent (unique 15 for 14); the reader stays, state D    |
| then SIGKILL                                                   | the reader stays, state D: not killable                         |
| then "1" written to /sys/fs/fuse/connections/N/abort           | the reader dies (the pending SIGKILL); daemon's read ENODEV     |
| daemon killed under a reader waiting for READ                  | the read returns -1 ENOTCONN                                    |

So on Linux a request the daemon has read is waited for unkillably
(fs/fuse/dev.c, request_wait_answer: a fatal signal ends the wait
only while the request is still queued; once read, it waits in D
until a reply or the connection's abort). The connection ends, and
every waiter gets ENOTCONN, when the daemon's last descriptor of it
closes (here by its death) or by the abort file; the mount stays,
answering ENOTCONN, until umount2.

1.6 The rest of what the daemons call, against syscall/ABI.md (the
calls not on /dev/fuse). minfuse: execve, arch_prctl,
set_tid_address, open, fcntl, mount, read, write, writev,
exit_group: all present here but mount. gohello-min adds the Go
runtime's (doc/net-survey.md's (b): clone, futex, epoll_*, eventfd2,
pipe2, sched_getaffinity, ...) and four absent here: mount, prctl
(PR_SET_VMA, ignored by the runtime), splice (after a working
F_SETPIPE_SZ only, so not here), statx (one, of "/"). goloop-min
adds, for its backing directory: fchmodat, fchownat, fsync,
ftruncate, truncate, lgetxattr, mkdirat, openat2, pwrite64,
renameat, statfs, unlinkat, utimensat, every one absent here; that
is, a loopback over this kernel's own filesystem needs this kernel's
writable calls first, the same list as section 3's.


2. The protocol's kernel side
-----------------------------

Read from Linux 6.12's include/uapi/linux/fuse.h (protocol 7.41) and
its Documentation/filesystems/fuse.rst, with fs/fuse's behaviour
where section 1 measured it.

The framing. A request is struct fuse_in_header (len, opcode, unique,
nodeid, uid, gid, pid, total_extlen; 40 bytes) and the opcode's
argument; a reply is struct fuse_out_header (len, error, unique; 16
bytes), error 0 or a negative errno above -512 (Linux's check; EINVAL
otherwise), and the opcode's result only
when error is 0. unique is the kernel's, even, and a reply names it;
INTERRUPT's unique is the interrupted one's with bit 0 set. FORGET,
BATCH_FORGET and INTERRUPT have no reply. The kernel's read hands one
whole request to one reader, EINVAL if the reader's buffer is under
FUSE_MIN_READ_BUFFER (8192) or under the request; a write is one
whole reply (EINVAL if its len is not the write's length, ENOENT if
unique names no request waiting). Notifications (unique 0, error the
notify code) are the daemon's to send and the kernel may refuse all
of them (EINVAL).

What the kernel must be able to send:

| need                 | requests                                                                                   |
|----------------------|--------------------------------------------------------------------------------------------|
| (i) a read-only tree | INIT, LOOKUP, GETATTR, OPEN, READ, RELEASE, OPENDIR, READDIR, RELEASEDIR, FORGET, STATFS; READLINK if a daemon has symbolic links |
| (ii) file writes     | OPEN with O_WRONLY or O_RDWR (and O_TRUNC, O_APPEND in its flags), WRITE, FLUSH, FSYNC, SETATTR (size, mode, uid/gid, times) |
| (iii) directory changes | CREATE, MKDIR, UNLINK, RMDIR, RENAME; MKNOD (mknod, and CREATE's fallback when CREATE is ENOSYS), LINK, SYMLINK if those calls exist |
| never needed         | DESTROY (fuseblk only), INTERRUPT, POLL, BATCH_FORGET (FORGET one at a time does), ACCESS (no default_permissions question to ask), GETLK/SETLK/SETLKW, IOCTL, BMAP, FALLOCATE, LSEEK, COPY_FILE_RANGE, SETUPMAPPING, REMOVEMAPPING, SYNCFS, TMPFILE, STATX, READDIRPLUS, RENAME2, the xattr four, NOTIFY_REPLY, FSYNCDIR, CUSE_INIT |

FLUSH is (ii)'s, not (i)'s: a close of a file opened for reading
need not flush (Linux sends it on every close and stops after an
ENOSYS; a kernel may omit it until writes exist). The smallest set
for go-fuse's hello as measured with nothing offered (gohello-min's
column, less what a kernel need not send): INIT, LOOKUP, GETATTR,
OPEN, READ, RELEASE, OPENDIR, READDIR, RELEASEDIR, STATFS, and FORGET
once vnodes are freed: ten, eleven with FORGET; go-fuse answers the
rest, so a kernel that never sends POLL, FLUSH or INTERRUPT is
served.

INIT's flags. The kernel offers and the daemon takes; a flag the
kernel does not offer is off whatever the reply says. Refuse every
one at first, offering flags = 0 and no INIT_EXT (so no flags2):

- ASYNC_READ (reads in flight together), PARALLEL_DIROPS,
  ASYNC_DIO: off means one READ per file in flight and directory
  operations serialised, which is what a first version wants.
- WRITEBACK_CACHE, AUTO_INVAL_DATA, EXPLICIT_INVAL_DATA,
  CACHE_SYMLINKS, DIRECT_IO_ALLOW_MMAP: all are about a page cache
  this kernel does not have.
- DO_READDIRPLUS, READDIRPLUS_AUTO: READDIR alone (measured: go-fuse
  falls back).
- PASSTHROUGH: the kernel reading the daemon's backing file itself
  (measured: go-fuse falls back to READ and WRITE).
- SPLICE_*: splice to and from /dev/fuse (go-fuse splices into it
  only if pipes resize, so nothing is lost by refusing).
- POSIX_LOCKS, FLOCK_LOCKS: no locks are forwarded; this kernel has
  none to forward.
- EXPORT_SUPPORT, NO_EXPORT_SUPPORT: NFS export, none.
- ATOMIC_O_TRUNC: refused, an open with O_TRUNC is OPEN then SETATTR
  size 0.
- BIG_WRITES, MAX_PAGES: refused, a WRITE is at most 4096 bytes (one
  page; Linux's limit without them) and the daemon's max_write above
  it is cut to it.
- DONT_MASK (the umask applied by the kernel), HANDLE_KILLPRIV(_V2),
  POSIX_ACL, SECURITY_CTX, CREATE_SUPP_GROUP, ALLOW_IDMAP,
  SETXATTR_EXT: refused; with one user and no ACLs nothing changes.
- NO_OPEN_SUPPORT, NO_OPENDIR_SUPPORT: these let a daemon answer
  OPEN with ENOSYS meaning "no open needed"; refusing them keeps
  OPEN mandatory, one fewer path.
- SUBMOUNTS, HAS_INODE_DAX, MAP_ALIGNMENT, HAS_EXPIRE_ONLY,
  HAS_RESEND, ABORT_ERROR, HAS_IOCTL_DIR, INIT_EXT: refused.

The version: offer 7.31 (minfuse's; go-fuse answers 7.28 and libfuse
3 its own, at least the kernel's minor or at most it) and accept a
reply of major 7 and any minor at or above 23, the first whose
fuse_init_out is the full 64 bytes; below that, or another major, the
connection is ended (Linux answers older minors with shorter
structures; a first version need not).

Node IDs, generations, nlookup and FORGET. A daemon's node ID (a
64-bit word, 1 the root) is its inode; the kernel's reference to it is
counted by nlookup: every LOOKUP, CREATE, MKDIR, MKNOD, SYMLINK, LINK
and READDIRPLUS entry the daemon answers with a node adds one, and
the kernel owes FORGET(node, n) for the n it has received when it
drops the inode; the daemon keeps the node until its count is
forgotten to 0. The generation pairs with the ID only for NFS export
(refused) and is ignored. On this kernel a FUSE vnode is one per
(connection, node ID): a per-connection table from node ID to vnode,
the vnode holding the nlookup it owes. A LOOKUP answer for a node in
the table returns that vnode with a reference (nlookup + 1); a new
one makes the vnode. Its vnode count is the count it has today (files/
vnode_inv.lean's vnode_count: files, contexts, mounts, CPUs), and
nlookup is a second number, the daemon's, never a reason for the
vnode to live. The FORGET goes when the vnode is released (refs 0),
from the release op; so "a vnode in use is live" (held_live_c,
named_live_c) is untouched, and FORGET is sent only for a vnode
nothing holds. The race files/INVARIANTS.md warns of (a lookup that
hands out a vnode whose count reached zero) is the table's: the
table's lock is taken by both the lookup's get and the release, and
the release removes the entry before the count can be found at zero
again. Simplest first: the table itself holds a reference to every
vnode until the unmount, so no vnode is released and no FORGET is
sent; measured, Linux sends none for live names either, and every
daemon here is correct without one. The table is then bounded by a
symbolic FUSE_NODES_MAX per connection (a daemon that names more
gets ENFILE's place, EIO, for the new ones), since a daemon could
otherwise make the kernel allocate without end.

Timeouts. entry_valid and attr_valid say how long the kernel may
keep a name and an inode's attributes. Zero means no cache: what was
measured. Ignoring the daemon's timeouts and caching nothing is
always correct (a daemon must answer the same question twice) and
costs a request per path component and per stat, and a READ for
every read (no page cache: reads are direct, and the GETATTR pair
around a read is not needed either: the READ's answer's length is the
data). It saves a name cache (with its invalidation on every change
and on the daemon's notifications), an attribute cache and its
expiry clock, and the page cache with its writeback, which is most of
fs/fuse. A file's mode type and the vnode's type are fixed when the
vnode is made: an answer that changes a node's type is EIO (Linux
marks such an inode bad).

Interrupts. INTERRUPT can be left out: a daemon must treat it as a
hint (go-fuse ignored both it got), and the kernel need not send it.
What the kernel does instead on a signal decides the waiter's fate:
recommended, a caught signal does not end the wait (as Linux's after
its INTERRUPT: measured, the reader stays), and a fatal one does at
once, the request left to the daemon and its late reply discarded by
its unique number. That is stronger than Linux, whose waiter is
unkillable once the daemon has read the request (1.5).

A daemon that dies or never answers. The connection ends when its
last /dev/fuse descriptor is closed (the daemon's exit closes it),
and by umount2 (and, on Linux, the fusectl abort file): every request
queued or read and unanswered is answered ENOTCONN to its waiter,
the daemon's reads return ENODEV, and every later operation on the
mount ENOTCONN until it is unmounted (measured, 1.5). A daemon that
never answers holds its waiters until it dies, is unmounted or they
are killed; nothing may wait holding a lock: the waiter sleeps on the
request with no lock of the files layer held (section 3 on the
pos_lock), interruptible by a fatal signal. What is trusted of the
daemon: nothing. Every answer is checked against its request: the
reply's length is the result structure's (or at most the READ's or
READDIR's size), error in (-512, 0], a node ID nonzero and not 1
for a LOOKUP's child (the root is only the root), a mode with a type,
a dirent's namelen within the reply and within NAME_MAX, no "/" or
NUL in a name, "." and ".." from READDIR passed through only as the
first two (the core makes its own "." and ".."; vfs.c's dir_readdir).
An answer that fails a check is EIO to the caller, never a panic (the
contract's panics on a count above n, vfs.c, are for the kernel's own
filesystems and must not be reachable from a daemon's).


3. What this kernel has and lacks
---------------------------------

The mount call and the mount table. There is none: syscall/syscall.h
has no mount (165), umount2 (166) or chroot (161), and the dispatcher
answers ENOSYS (syscall/ABI.md). The table is files/vfs.c's `mounts`,
a list of struct mount (vfs.h: fs, root, covered, dev, next, priv),
newest first, records from kmalloc in mount_alloc, dev from a counter,
filled once by arch/x86_64/boot/start.c's vfs_mount("initramfs", ...)
(mount_make, emitted in vnode.c, then mount_link). vfs_mount refuses a
second root and its covering branch has no caller. vfs.c says "the
mount table and the registry are written at boot, by one CPU, before
any thread opens a file, and read without a lock afterwards (a mount
after boot is a later item and brings its lock)". files/mtab*.lean
proves: rooted_tr and covering_tr (mount_rooted_at and
mount_covering answer the table's first record for a vnode, over
`Chain g mounts L`), link_tr (a fresh record linked makes `m :: L`),
their runs (mtab_run.lean, carried into the walk by alone.lean),
link_boot (one link from empty is `[M]`) and boot_one (that one-record
table satisfies `Boot`), and walk_arrives_boot. `Boot` (files/
naming.lean) is five facts: flat (no mount on a mount's root), rooted,
covered, root_open, fsroot. The walk's theorems (walk_arrives,
walk_arrives_names, files/walk_inv.lean) take the table as a Chain no
CPU writes during the walk, and Boot. For a table that changes:
mount_link under a lock with a release store (a reader's acquire load
of the head sees a whole record), records prepended only; the walk's
statement over a table that grows while it runs (a walk sees some
table between the one at its start and the one at its end, each a
Chain, every one Boot); Boot re-proved for a mount on a directory
that is neither covered nor a mount's root (a FUSE mount on a
directory of the initramfs keeps flat, rooted and covered); boot_one
generalised past one record; and for umount, records removed, which
breaks mroot_for_good and mcov_for_good (vnode_inv.lean: a mount's
words are written once): the record must stay until no walk can
hold it, so an unmounted record is unlinked but freed only when its
root's count says nothing holds it.

Vnode operations that sleep. The ops (vfs.h) are lookup, getattr,
read, readdir, readlink, release; no open, write, create, unlink,
mkdir, rename, setattr, fsync or flush, and a NULL op is the core's
EROFS for a change. The contract: the core passes referenced vnodes
and "no VFS lock"; an op may block and takes no lock above files. As
run today: lookup is called from the walk (vnode.c's vfs_step) with
no lock; getattr (stat, fstat) and readlink with no lock; read and
readdir run inside the file's pos_lock (an adaptive lock, class
file, files/fdcall.lean takes it around the whole call), whose
section bound is the symbolic FILE_MAX (concurrency/LOCKORDER). No
lock is held masked across any op, and no op sleeps today (the
initramfs's are memory copies); the sleeping file_ops are on stream
files with no pos_lock (pipe, tty, /dev/net0, eventfd), each by
sleepq_wait on a word compared under the channel's sleep-queue lock
(scheduler/sleepq.h), with no_lost_wakeup_reader/_writer and
owe_paid proved of eventfd (files/eventfd_inv.lean) and netdev
(files/netdev_step.lean), a signal's sleepq_kick returning
SLEEPQ_INTR and the op ERESTARTSYS (proc/signal.c restarts or
answers EINTR). A FUSE lookup and getattr can sleep as they are
called. A FUSE read or readdir cannot sleep under the pos_lock: an
answer that never comes would make FILE_MAX no bound. The fix is
files-local: for a FUSE file the call takes the position under the
pos_lock and marks it busy, drops the lock, waits on the daemon,
retakes it to advance the position and clear the mark, a second
reader of the same description sleeping on the mark (Linux's
serialisation of one description's reads, kept, and the bound kept).

The vnode count and the walk with a daemon's answers. The count
(files/vnode_inv.lean, vnode_count; vcount_c.lean's _c forms over
the contexts) is unchanged: a FUSE vnode is counted as any other,
and section 2's table holds a reference the way a mount holds its
root. Vnodes are made at mount and never freed today (files/
initramfs.c: node_new, refs 1 kept by the filesystem, ifs_release a
no-op); FUSE makes and frees them at run time, so its node table is
a new emitted program (the pattern is fdtab's and epoll's records).
The walk: files/walk.lean inlines the initramfs's lookup ("the one
filesystem this kernel has"), and the theorem's world is a tree in
memory no CPU writes during the walk (`htree`). A daemon's directory
is the daemon's word, and may change between two lookups or answer
anything. So "arrives where the path names" becomes "arrives where
the daemon's answers name": the world is the sequence of answers the
walk received (each LOOKUP's request and reply recorded), and Names
over that world, which is what the reference kernel guarantees too.
".." stays the core's: a FUSE vnode records the directory it was
looked up from (its parent at that lookup), and ".." never asks the
daemon (LOOKUP of ".." is not sent; Linux's dcache climbs itself). A
cycle the daemon makes (a child named the same node as an ancestor)
ends as any walk does, by the path's length and SYMLINK_MAX.
Trusted: that the daemon's answers are its answers (no more is
claimed); not trusted: their content, checked as in section 2.

The calls a writable filesystem needs, today:

| call                                     | this kernel today                                              |
|------------------------------------------|----------------------------------------------------------------|
| open O_WRONLY or O_RDWR, regular file    | EROFS (vfs.c, file_for_vnode)                                  |
| open O_CREAT of a missing name           | EROFS (where Linux on a read-only root answers EROFS too)      |
| open O_TRUNC of a regular file           | EROFS; EISDIR on a directory                                   |
| write, writev to a regular file          | unreachable (the open refused); EBADF without FILE_WRITE       |
| pread64, pwrite64                        | ENOSYS (absent)                                                |
| truncate, ftruncate                      | ENOSYS                                                         |
| fsync, fdatasync                         | ENOSYS                                                         |
| unlink, unlinkat                         | ENOSYS                                                         |
| mkdir, mkdirat, rmdir                    | ENOSYS                                                         |
| rename, renameat, renameat2              | ENOSYS                                                         |
| link, linkat, symlink, symlinkat         | ENOSYS                                                         |
| mknod, mknodat                           | ENOSYS                                                         |
| chmod, fchmod, fchmodat                  | ENOSYS                                                         |
| chown, fchown, lchown, fchownat          | ENOSYS                                                         |
| utimensat                                | ENOSYS                                                         |
| statfs, fstatfs                          | ENOSYS (go-fuse's loopback and Go's os need it; also a FUSE grain's own STATFS) |
| umask                                    | ENOSYS (the context holds 022, read by nothing)                |
| faccessat W_OK                           | EROFS but on a device                                          |
| mount, umount2                           | ENOSYS                                                         |
| the walk to a parent                     | vfs_lookup_parent exists, no caller; its proof is g6 (PLAN)    |
| ioctl FUSE_DEV_IOC_CLONE                 | ENOTTY (file_ioctl with no op)                                 |

Permissions. There is one user: getuid, geteuid, getgid and getegid
answer 0 (syscall/ABI.md), proc.h "there are no credentials yet",
stat reports uid and gid 0, and open checks no mode bit (faccessat
answers as for root). default_permissions (the kernel checks modes
itself) and allow_other (users other than the mounter may enter) are
both moot: accept them in the data string, as Linux does, and act on
neither; every request's header carries uid 0, gid 0 and the
caller's pid.

/dev/fuse as a device. Device nodes come from the image's manifest
(user/initramfs.manifest); Linux's /dev/fuse is 10:229, the misc
major /dev/net0 already has (10:0), and the character-device table is
indexed by major only (vfs.h's CDEV_MAJOR_MAX; netdev's open refuses
any minor but 0, ENXIO), so major 10's open would dispatch on the
minor. A /dev/fuse open makes a connection (its record outlives
every call, as eventfd's does), not yet mounted: Linux answers a read
before the mount EPERM. Its reads block on the request queue and its
writes are whole replies; a record file (vfs.h's FILE_RECORD: one
write is one record up to PIPE_BUF) is the right shape, but a reply
can be larger than PIPE_BUF (a READ's data up to max_write, 4096 with
BIG_WRITES refused, plus the 16-byte header), and SYS_WRITE_MAX
chunks a write at 256 bytes, so the device's write takes the whole
reply in one copy of its own bound. Poll on /dev/fuse (a poll op and
poll_notify, files/pollwait.h, as netdev's) is wanted by a daemon
that epolls it; none measured does, so it can wait.


4. The judge
------------

test/fuse/run.sh boots a kernel on user/fuse/survey.sh's image with
finit as init and two scenarios with nothing traced: judge-c (minfuse
mounted on /mnt, t_fuse over it with FILE hello) and judge-goloop-min
(goloop -minimal over /tmp/src, a tmpfs directory holding "hello",
t_fuse over it). t_fuse prints one line per call (its return, or -1
and strerror), the lines are compared with test/fuse/expected.txt,
which is the reference kernel's output (`test/fuse/run.sh -linux`,
PASS twice running on 2026-11-16). The cases are section 1.4's: stat
of the root and of the file, a missing name, open, read twice, close,
getdents64 to the end, close, statfs, open for writing with pwrite,
fsync and close, create with write, ftruncate and close, truncate,
chmod, utimensat, rename, unlink, mkdir, rmdir, umount2. judge-c's
lines are a read-only mount's (EROFS for the opens that write, for
create and mkdir; ENOENT for the rest); judge-goloop-min's are a
writable one's (every call succeeds). This kernel passes init no
arguments (start.c's init= takes the image's name only), so finit
with none runs both judge scenarios; on the reference kernel the
script passes them after "--".

On this kernel today it fails, as it must (`test/fuse/run.sh
build/kernel.bin`, 2026-11-16, on 72ed21a's kernel): finit_module
and mkdir answer ENOSYS, there is no /dev/fuse, so minfuse exits at
its open; goloop gets ENOSYS for prctl and statx and then fails at
its open of /dev/fuse; no mount is made and t_fuse never runs.
It stays out of the gate
until the grains below land: nothing in test/boot or test/diff names
it, and it needs the module proxy's Go and the reference image's
fuse.ko, as test/netd does. It joins the gate when a grain's
judge lines are all expected to pass (each grain below names its
lines); the reference kernel's side needs fuse.ko loaded, which
finit does, and our side no module. The harness mounts the same way
on both kernels: the daemons call mount(2) themselves, as root, with
no helper.


5. The grains, and questions for the owner
------------------------------------------

The grains, smallest useful first; each a session's work. The Go
hello server (gohello -direct -minimal) first works after u1e.

u1b (larger model) The mount table after boot. files/mtab.lean's
mount_link under a mount lock (adaptive, class files, a new rank)
with the head published by a release store; prepend only. Proved:
Boot preserved by a mount on a directory that is neither covered nor
a mount's root; walk_arrives and walk_arrives_names restated over a
table that grows during the walk; boot_one generalised to a table of
n records. Emitted: mtab.c as now with the lock's calls. Trusted:
nothing new. No system call yet. Judge: none (proofs; `make` with no
sorry). Waits on nothing.

u1c (larger model) /dev/fuse: the connection and its request queue,
files/fusedev.lean (and _inv, _gen), emitted fusedev.c, trusted
fusedev_prims.h (the record's alloc, the sleep queue's wake, the
copies) as eventfd's and netdev's. A requester queues a request and
sleeps on its own word; the daemon's read takes the oldest queued
request whole (EINVAL under 8192 bytes, EPERM before a mount), the
write of a reply finds the request by unique and wakes its owner;
the last close aborts the connection. Proved: no lost wakeup for a
requester or a reader (eventfd_inv's form); a request answered at
most once (a reply for an answered or abandoned unique is ENOENT);
the abort answers every queued and every read request ENOTCONN;
a fatal signal ends a requester's wait (the request abandoned, its
late reply discarded); the queue bounded by a symbolic
FUSE_REQ_MAX per connection. The manifest's /dev/fuse (chr 10 229)
and major 10's open by minor. Judge: a scenario judge-dev in
test/fuse (open /dev/fuse; a read before a mount EPERM; a read with
a short buffer); not test/diff, whose reference boot loads no module,
so its /dev/fuse does not open. Waits on nothing.

u1d (smaller model) mount(2) and umount2(2) for the kind "fuse" and
"fuse.SUBTYPE" (any other type ENODEV): the data string's fd=,
rootmode=, user_id=, group_id=, max_read=, default_permissions,
allow_other parsed (anything else EINVAL, as 6.12), the descriptor
checked to be an unmounted /dev/fuse (EINVAL otherwise), MS_NOSUID,
MS_NODEV and MS_RDONLY accepted; the mount links a record (u1b) whose
root is node 1, sends INIT and returns; operations wait for INIT's
reply. umount2 (flags 0) aborts the connection and unlinks the
record, EBUSY while a file of the mount is open or a context's cwd
or root is in it; MNT_DETACH refused (EINVAL) at first. Files:
syscall/dispatch.lean's two arms (the slow module: a session's time
is mostly its build), files/fuse_mount.c trusted glue. Judge: a
scenario judge-mount in test/fuse: an unknown type ENODEV, fd= naming
a file that is not /dev/fuse EINVAL, umount2 of a directory that is
not a mount point EINVAL, a mount whose daemon then exits (stat of
its root ENOTCONN, umount2 0). Waits on u1b, u1c.

u1e (larger model) The read-only operations: INIT's negotiation
(section 2: 7.31 offered, flags 0), LOOKUP, GETATTR, OPEN and
RELEASE, READ, OPENDIR, READDIR and RELEASEDIR, STATFS (and the
statfs and fstatfs calls, absent today), FORGET at unmount or not at
all (the table holds its vnodes), as vnode_ops of a filesystem
"fuse": the node table (node ID to vnode, FUSE_NODES_MAX) emitted
and proved (an entry's vnode live while the table names it; a node
ID in the table once); each reply checked (section 2) and EIO on a
failed check; the pos_lock released across the wait (section 3);
zero timeouts, no cache. Judge: judge-c's lines through statfs and
its EROFS lines (a read-only daemon's answers); then gohello's run
on this kernel (Go: needs DirectMount, F_GETPIPE_SZ EINVAL, statx's
ENOSYS survived: to check). Waits on u1d.

u1f (smaller model, two sessions if the dispatcher's build is slow)
Writes: a vnode op open for writing (file_for_vnode's EROFS asked of
the filesystem), WRITE (at most 4096 a request), FLUSH at close,
FSYNC, SETATTR for ftruncate, truncate, chmod, fchmod, fchmodat and
utimensat; and the calls absent today: pread64, pwrite64, truncate,
ftruncate, fsync, fdatasync, chmod, fchmod, fchmodat, utimensat, with
the initramfs answering EROFS. Judge: judge-goloop-min's lines
through utimensat. Waits on u1e.

u1g (larger model) Directory changes: CREATE (open O_CREAT), MKDIR,
UNLINK, RMDIR, RENAME, and the calls: mkdir, mkdirat, rmdir, unlink,
unlinkat, rename, renameat, renameat2 (flags 0 only); a removed
name's vnode left to its references (FORGET when the table drops
it). Waits on g6 (the walk to a parent, proved) and u1f. Judge:
judge-goloop-min whole but its umount2.

u1h (larger model) Unmount proper: a record unlinked while walks may
hold it (freed when its root's count reaches zero), MNT_DETACH, and
the mount table's theorems for a table that shrinks. Judge: both
judge scenarios whole; test/fuse joins the gate.

Questions for the owner, each with a recommendation.

(1) Who mounts: root only, mount(2) directly, no fusermount helper
at first (recommended: there is one user, libfuse as root mounts
directly, and go-fuse does with DirectMount; a go-fuse program that
leaves it unset execs fusermount and fails, measured, so such a
program needs the option or, later, a helper of ours, which needs
AF_UNIX sockets and SCM_RIGHTS, absent here).

(2) INIT: offer protocol 7.31 and no flag, accept replies of minor
23 or more (recommended: every flag refused keeps the kernel's side
to section 2's eleven requests; measured, go-fuse runs with none,
falling back from passthrough, READDIRPLUS and splice). Offering
ASYNC_READ, PARALLEL_DIROPS or MAX_PAGES later is speed, not
function.

(3) No kernel caching at first: daemon timeouts treated as zero, no
name, attribute or page cache, every read a READ (recommended; the
cost is a request per path component and per call, the saving most
of fs/fuse's code and every invalidation question). A consequence to
decide with it: exec and mmap of a file on a FUSE mount read the
file into private pages, or are refused at first (recommended:
refused at first, ENODEV, since exec of a FUSE binary is not asked
for).

(4) Signals: no FUSE_INTERRUPT; a caught signal leaves a request's
waiter waiting, a fatal one ends the wait at once and the late reply
is discarded (recommended: stronger than Linux, whose waiter is
unkillable once the daemon has read the request, measured; and the
daemon's protocol is unchanged).

(5) A writable in-kernel filesystem (a tmpfs): before u1f, after
u1g, or never (recommended: before u1f and after u1e. The owner put a
writable filesystem in the MVP (2026-11-12); u1f and u1g's calls are
the same calls a tmpfs needs, and a tmpfs gives them a target with no
daemon, testable in test/diff against the reference kernel's
writable initramfs, and a /tmp that does not depend on a process
staying alive. A FUSE tmpfs could replace it, at the cost of every
program's temporary files depending on a daemon).

(6) The pos_lock across a daemon's answer: released across the wait
with the position marked busy (recommended, section 3: keeps
FILE_MAX a bound and one description's reads in order), or a second
lock class for FUSE files whose section has no bound.
