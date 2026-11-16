The tmpfs survey (PLAN.md, w2a).

The owner's word of 2026-11-16, about 15:20 UTC: "Yes, in-kernel
tmpfs before FUSE." Earlier (2026-11-12): a writable filesystem is
in the first usable system. A survey, measured on 2026-11-16, with no
kernel change. It covers what the programs this system runs ask of a
writable filesystem, what this kernel has and lacks, the design, the
grains cut and the questions. FUSE's writes (u1f) and directory
changes (u1g) come after the grains below, and reuse their system
calls and vnode operations unchanged (section 4 names which).

How it was measured. Every probe ran on the reference kernel (Alpine
linux-virt 6.12.115 under QEMU -cpu max -smp 2 -m 512M) as part of an
initramfs that test/tmpfs/survey/survey.sh builds. Its init is
test/tmpfs/survey/tinit.c, which mounts a tmpfs on /tmp with no
options, as this kernel's first grain will at boot. survey.rc runs
each case under `strace -f`, writing into /trace on the initramfs so
the traces do not land in the tmpfs being surveyed. calls.py reads
the traces and prints, per case, every call that creates, writes,
truncates, renames, links, removes or changes attributes, with its
flags and errno. The probes are not in the gate:

    busybox  1.36.1 static on musl, allnoconfig plus the applets
             surveyed (sh cp mv rm mkdir rmdir touch ln chmod
             mktemp tee dd sed tar vi ls); user/bin/busybox has few
             of them, so the survey builds its own, as n2a's did
    tmpgo    test/tmpfs/survey/go/tmpgo: os.CreateTemp, Write,
             WriteFile, Rename, MkdirAll, RemoveAll, ReadFile,
             Remove (go1.27.4, static, cgo off)
    t_tmp    test/tmpfs/survey/t_tmp.c: musl's tmpfile and mkstemp,
             then one "t:" line per fact a program relies on
             (section 1.2)

strace is this machine's (6.8, glibc, dynamic), carried into the
image with its libraries as in doc/fuse-survey.md. Every case's
status was 0 except two refusals the probe asked for: the shell's
noclobber, and `rmdir -p` reaching /tmp itself (EBUSY, a mount
point).


1. Measured
-----------

1.1 The writing calls, by program. A flag set is the open's (musl
adds O_LARGEFILE, Go O_CLOEXEC; both omitted here). "=" marks a call
whose answer the program reads: an errno it expects, or a value it
uses.

    program              its writing calls, in order
    -------------------  -----------------------------------------
    sh: echo hi > f      open WRONLY|CREAT|TRUNC 0666; write
    sh: >> f             open WRONLY|CREAT|APPEND 0666
    sh: 1<> f            open RDWR|CREAT 0666
    sh: set -C; > f      open WRONLY|CREAT|EXCL = EEXIST
    sh: cat < f, rm f    open RDONLY; unlink
    cat f > g            (the shell's open above); write
    cp a b               stat both (st_dev, st_ino: "same file");
                         open WRONLY|CREAT|TRUNC 0100644; write
    cp -p a b            as cp; utimensat(times); chown; chmod
    cp -r, cp -a         umask; mkdir; getdents64; as cp -p per
                         file; chmod of the directory last
    mv a b (same fs)     stat b; rename
    mv a /b (other fs)   rename = EXDEV; lstat; open RDONLY; open
                         WRONLY|CREAT|TRUNC; write; utimensat;
                         chown; chmod; unlink a
    rm f                 unlink
    rm -rf d             open RDONLY|DIRECTORY|CLOEXEC;
                         getdents64 to the end; unlink each; rmdir
    mkdir d              mkdir 0777
    mkdir -p a/b/c       umask; mkdir per component, EEXIST taken
    mkdir -m 700 d       mkdir; chmod
    rmdir d, rmdir -p    rmdir per component (EBUSY at /tmp)
    touch f (new)        utimensat(NULL) = ENOENT; open
                         RDWR|CREAT 0666
    touch f (old)        utimensat(NULL)
    touch -c f           utimensat(NULL) = ENOENT, nothing more
    ln a b               link
    ln -s t l            symlink
    ln -sf t l           stat l; unlink l; symlink
    chmod 600 f          chmod
    chmod -R go-w d      open DIRECTORY; getdents64; chmod each
    mktemp, mktemp -p    open RDWR|CREAT|EXCL 0600
    mktemp -d            mkdir 0700
    tee f g              open WRONLY|CREAT|TRUNC each; writev
    tee -a f             open WRONLY|CREAT|APPEND; F_GETFL
    dd of=f              open WRONLY|CREAT|TRUNC; writev
    dd seek=N notrunc    open WRONLY|CREAT; lseek SEEK_CUR; writev
                         past the end (a hole)
    dd seek=N            open WRONLY|CREAT; ftruncate(N); lseek
    sed -i               open RDWR|CREAT|EXCL 0600 (a temporary
                         name beside the file); fchmod; fchown;
                         writev; rename over the original
    tar -cf f            open WRONLY|CREAT|TRUNC; write
    tar -xf f -C d       chdir; mkdir (EEXIST taken); unlink
                         (ENOENT taken); open WRONLY|CREAT|EXCL;
                         write; chown; chmod; utimensat; relative
                         names from the cwd inside the tmpfs
    vi f (:wq)           open WRONLY|CREAT (no TRUNC); write;
                         ftruncate(length written)
    musl tmpfile()       open RDWR|CREAT|EXCL 0600 of a random name;
                         unlink at once; the file used while open
    musl mkstemp()       open RDWR|CREAT|EXCL 0600
    Go os.CreateTemp     openat RDWR|CREAT|EXCL 0600; epoll_ctl ADD
                         = EPERM (a regular file: Go then does
                         blocking writes; any other answer and the
                         poller would own the descriptor)
    Go os.WriteFile      openat WRONLY|CREAT|TRUNC; epoll = EPERM;
                         write
    Go os.Rename         newfstatat(new, AT_SYMLINK_NOFOLLOW);
                         renameat
    Go os.MkdirAll       newfstatat per component up to an existing
                         one; mkdirat per missing one
    Go os.RemoveAll      unlinkat(0) = EISDIR; unlinkat(REMOVEDIR)
                         = ENOTEMPTY; openat(dirfd, name,
                         RDONLY|NOFOLLOW|DIRECTORY); getdents64;
                         unlinkat(dirfd, name, 0 or AT_REMOVEDIR)
                         relative to a directory descriptor
    Go os.ReadFile       openat RDONLY; fstat (st_size sizes the
                         buffer); read to 0
    Go os.Remove         unlinkat(0); on EISDIR, AT_REMOVEDIR

Not used by any program surveyed: O_TMPFILE, renameat2's flags,
fallocate, SEEK_DATA and SEEK_HOLE, fsync and fdatasync, sync,
statfs, mmap of a file, mknod, chown to another owner, pwrite64
(only t_tmp asks), truncate by path (only t_tmp), linkat, symlinkat,
fchmodat. Every path but tar's and Go's RemoveAll is absolute; tar
needs a cwd inside the tmpfs, RemoveAll the *at calls with a
directory descriptor.

1.2 What they rely on, measured by t_tmp on the reference tmpfs, and
who relies on it:

    fact                              reference answer     relied on
    --------------------------------  -------------------  ----------
    st_nlink: new file, new dir       1, 2                 rm -r, find
    st_nlink: dir after a subdir      3                    (ls -l)
    st_nlink after link, unlink       2, 1                 cp -a, tar
    link to a directory               EPERM                -
    st_ino the same after rename      yes                  cp, mv
    st_ino of two names of one file   equal                cp -a, tar
    st_dev, st_ino tell files apart   yes                  cp, mv
    st_size after write               bytes written        Go ReadFile
    st_blocks of 5 bytes, of a hole   8; 8 for 1 MB+3      du only
    /tmp's mode, no option            1777                 mktemp
    write: file mtime, ctime          both up              make, ls
    chmod: ctime up, mtime not        yes                  -
    rename: file ctime up             yes, mtime not       -
    link: ctime up                    yes                  -
    create, unlink: dir mtime, ctime  both up              make
    ftruncate: mtime, ctime           both up              -
    read: atime                       up (relatime: atime  -
                                      was older)
    times in nanoseconds              nonzero tv_nsec      make
    getdents order                    newest first:        none (ls
                                      . .. f e d c b a     sorts)
    d_off                             a cookie per entry,  telldir
                                      not an index
    unlink d, a and create z between  rest continues:      rm -rf,
      two getdents                    f e c b; z unseen    RemoveAll
    unlinked file still open          nlink 0, reads and   tmpfile
                                      writes, st_size
    lseek past the end, write         hole reads zeros;    dd seek
                                      size off + n
    SEEK_DATA 0, SEEK_HOLE 0          1048576, 0           -
    ftruncate shrink, grow; pos       sizes as asked; pos  vi, dd
                                      unchanged
    ftruncate(-1)                     EINVAL               -
    O_APPEND: lseek 0 then write      at the end           sh >>, tee
    pwrite on O_APPEND                at the end (Linux)   -
    mmap MAP_SHARED, store, read      the read sees it;    nobody
                                      a write is seen by   surveyed
                                      the map
    mmap MAP_PRIVATE                  a write before the   nobody
                                      first store seen;    surveyed
                                      the store not
                                      written back
    O_TMPFILE, then linkat by         works                nobody
      /proc/self/fd                                        surveyed
    statfs f_type                     0x01021994, bsize    nobody
                                      4096, namelen 255    surveyed
    open O_CREAT through a dangling   creates the target   -
      symlink; O_EXCL on a link       EEXIST               sh -C

The refusals measured (t_tmp; each a later judge line):

    call                                       answer
    -----------------------------------------  -----------
    rmdir of a non-empty directory             ENOTEMPTY
    unlink of a directory                      EISDIR
    rmdir of a file                            ENOTDIR
    mkdir of an existing name                  EEXIST
    open O_CREAT|O_EXCL of an existing name    EEXIST
    open O_CREAT|O_DIRECTORY                   EINVAL
    open O_TRUNC, O_WRONLY of a directory      EISDIR
    rename a directory under itself            EINVAL
    rename a directory over a non-empty one    ENOTEMPTY
    rename a directory over an empty one       0
    rename a file over a directory             EISDIR
    rename a directory over a file             ENOTDIR
    rename a name to itself                    0
    rename across filesystems                  EXDEV
    renameat2 RENAME_NOREPLACE onto a name     EEXIST
    renameat2 RENAME_EXCHANGE, _WHITEOUT       0, 0
    rmdir of a mount point                     EBUSY
    mount "tmpfs" with an unknown option       EINVAL
    write when a size=64k mount is full        ENOSPC after
                                               exactly 65536
    mkdir, ftruncate(1 MB) when full           0, 0 (no page
                                               charged)

The mount options: size=64k,mode=700 gave statfs f_blocks 16, a root
of mode 700, and ENOSPC on the 17th page written. A mount with no
size= takes half of memory as its limit.

1.3 Through the shell, the first grain's lines. On the reference
kernel `echo hi > /tmp/a; cat /tmp/a; rm /tmp/a` is three calls on
/tmp: open WRONLY|CREAT|TRUNC 0666, the write of "hi\n" (through the
shell's descriptor 1, moved by F_DUPFD_CLOEXEC and restored), the
cat's open RDONLY and read, and unlink.


2. What this kernel has and lacks
---------------------------------

Read in the tree at 4d3e4bd. u1e (FUSE's read-only operations) and
u1b2 (the walk beside a changing table) were taken and had not
landed, so nothing below has changed since u1d.

The vnode operations (files/vfs.h:88-95) are six: lookup, getattr,
read, readdir, readlink, release. There is no create, mkdir, unlink,
rmdir, rename, link, symlink, write or setattr. vfs.h:86 says a NULL
op is "EROFS for a change", but no change op exists to be NULL: every
EROFS is written in the core. These are:

- file_for_vnode (files/vfs.c:236-238): EROFS for a regular file
  opened for writing ("every filesystem is read-only"); EISDIR for a
  directory.
- regfile_write (vfs.c:120-125): EBADF, called unreachable.
- opencall.lean (emitted opencall.c): O_CREAT of a missing name is
  EROFS with no walk to the parent, so Linux's ENOENT (a missing
  parent) and EISDIR (a trailing slash) are EROFS too. O_TRUNC of a
  regular file is EROFS. The mode argument is dropped, and
  opencall_prims.h says "v->mode is fixed when the vnode is made".
- vn_access (files/calls.c:220-229): faccessat W_OK is EROFS except
  on a device.

struct vnode (vfs.h:97-116) has ops, mnt, mode, ino, size, rdev,
nlink, refs, priv, link and mounted. It has no owner, no times and
no lock. vfs_getattr fills dev, ino, nlink, mode, rdev, size, blksize
4096 and blocks size/512, then calls getattr, so every time is 0
today (syscall/ABI.md: "zero times"). `link` is written before the
vnode is reachable and read by the walk with no lock (vfs.h:109). A
tmpfs symlink keeps that rule: its text is written before the name is
linked, and never changed.

Every op assumes a filesystem that does not change, as follows:

- The walk. files/walk.lean inlines the initramfs's lookup
  (Ifs.ifsFindS: "the one filesystem this kernel has"). walk_arrives
  (files/walk_inv.lean:639) and walk_arrives_names (:686) hold under
  `htree`, a tree no CPU writes during the walk ("the initramfs is
  read-only; nothing mounts", walk_inv.lean:24-29), and under
  want_last not 0.
- The walk to the parent. vfs_lookup_parent (vfs.c:481-492, want_last
  false) has no caller and no theorem. That is g6 in PLAN.md
  (1418-1428): cut, not taken; the owner, 2026-11-16: "g6 goes when
  u1b2 has landed its split of the walk's invariant". (Since done:
  parent_arrives, files/parent_inv.lean, the same day; open's
  create and unlink are its first callers, w2b.) Every call
  below that names a new or removed last component (create, mkdir,
  unlink, rmdir, rename, link, symlink) needs it. It also turns
  O_CREAT's EROFS back into Linux's ENOENT and EISDIR (PLAN.md:1731).
- Directory positions. dir_readdir (vfs.c:152-172) keeps f->pos as
  the filesystem's word, opaque to the core: readdir advances it. A
  tmpfs can make it a cookie (section 3) with no change to the core.
- The vnode count. vnode_count (files/vcount_c.lean:1564) is the
  filesystems' own references (`ext`), plus the contexts' root and
  cwd words, the open files' words, the mounts' root and covered
  words, and the references the CPUs hold. freed_unnamed_c (:1584)
  says that at zero nothing names the vnode, and held_live_c and
  named_live_c (:1600, :1613) say a vnode in use is live. The
  initramfs makes every vnode at mount with refs 1, never dropped
  (files/initramfs.c:54-80; ifs_release a no-op), so no count reaches
  zero and lookup's vnode_get is of a live vnode, "read, not proved"
  (files/INVARIANTS.md:1539-1545). files/INVARIANTS.md:1518-1521
  warns: "one whose lookup can hand out a vnode whose count has
  reached zero must itself keep that from racing the release". A
  tmpfs is that filesystem.

The precedent for a structure walks read while it changes is the
mount table after boot (u1b: files/mtabd.lean, mtabd_thm.lean,
mtabd_lin.lean). Its records are a pool of MOUNT_MAX linked at boot.
Only a record's root and covered words change, by exchange under the
mount lock (class files, rank 5, bound MTAB_MAX). The walk is
promised (files/INVARIANTS.md:1108-1140): "Each question it asks of
the table is answered for the table as it is at one instant between
the call and the return", and "the walk arrives where the path names
in the world its own crossings saw, which need not be a table that
ever held". The walk theorem over a changing table is u1b2's, in
flight. A tmpfs directory is asked the same way, one lookup at a
time, so section 3 promises the same in the same words.

The calls a writable filesystem needs, today (syscall/ABI.md;
syscall.h's table; "Everything else is ENOSYS"):

    call                               this kernel today
    ---------------------------------  ---------------------------
    open O_CREAT of a missing name     EROFS
    open O_TRUNC of a regular file     EROFS
    open O_WRONLY, O_RDWR, regular     EROFS
    open O_APPEND                      kept in f->flags, unused
    open O_TMPFILE                     not defined; its O_DIRECTORY
                                       bit with a write mode: EISDIR
    write, writev to a regular file    unreachable (the open)
    pread64, pwrite64                  ENOSYS
    truncate, ftruncate                ENOSYS
    unlink, unlinkat (AT_REMOVEDIR)    ENOSYS
    mkdir, mkdirat, rmdir              ENOSYS
    rename, renameat, renameat2        ENOSYS
    link, linkat, symlink, symlinkat   ENOSYS (F4f: links only in
                                       the image while every
                                       filesystem is read-only)
    chmod, fchmod, fchmodat            ENOSYS
    chown, fchown, lchown, fchownat    ENOSYS
    utimensat                          ENOSYS
    fsync, fdatasync, sync             ENOSYS
    statfs, fstatfs                    ENOSYS
    umask                              ENOSYS (the context holds
                                       022, read by nothing)
    lseek SEEK_DATA, SEEK_HOLE         EINVAL
    fallocate, mknod, mknodat          ENOSYS
    mmap of any file                   EBADF (proc/sys.c:682; ABI.md
                                       "anonymous and private only")
    epoll_ctl ADD of a regular file    EPERM, as Linux (ABI.md: no
                                       poll op); Go relies on it
    mount "tmpfs"                      ENODEV (mountcall.c's
                                       type_kind knows "fuse" only)

File positions and pos_lock. struct file's pos_lock (adaptive, class
file, rank 2, bound FILE_MAX) is taken by the emitted sys_read,
sys_write, sys_getdents64 and sys_lseek around the whole call
(files/fdcall.lean; calls.c:86-96), not for FILE_STREAM files. A
write reaches file_ops.write in chunks of SYS_WRITE_MAX (256 bytes,
files/rw.lean), all inside one pos_lock section. The pos_lock is per
open description. Two descriptions of one tmpfs file share no lock,
so the file's size and pages need a lock of their own (section 3).

The page store. Frames come from the proved frame allocator
(memory_management/page_alloc/frame.lean). frame_alloc(owner) answers
FRAME_NONE when the list is empty and never waits. Owners are a tag
per frame (frame.h:35-48: 1 to 13 in use; /dev/null's MEM_GETFRAMES
census, files/memdev.c:42-61, counts tags 1 to 15). So 14 is free for
a tmpfs file's pages, and 15 for its index frames. m5 (PLAN.md:
6778-6900) keeps USER_FRAME_RESERVE, 64 frames (vm/space.h:182), from
user writes: a fault at or below it is SPACE_FAULT_NOMEM, read under
no lock. Nothing else reserves; kmalloc and frame_alloc fail, and
callers answer ENOMEM. A tmpfs write takes frames as a fault does,
so it applies m5's test.

mmap of a file. The brief has file mmap as a file-backed copy today.
It is not: sys_mmap refuses every non-anonymous mapping, EBADF
(proc/sys.c:682), shared or private. There is no page cache and no
memory object ("No vm path calls into files", files/INVARIANTS.md:
1444-1453; decision 16, the pager split so that neither direction
holds a lock across the call). exec does not need one: it reads the
binary through the vnode's read op into fresh frames (proc/exec.c:
138-149). So a binary written into /tmp can be run as soon as tmpfs
reads work. What MAP_SHARED of a tmpfs file needs is a vm object over
the file's own frames, mapped shared. Its parts are a frame mapped in
two places (frame_share, vm/share.lean, exists), a fault that asks
files for the frame at an offset with no lock of files held (decision
16's interface, not built), truncate unmapping the pages it frees
from every space that maps them (a reverse map: none exists), and
SIGBUS past the end. MAP_PRIVATE of a tmpfs file needs the fault and
a copy at the first store, but no reverse map, if a page later
truncated may stay in a private map as the reference kernel's does
not (Linux keeps the private copy; an unstored page past the new end
is SIGBUS). Weighed: no program surveyed maps a tmpfs file. The
reference kernel never refuses it. Refusing (the EBADF it is today)
is a recorded difference with no measured cost. Programs outside
this survey that would need it: a linker (MAP_PRIVATE of its
inputs), sqlite's -shm (MAP_SHARED), git's packs (MAP_PRIVATE).
Question (1).

mount(2). files/mountcall.c's sys_mount chooses the type by a string
match (type_kind: "fuse", "fuse.X"; anything else ENODEV) and its
body is fuse-shaped (fd=, the connection, rootmode). The registry
(vfs.c:263-268, fs_register and fs_find) serves vfs_mount, and
vfs_init registers initramfs and fuse. A second type takes a
tmpfs_register() in vfs_init, a third arm in type_kind and its own
branch in sys_mount, and an options parser for size=, mode= and
nr_inodes=. That parser is emitted and proved as fuse_opts.lean was:
inside the string, ended. The dispatcher already copies type, source
and data checked. umount2 is generic but for the fuse-only MNT_FORCE
and MNT_EXPIRE. A filesystem is unmountable only with a busy op,
which must be exact against its own lookups. The mount refusals that
stay: a mount on a mount EBUSY (Linux stacks), MOUNT_MAX records
(ENOSPC), MNT_DETACH of a held mount EBUSY (u1h).

The wall clock (s2a). CLOCK_REALTIME is now_ns() + boot_epoch * 1e9
at tick resolution T (proc/sys.c:159-165, clock_ns, static). The
epoch is read from the CMOS clock once at boot. There is no
clock_settime. A timestamp is that value: clock_ns is exported, or
the tmpfs computes it from time/epoch.h's boot_epoch and now_ns().

c26b (the growing descriptor table) is taken, its two proofs landed,
its switch owed. Today a table is FD_MAX 1024 slots, enough for
every program surveyed. No grain below waits on it.


3. The design
-------------

Recommended, with what is emitted and proved and what is trusted.

The node. A tmpfs node is a struct vnode (mnt, mode, ino, size,
nlink, refs, link) with priv pointing at its tmpfs part: the times
(atime, mtime, ctime as seconds and nanoseconds), uid and gid (0, for
chown), a directory's entries or a file's page index, a directory's
parent node, and a per-node data lock. Records come from kmalloc,
like initramfs.c's node_new. Inode numbers come from a per-mount
counter from 1 (the root): 64 bits, never reused, so (st_dev, st_ino)
names one file for the mount's life. The judge prints no inode
number, only equalities, since the reference kernel's are a global
counter.

The directory. Entries are a list in creation order, each a name (at
most NAME_MAX 255), its node, and a cookie: a per-directory counter,
starting at 2, never reused. getdents's position is the cookie, so
readdir answers the live entries in decreasing cookie below the
position, after "." and "..". That is the reference kernel's measured
order, newest first, and its behaviour across a concurrent change:
an entry removed is not answered, one created after the position is
not seen, the rest are answered once. A directory's size is not
compared (Linux's is 20 bytes per entry plus 40, measured 40 and
200; ours may be the same arithmetic, free to match). nlink is 2
plus the subdirectories.

One lock per filesystem for names, recommended over one per
directory. The mount's tmpfs lock (adaptive, a new class tmpfs in
files at rank 6, after mount, so busy may take it) is held by every
lookup's search and by every change of a name: create, mkdir, link,
symlink, unlink, rmdir, rename. Its section is bounded by the longest
directory scan plus rename's ancestor check. That is a symbolic
TMPFS_MAX, over a directory bounded by TMPFS_DIR_MAX entries and a
depth bounded by TMPFS_NODES_MAX, the mount's node limit (nr_inodes).
With one lock, rename needs no two-directory order and its cycle
check is a walk up the parent words under the lock: moving directory
s into d is EINVAL when s is d or an ancestor of d. One lock is the
smaller proof. Its cost is that creates in two directories of one
mount serialise. A lock per directory (Linux's) needs an order for
rename's two (Linux: s_vfs_rename_mutex, then parent before child,
else by address), and the ancestor check under the rename lock.
Question (4).

A racing walk is promised the following, in u1b's words. Each lookup
is answered for the directory as it is at one instant between the
call and the return (the lock's section). A walk arrives where the
path names in the world its own lookups saw, which need not be a tree
that ever held. A walk during which no name of its path changes
arrives where the path names (walk_arrives over the tmpfs's tree).
The walk crosses mounts (u1b) and tmpfs directories alike. So the
statement is u1b2's over a world that changes between questions,
with a second kind of question.

References and freeing. A name is a reference: a node's `ext` (the
filesystem's own in vnode_count) is 1 while nlink > 0 and 0 after.
lookup takes vnode_get on the found node inside the lock's section.
unlink and rmdir decrement nlink, and at 0 drop the filesystem's
reference inside the same section. So no lookup can find a node
whose count can reach zero: the warning of files/INVARIANTS.md:1518
is met by the lock, not by a retry. release (count 1 to 0) frees the
node's frames and record. The theorem to state, in the vcount_c
form:

    tmpfs_freed: a tmpfs node's frames and record are returned
    exactly when its nlink is 0 and its vnode count is 0; that is,
    no directory names it, no open file, context or mount word
    names it, and no CPU holds it. Before then every frame of it
    is owned (tag 14) and reachable from its index.

It follows from vnode_count with ext = (nlink > 0) and freed_unnamed_
c, plus the index's own invariant (below). An unlinked file still
open (tmpfile's case, measured) is then the count's ordinary case.

The file's pages. Each file has a two-level sparse index: a root
frame of 512 slots, each NULL or an index frame of 512 frame
pointers. That is 1 GB a file at most (TMPFS_FILE_MAX, symbolic;
EFBIG past it, as Linux's s_maxbytes is EFBIG). A slot is NULL for a
hole, which reads as zeros. A write takes a frame for each page it
touches that has none, zeroes the parts it does not write, and copies
its chunk. Writing beyond the end leaves the pages between as holes.
ftruncate to a smaller size frees every frame wholly past the new end
and zeroes the tail of the last page. A larger size allocates
nothing. Proved, as a program emitted from tmpfs_pages.lean:

- every frame in an index is owned by this file, once (no frame in
  two slots or two files);
- the frames counted in the mount's charge equal the frames in its
  indexes, so size= is a bound;
- truncate leaves no frame at or past the new end's page;
- a read of a hole is zeros;
- the walk of the index is bounded by two levels.

Running out. A write charges the mount (pages used, under the tmpfs
lock or an atomic counter) before it allocates. At the size= limit
the answer is ENOSPC, as measured. Below the limit, a frame_alloc
that fails, or m5's reserve reached (frame_nfree at or below
USER_FRAME_RESERVE, the same racy read), is ENOMEM to the write. A
short write answers the bytes already written (Linux's rule). mkdir,
symlink and an empty file charge no page, as measured. Nodes are
charged against nr_inodes (default: as Linux, half the memory's pages)
and answer ENOSPC past it. The default size= (question 2): half of
memory, as Linux.

The data lock. Each node has its own lock (adaptive, class tmpnode,
rank 7: after file, under which a write runs, and after tmpfs). It is
held across one whole read, write or truncate of that file, as
pos_lock is across one call, with bound FILE_MAX's form (TMPNODE_MAX,
symbolic). Under it the size is read and written and the index
changed. Frames are taken under it (frame and slab rank below files).
O_APPEND is then atomic as Linux's is: under the node lock the write
sets the position to the size and writes all its chunks before the
lock is released, so two appenders on two descriptions never
interleave. pwrite on O_APPEND writes at the end, as measured (Linux;
POSIX says otherwise). The order pos_lock, then the node lock, never
the reverse. The name lock and the node lock are never held
together, except by ftruncate by path, which takes the name lock only
for the walk.

Timestamps. These follow the rules measured in 1.2, each written
under the lock that changes the thing timed:

- a create sets all three times of the new node and the parent
  directory's mtime and ctime;
- unlink, rmdir and rename set the directories' mtime and ctime and
  the node's ctime;
- link sets the node's ctime and the directory's mtime and ctime;
- write and truncate set the file's mtime and ctime;
- chmod and chown set ctime;
- utimensat sets what it is given (UTIME_NOW, UTIME_OMIT) and ctime;
- read sets atime by relatime's rule (atime not after mtime or ctime,
  or older than a day).

A time is CLOCK_REALTIME at tick resolution, its nanoseconds those of
the clock. A judge compares order ("mtime up"), never values.

Emitted and proved: the directory (tmpfs_dir.lean: lookup, insert,
remove, rename's move and ancestor check, readdir by cookie), the
page index (tmpfs_pages.lean), and their invariants. Each is a
program over a lock's specification, like mtabd's: the directory is
a list of distinct names, each entry's node has nlink equal to its
names (plus 1 and its subdirectories for a directory), the parent
words form a tree rooted at the mount's root, and a cookie is never
reused. The system calls' arms are in syscall/dispatch.lean, each
path checked before its copy (u1d's sites). Trusted, each with an
axiom line in arch/x86_64/INVARIANTS.md: files/tmpfs.c (the fs_ops
and vnode_ops glue, the records' kmalloc, the time stamps), the
options' glue in mountcall.c, and the new core paths in vfs.c and
calls.c that call the new ops.

The vnode operations added, designed once for tmpfs and FUSE (u1f,
u1g). Each takes referenced vnodes and no lock of files, as the six
do:

    create(dir, name, len, mode, excl, &out)  O_CREAT; mknod later
    mkdir(dir, name, len, mode, &out)
    unlink(dir, name, len)                    a non-directory
    rmdir(dir, name, len)
    rename(sdir, sname, slen, ddir, dname, dlen, flags)
    link(v, dir, name, len)
    symlink(dir, name, len, text, tlen, &out)
    write(v, off, buf, n, append, &newoff)    bytes from kernel memory
    setattr(v, valid, attr)                   size, mode, uid/gid,
                                              atime, mtime (FUSE's
                                              SETATTR's valid mask)
    open(v, flags)                            O_TRUNC and the write
                                              mode asked of the fs
    fsync(v)                                  0 for tmpfs
    statfs(m, &st)                            an fs_ops entry

A NULL op is the core's EROFS, as vfs.h already says, so the
initramfs keeps answering EROFS with no code of its own. FUSE's
CREATE, MKDIR, UNLINK, RMDIR, RENAME, LINK, SYMLINK, WRITE, SETATTR,
OPEN, FSYNC and STATFS are these ops' bodies on a FUSE mount.


4. The grains
-------------

Smallest useful first, each a session's work, each with its judge in
test/diff against the reference kernel. Both boots have a tmpfs at
/tmp: ours mounted at boot, the reference kernel's mounted by the
judge program itself when statfs("/tmp") does not answer
TMPFS_MAGIC (a line not printed). So the "t:" lines compare line for
line. The judges are programs under user/, built as their neighbours
are, in the gate.

w2b (larger model) The first: a tmpfs at /tmp at boot, with files
and no directories. It covers:

- the filesystem type "tmpfs" registered;
- arch/x86_64/boot/start.c mounting it on /tmp, which must exist in
  the image (mode 1777, no options);
- the nodes;
- the root directory as an emitted list under the tmpfs lock
  (create, lookup, unlink, readdir by cookie);
- regular files with the page index (write in any page, holes,
  frames tagged 14, freed at the last name and the last reference);
- the ops create, unlink, write and open with O_TRUNC;
- opencall.lean's O_CREAT asking the filesystem's create when the
  parent walk finds the name missing, and file_for_vnode asking open;
- the calls unlink and unlinkat (flags 0);
- the system-call arms and op signatures as section 3, with every op
  this grain does not fill left NULL.

The parent walk is g6's. Until g6, this grain uses vfs_lookup_parent
as it is, unproved, with its trust named in the axiom line and the
walk theorem's want_last hypothesis kept, which g6 discharges.
(2026-11-16: g6 is done, files/parent_inv.lean's parent_arrives, and
w2b landed citing it: files/tmpfs_path.lean.)

Proved: the directory's invariant and tmpfs_freed for a directory of
one level, and the index's invariant. Judge: user/t_tmpfs.c (open
O_CREAT|O_TRUNC, write, read back, O_EXCL's EEXIST, O_APPEND after
lseek 0, a hole read as zeros and its size, an unlinked file still
open, getdents order across an unlink, unlink's ENOENT) and the
shell session's new line:

    echo "t: tmp $(echo hi > /tmp/a; cat /tmp/a; rm /tmp/a; \
    ls /tmp | wc -l)"

which reads "t: tmp hi 0" on both. user/bin/busybox has no rm
today: tools/busybox-build.sh gains CONFIG_RM here (and cp, mv,
rmdir, touch, ln with the grains that make them work), the
manifest's links beside it. Waits on nothing but g6's
statement, not its proof. Serves u1f and u1g unchanged: the op
signatures, opencall's create path and the unlink arms.

w2c (smaller model) The attribute calls: getattr's times from the
wall clock (clock_ns exported), uid and gid; chmod, fchmod, fchmodat,
chown, fchown, lchown, fchownat, utimensat (UTIME_NOW, UTIME_OMIT,
AT_SYMLINK_NOFOLLOW), umask (the context's word, now read by create
and mkdir), truncate, ftruncate (setattr), pread64, pwrite64, fsync
and fdatasync (0), statfs and fstatfs (fs_ops statfs; tmpfs's
f_type, f_blocks, f_bfree, f_files; the initramfs's too). Judge:
t_tmpfs's attribute lines (times "up" in 1.2's table, sizes after
truncate, statfs's type, bsize and namelen). Waits on w2b. Serves u1f
unchanged: setattr's valid mask, write's signature, the calls'
arms.

w2d (larger model) Directories: mkdir, mkdirat, rmdir, unlinkat
AT_REMOVEDIR, nlink of directories, ".." as the parent word, a cwd
and a directory descriptor inside the tmpfs (the *at calls relative
to it: Go's RemoveAll), busy for umount2 of a tmpfs. Proved: the
parent words a tree, rmdir only of an empty directory, a removed
directory's lookups ENOENT while a cwd still holds it (Linux: an
empty listing, lookups ENOENT, create ENOENT). Judge: t_tmpfs's
directory lines (ENOTEMPTY, EISDIR, ENOTDIR, EEXIST, nlink 2 and 3),
and the session's `mkdir -p /tmp/p/q/r; rm -rf /tmp/p` once busybox
carries rm and rmdir. Waits on w2b and on g6 proved.
Serves u1g unchanged: mkdir, rmdir and the unlinkat arm.

w2e (larger model) rename, renameat, renameat2 (flags 0 and
RENAME_NOREPLACE; RENAME_EXCHANGE and _WHITEOUT EINVAL, a recorded
difference), under the one lock, the ancestor check, every refusal
of 1.2's table, EXDEV across mounts. Proved: rename keeps the tree
(no cycle), keeps every other name, and replaces a target atomically
(a lookup of the target name finds the old node or the new, never
neither). Judge: t_tmpfs's rename lines; busybox `sed -i` and `mv`
in the session once carried. Waits on w2d. Serves u1g unchanged.

w2f (smaller model) Links: link, linkat (AT_SYMLINK_FOLLOW; AT_EMPTY_
PATH EINVAL at first), symlink, symlinkat on a tmpfs, the text
written before the name is linked (vfs.h:109's rule kept). This is
F4's ENOSYS calls answered, with EROFS on the initramfs, and F4f's
question (2) settled for a writable filesystem. O_CREAT through a
dangling symlink creating its target (measured) belongs here. Judge:
t_tmpfs's link lines (nlink 2 then 1, the same st_ino, EPERM for a
directory, readlink, lstat's size). Waits on w2b, and on w2d for a
symlink in a subdirectory.

w2g (smaller model) mount(2) of "tmpfs" by a program (the boot mount
of w2b is the same path): the options size=, mode=, nr_inodes=, uid=,
gid= parsed by an emitted parser (tmpfs_opts.lean, its two theorems
as fuse_opts_run's), unknown options EINVAL, a full mount's ENOSPC.
Judge: t_tmpfs's mount lines (1.2's size=64k,mode=700 case: f_blocks
16, ENOSPC after 65536, mkdir when full 0). Waits on w2c (statfs).
Shared with u1d's arms.

Not cut, left to the owner's questions: MAP_SHARED and MAP_PRIVATE
of a tmpfs file (1); a writable / (3); O_TMPFILE (a node made with
nlink 0, and linkat from /proc/self/fd, which this kernel lacks).

The order: w2b, then w2c and w2g beside w2d, then w2e and w2f.
FUSE's u1f follows w2c and u1g follows w2e, each filling ops that
exist. Dependencies outside: g6 (w2b states against it, w2d needs it
proved), u1b2 (the walk theorem over a changing world, which the
tmpfs's promise reuses: w2d's proof waits on it), c26b (none: 1024
descriptors serve), F4's symlink calls (w2f is they).


5. Questions for the owner
--------------------------

Each with a recommendation.

(1) mmap of a tmpfs file, shared or private: in the first cut, or
later. Recommended: later. Keep EBADF as now, recorded in ABI.md as a
difference. No program surveyed maps a file in /tmp. exec reads a
binary by the read op. MAP_SHARED needs the pager interface of
decision 16 and a reverse map for truncate. When a linker, sqlite or
git is asked for, cut MAP_PRIVATE first (the fault and a copy, no
reverse map), then MAP_SHARED.

(2) A size limit by default. Recommended: size= half of memory and
nr_inodes half of memory's pages, as Linux, and m5's reserve applied
to every tmpfs write (ENOMEM below it). Without a limit, one program
filling /tmp would take the frames the kernel's other allocations
answer ENOMEM for.

(3) Whether / becomes writable. Recommended: only /tmp (and /run when
a program asks) as tmpfs mounts, / staying the read-only initramfs.
An overlay of a tmpfs over the initramfs is a union filesystem: copy
up, whiteouts and a second walk at each lookup. That is a larger
grain than all of section 4, and nothing surveyed writes outside
/tmp. A different, smaller answer if / must be writable: unpack the
initramfs into a tmpfs at boot and make that the root (Linux's
rootfs does exactly this). It reuses the tmpfs whole, at the cost of
the image's bytes copied into frames at boot.

(4) One lock per tmpfs, or one per directory. Recommended: one per
filesystem at first (section 3), so rename needs no lock order and
its cycle check is one walk up under one lock. Revisit when a
measured workload contends.

(5) Hard links in the first cut. Recommended: yes, in w2f, after
directories. cp -a, tar and ln use them, measured. The cost is nlink
and one node named twice, which the design carries anyway: ext is
(nlink > 0), and a directory's entries are not unique per node.

(6) Extended attributes, RENAME_EXCHANGE and RENAME_WHITEOUT,
O_TMPFILE, fallocate, SEEK_DATA and SEEK_HOLE. Recommended: refused
at first, each a recorded difference. Extended attributes answer
EOPNOTSUPP (go-fuse's GETXATTR before a write is FUSE's, answered by
the daemon). The rest answer EINVAL, as an unknown flag does. None is
used by a program surveyed. O_TMPFILE is the first to add, being a
node with nlink 0 from the start, which tmpfs_freed already covers.
