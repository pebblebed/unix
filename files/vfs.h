/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The virtual filesystem (files/INVARIANTS.md): vnodes, open files,
 * mounts, and the three tables of operations behind them, each an
 * interface with a contract the INVARIANTS file states and every
 * implementation is listed against. Trusted C (vfs.c), but for the
 * copies between user memory and a file, which are emitted from
 * files/rw.lean (rw.c) with the proof that they stay inside the
 * range the dispatcher checked, and for the references to vnodes and
 * to open files, emitted from files/vnode.lean (vnode.c) with the
 * proof that a vnode's count is its references.
 *
 * Values and errors follow the tree's convention: a count or a
 * pointer-sized result, with an error as ERR(e) = (uint64_t)-e
 * (syscall/syscall.h), tested by IS_ERR. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/adaptive.h"
#include "syscall/syscall.h"

struct vnode;
struct file;
struct mount;
struct fs_type;

/* --- Attributes, as Linux x86_64's struct stat lays them out ------- */

struct kstat {
    uint64_t dev;
    uint64_t ino;
    uint64_t nlink;
    uint32_t mode;
    uint32_t uid;
    uint32_t gid;
    uint32_t pad0;
    uint64_t rdev;
    uint64_t size;
    uint64_t blksize;
    uint64_t blocks;
    uint64_t atime[2];
    uint64_t mtime[2];
    uint64_t ctime[2];
    uint64_t unused[3];
};

/* --- A filesystem's numbers, as Linux x86_64's struct statfs lays
 * them out (120 bytes; statfs(2), fstatfs(2)). fsid is two 32-bit
 * words; flags the ST_* bits. ------------------------------------- */

struct kstatfs {
    uint64_t type;
    uint64_t bsize;
    uint64_t blocks, bfree, bavail;
    uint64_t files, ffree;
    uint32_t fsid[2];
    uint64_t namelen;
    uint64_t frsize;
    uint64_t flags;
    uint64_t spare[4];
};
_Static_assert(sizeof(struct kstatfs) == 120, "struct statfs is 120 bytes");

#define ST_RDONLY       1
#define ST_NOSUID       2
#define ST_NODEV        4
#define ST_NOEXEC       8
#define ST_SYNCHRONOUS  16
#define ST_VALID        32              /* every answer's: f_flags is meaningful */
#define ST_MANDLOCK     64
#define ST_NOATIME      1024
#define ST_NODIRATIME   2048
#define ST_RELATIME     4096
#define ST_NOSYMFOLLOW  0x2000
/* Private to the tmpfs remount request, never returned by statfs. */
#define TMPFS_KEEP_ATIME (1ull << 63)

#define RAMFS_MAGIC         0x858458f6
#define PIPEFS_MAGIC        0x50495045
#define ANON_INODE_FS_MAGIC 0x09041934
#define FUSE_SUPER_MAGIC    0x65735546
#define TMPFS_MAGIC         0x01021994
_Static_assert(sizeof(struct kstat) == 144, "struct stat is 144 bytes on x86_64");

/* The mode's type bits and the types the VFS knows. */
#define S_IFMT   0170000
#define S_IFDIR  0040000
#define S_IFBLK  0060000
#define S_IFCHR  0020000
#define S_IFREG  0100000
#define S_IFIFO  0010000
#define S_IFLNK  0120000
#define S_IFSOCK 0140000
#define S_ISSOCK(m) (((m) & S_IFMT) == S_IFSOCK)
#define S_ISFIFO(m) (((m) & S_IFMT) == S_IFIFO)
#define S_ISDIR(m) (((m) & S_IFMT) == S_IFDIR)
#define S_ISBLK(m) (((m) & S_IFMT) == S_IFBLK)
#define S_ISCHR(m) (((m) & S_IFMT) == S_IFCHR)
#define S_ISREG(m) (((m) & S_IFMT) == S_IFREG)
#define S_ISLNK(m) (((m) & S_IFMT) == S_IFLNK)

/* A directory entry as a filesystem reports it (readdir). */
#define NAME_MAX 255
struct kdirent {
    uint64_t ino;
    uint8_t type;                   /* DT_* (linux_dirent64's d_type) */
    uint8_t namelen;
    char name[NAME_MAX + 1];
};
#define DT_UNKNOWN 0
#define DT_FIFO    1
#define DT_CHR     2
#define DT_DIR     4
#define DT_BLK     6
#define DT_REG     8
#define DT_LNK     10
#define DT_SOCK    12

/* --- vnode_ops: one table per filesystem ---------------------------- */

/* The contract (files/INVARIANTS.md, "vnode_ops"): the core calls an
 * operation holding a reference to every vnode it passes and no VFS
 * lock; the operation may block but takes no lock above the files
 * layer (concurrency/LOCKORDER); it touches no user memory (the
 * buffers are kernel buffers, the copies are rw.c's); `read` fills at
 * most n bytes and returns the count, 0 at the end; `lookup` returns
 * the child with a reference the caller owns, ERR(ENOENT) when there
 * is none; `readdir` reports the entry at *pos and advances *pos, 0
 * at the end, 1 for an entry; `readlink` of a symbolic link copies
 * at most n bytes of its target, no NUL, and returns the count; a
 * NULL operation is the core's default (EROFS for a change, EINVAL
 * otherwise).
 *
 * The operations that change a filesystem (doc/tmpfs-survey.md,
 * section 3: designed once, for the tmpfs and for FUSE, whose
 * CREATE, MKDIR, UNLINK, RMDIR, RENAME, LINK, SYMLINK, WRITE,
 * SETATTR, OPEN, FSYNC and STATFS are these on a FUSE mount). A
 * name is `len` bytes at `name`, 1 to NAME_MAX of them, no slash,
 * neither "." nor "..", kernel memory the caller keeps; a directory
 * argument is a directory the caller holds a reference to; nothing
 * the filesystem is handed is consumed. A filesystem that fills none
 * of them is read-only: the initramfs answers EROFS through the
 * core's default and has no code of its own for it. A mount can be
 * read-only whatever its filesystem fills (struct mount's rdonly: a
 * tmpfs mounted with MS_RDONLY or ro, PLAN.md x-tmpfs-rdonly), and
 * the core then answers EROFS where it answers it for a filesystem
 * with none, and where the reference kernel answers it before the
 * name is looked up (unlink, rmdir, rename), before the lookup too.
 *
 * `create(dir, name, len, mode, excl, &out)`: the regular file
 *   `name` in dir, made with permission bits `mode` where no name
 *   is there, found where one is and excl is false: 0 and *out the
 *   node, of whatever type, with a reference the caller owns.
 *   ERR(EEXIST) where the name is there and excl is true. The search
 *   and the making are one step against every other operation on
 *   the directory: two creates of one name make one file.
 * `mksock`: as mkdir, creating a socket node for AF_UNIX bind.
 * `mkfifo`: as mkdir, creating a named pipe.
 * `mkdir(dir, name, len, mode, &out)`: a new directory; ERR(EEXIST).
 * `unlink(dir, name, len)`: the name, of a node that is not a
 *   directory, out of dir: 0; ERR(ENOENT) when it is not there. The
 *   node lives while a reference to it does (an open file's): its
 *   bytes are given back by `release`.
 * `rmdir(dir, name, len)`: an empty directory's name out of dir.
 * `rename(sdir, sname, slen, ddir, dname, dlen, flags)`: the name
 *   moved, the target replaced in one step; flags 0 or RENAME_NOREPLACE.
 *   Each name is followed by its path's slash or NUL.
 * `link(v, dir, name, len)`: one more name for v; ERR(EEXIST).
 * `symlink(dir, name, len, text, tlen, &out)`: a new symbolic link
 *   whose target is the tlen bytes at text.
 * `write(v, off, buf, n, append, &newoff)`: n bytes of the kernel
 *   buffer into the regular file v at off, or at its end when
 *   append is true: the count taken, at most n, and *newoff the
 *   offset after the last byte taken; an error when none was
 *   (ERR(EFBIG), ERR(ENOSPC), ERR(ENOMEM)). Bytes between the old
 *   end and off read as zeros afterwards. The core calls it with
 *   `lock` held.
 * `setattr(v, valid, attr)`: the attributes `valid` names (FUSE's
 *   SETATTR's mask: size, mode, uid and gid, the two times) set from
 *   attr.
 * `open(v, flags)`: asked at every open of a regular file, flags
 *   the open's (the access mode, O_APPEND, O_TRUNC), after the open
 *   file is made and before a descriptor names it: O_TRUNC empties
 *   the file; an error refuses the open. A filesystem with no
 *   `write` is not asked for a writing open (EROFS).
 * `fsync(v)`: v's bytes and attributes on what backs them.
 * `lock(v)` and `unlock(v)`: a regular file's data lock, which the
 *   core takes after the open file's position lock and holds across
 *   one whole read, write or lseek (files/calls.c, pos_lock), so a
 *   write is one step against every other and an O_APPEND write
 *   lands at the end whole; `read` and `write` are called with it
 *   held where the filesystem has it, and `size` is written under
 *   it. NULL: the filesystem's reads need none.
 *
 * Filled by: the initramfs, the six above and nothing else; the
 * tmpfs (files/tmpfs.c), those and create, unlink, write, open, lock,
 * unlock, setattr, fsync, mkdir, rmdir, link and symlink (PLAN.md,
 * w2f: the core has refused a directory, EPERM, and two mounts,
 * EXDEV, before it asks link; a symlink's text is written before its
 * name, the rule for `link` below); rename on tmpfs (w2e). For a
 * regular file or directory, files/calls.c uses file_ops.fsync
 * first, then vnode_ops.fsync, then success for a memory filesystem
 * with neither. */
struct kattr;
struct frame;
struct reverse_link {
    struct mm *owner;
    struct reverse_link *next, *prev;
    uint64_t seen;
};
struct page_cache {
    struct adaptive *lock;
    struct reverse_link *pending, *live;
    uint64_t epoch, seq, builders;
    bool intent, invalidating;
};

void cache_init(struct vnode *, struct page_cache *, struct adaptive *);
uint64_t cache_publish(uint64_t, uint64_t, uint64_t);
uint64_t cache_action(uint64_t, uint64_t);
uint64_t cache_detach(uint64_t, uint64_t);
void cache_wait(struct page_cache *, uint64_t);
void cache_changed(struct page_cache *);
void cache_wake(struct page_cache *);
void cache_enter(struct page_cache *, struct adaptive *);
void cache_sweep(struct page_cache *, uint64_t, bool, struct frame *);

struct page_info { uint64_t valid; };

struct vnode_ops {
    uint64_t (*page_read)(struct vnode *, struct file *, uint64_t, struct frame *, struct page_info *);
    /* Returns one reference. A NULL result without error is a
     * private hole. The caller holds cache->lock. */
    uint64_t (*page_get)(struct vnode *, uint64_t, bool, struct frame **);
    /* Like page_get, but may drop and retake the lock for IPC.
     * The pager retains the file and rechecks the epoch. */
    uint64_t (*page_fetch)(struct file *, uint64_t, struct frame **);
    uint64_t (*page_map)(struct file *, bool shared, bool write);
    /* For writeback caches, mark a shared writable PTE under mm
     * and the object lock. Unmap and sync run unlocked. The sync
     * interval is in file bytes, exclusive of the upper bound. */
    void (*page_expose)(struct file *, uint64_t);
    void (*page_unmap)(struct file *);
    uint64_t (*page_sync)(struct file *, uint64_t, uint64_t);
    void (*page_dirty)(struct vnode *);
    void (*prepare_growth)(struct vnode *, struct adaptive *);
    bool page_handle; /* retain this open description for page_read */
    uint64_t (*lookup)(struct vnode *dir, const char *name, uint64_t len, struct vnode **out);
    uint64_t (*getattr)(struct vnode *v, struct kstat *st);
    /* n == 0 permits a NULL buffer. noatime suppresses the access
     * timestamp on reads through an O_NOATIME description. */
    uint64_t (*read)(struct vnode *v, uint64_t off, void *buf, uint64_t n, bool noatime);
    uint64_t (*readdir)(struct vnode *dir, uint64_t *pos, struct kdirent *out);
    uint64_t (*readlink)(struct vnode *v, char *buf, uint64_t n);
    void (*release)(struct vnode *v);           /* the last reference was dropped */
    /* A filesystem whose open files are its own (files/fuse_vnops.c:
     * an open and a close are requests, a read needs the open's
     * handle): the file_ops of an open of a regular file and of a
     * directory, in place of the core's two, which forward to `read`
     * and `readdir` above. The tmpfs fills reg_fops with the core's
     * regular file's three bodies and a release of its own (the
     * writer open's count, files/tmpfs.c). Its dir_fops accounts
     * for atime on getdents but not a reverse walk. NULL: the core's.
     * `nodev`: a device node
     * of this filesystem is not a device (EACCES at its open, as
     * Linux's on a mount with MS_NODEV). */
    const struct file_ops *reg_fops;
    const struct file_ops *dir_fops;
    bool nodev;
    uint64_t (*create)(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, bool excl,
                       struct vnode **out);
    uint64_t (*mksock)(struct vnode *, const char *, uint64_t, uint32_t, struct vnode **);
    uint64_t (*mkfifo)(struct vnode *, const char *, uint64_t, uint32_t, struct vnode **);
    uint64_t (*mkdir)(struct vnode *dir, const char *name, uint64_t len, uint32_t mode, struct vnode **out);
    uint64_t (*unlink)(struct vnode *dir, const char *name, uint64_t len);
    uint64_t (*rmdir)(struct vnode *dir, const char *name, uint64_t len);
    uint64_t (*rename)(struct vnode *sdir, const char *sname, uint64_t slen, struct vnode *ddir,
                       const char *dname, uint64_t dlen, uint64_t flags);
    uint64_t (*link)(struct vnode *v, struct vnode *dir, const char *name, uint64_t len);
    uint64_t (*symlink)(struct vnode *dir, const char *name, uint64_t len, const char *text, uint64_t tlen,
                        struct vnode **out);
    uint64_t (*write)(struct vnode *v, uint64_t off, const void *buf, uint64_t n, bool append, uint64_t *newoff);
    uint64_t (*setattr)(struct vnode *v, uint64_t valid, const struct kattr *attr);
    uint64_t (*open)(struct vnode *v, uint64_t flags);
    uint64_t (*fsync)(struct vnode *v);
    void (*lock)(struct vnode *v);
    void (*unlock)(struct vnode *v);
};

/* What setattr sets, as FUSE's SETATTR lays it out (fuse_setattr_in:
 * the mask's bits are its FATTR_*, the same numbers): the permission
 * bits of `mode` (07777; the type is never changed), the owner, the
 * group, the size (a truncation or an extension: bytes past the old
 * size read as zeros), and the two times as given, or as the clock
 * has them now (ATIME_NOW, MTIME_NOW: utimensat's UTIME_NOW and a
 * NULL `times`); KILL_SUIDGID, with UID or GID or alone (chown of a
 * non-directory, whatever ids it names: Linux's ATTR_KILL_SUID and
 * ATTR_KILL_SGID), clears S_ISUID, and S_ISGID where the group may
 * execute. Every setattr is a change of the node's attributes: its
 * ctime is the clock's now (Linux sets ATTR_CTIME with each), and a
 * size's change sets the mtime to it too, even to the size it was
 * (as measured: doc/tmpfs-survey.md, 1.2; user/t_tmpfs.c). The core
 * calls it from files/calls.c (chmod, chown, utimensat, truncate and
 * their kin) with no lock held; the filesystem takes its own. NULL:
 * EROFS. Filled by the tmpfs. */
#define KATTR_MODE         (1u << 0)
#define KATTR_UID          (1u << 1)
#define KATTR_GID          (1u << 2)
#define KATTR_SIZE         (1u << 3)
#define KATTR_ATIME        (1u << 4)
#define KATTR_MTIME        (1u << 5)
#define KATTR_ATIME_NOW    (1u << 7)
#define KATTR_MTIME_NOW    (1u << 8)
#define KATTR_KILL_SUIDGID (1u << 11)
struct kattr {
    uint64_t size;
    uint64_t atime[2];              /* seconds, nanoseconds */
    uint64_t mtime[2];
    uint32_t mode;
    uint32_t uid;
    uint32_t gid;
};

struct vnode {
    struct advisory *locks;        /* flock.c, under mount_lock */
    uint64_t lock_seq;             /* sleepq change counter */
    uint64_t obj_id;
    struct page_cache *cache;
    const struct vnode_ops *ops;
    struct mount *mnt;              /* the mount this vnode belongs to */
    uint32_t mode;                  /* type and permission bits, S_IF* */
    uint32_t pad;
    uint64_t ino;
    uint64_t size;
    uint64_t rdev;                  /* a device's major << 8 | minor (Linux's old encoding suffices) */
    uint64_t nlink;
    uint64_t refs;                  /* references held: by open files, by the fs contexts' root and
                                       cwd, by mounts, and transiently by a path walk; RMW */
    void *priv;                     /* the filesystem's own */
    const char *link;               /* a symbolic link's target, NUL-terminated, at most
                                       PATH_MAX_KERNEL - 1 bytes, and size its length:
                                       written before the vnode is reachable and never
                                       after, its bytes never written (the walk reads it
                                       with no lock); NULL for any other vnode */
    int64_t writecount;             /* writers (+) or executable holds (-), files/wcount.h */
    uint64_t mounted;               /* not zero while a mount covers this vnode: written by
                                       exchange under the mount lock (files/mtabd.c) */
    struct pipe *fifo;              /* fifo.c, under fifo_lock */
};

static inline uint64_t vnode_major(const struct vnode *v) { return (v->rdev >> 8) & 0xfff; }
static inline uint64_t vnode_minor(const struct vnode *v) { return (v->rdev & 0xff) | ((v->rdev >> 12) & 0xfff00); }
static inline uint64_t makedev(uint64_t major, uint64_t minor)
{
    return ((major & 0xfff) << 8) | (minor & 0xff) | ((minor & 0xfff00) << 12);
}

/* files/vnode.c, generated from files/vnode.lean. */
struct vnode *vnode_get(struct vnode *v);   /* one more reference; returns v */
void vnode_put(struct vnode *v);            /* one fewer; release at zero */

/* --- file_ops: one table per kind of open file ---------------------- */

/* The contract (files/INVARIANTS.md, "file_ops"): the core calls an
 * operation holding a reference to the file and, for a positioned
 * file, its position lock; the operation may block (a terminal, a
 * pipe) but holds no VFS lock while it does. User memory access
 * goes through checked copies, including the FUSE clone fd.
 * `read` fills at most n bytes of the kernel buffer and
 * returns the count, 0 at the end; `write` takes at most n and
 * returns the count accepted; `readdir` packs whole linux_dirent64
 * records into the buffer from the file's position and returns the
 * bytes packed, 0 at the end, ERR(EINVAL) when the first does not
 * fit; `ioctl(f, req, arg, buf)` acts on the request with arg as its
 * value and buf the TTY_IOCTL-style structure the dispatcher moved
 * from user memory and will move back (tty_ioctl_len bytes, in the
 * thread's scratch area). FIONREAD only fills four output bytes,
 * copied by file_ioctl. `poll(f)` answers the POLL* events ready at
 * the moment, without waiting (a NULL poll is always readable and
 * writable: a regular file, a directory, the memory devices);
 * `release` runs when the last reference is dropped; a NULL operation is EBADF for read and write, ENOTDIR for
 * readdir, ESPIPE for lseek, ENOTTY for ioctl. The chunk helpers in vfs.c check
 * each count against n and panic on a violation. */
struct record_msg;
struct sock_ops;
struct file_ops {
    uint64_t (*open)(struct file *f);                 /* after the object is made; may refuse */
    uint64_t (*read)(struct file *f, void *buf, uint64_t n);
    uint64_t (*write)(struct file *f, const void *buf, uint64_t n);
    uint64_t (*fsync)(struct file *f, bool datasync); /* when sync needs the open handle */
    uint64_t (*truncate)(struct file *f, uint64_t len); /* when ftruncate carries the open handle */
    uint64_t (*readdir)(struct file *f, void *buf, uint64_t n);
    uint64_t (*lseek)(struct file *f, uint64_t off, uint64_t whence);
    uint64_t (*ioctl)(struct file *f, uint64_t req, uint64_t arg, void *buf);
    uint64_t (*poll)(struct file *f);                 /* the POLL* events ready now; NULL: always IN and OUT */
    void (*release)(struct file *f);
    uint64_t (*gen)(struct file *f);                  /* the event generation (below); NULL: none */
    bool staged_read;                                 /* after the first chunk, read only drains this call's stage */
    /* A record file's messages (FILE_RECORD, below). */
    bool batch_write;                                 /* flush staged pages at msg_max or end of input */
    bool gather_write;                                /* gather plain writes over PIPE_BUF as one record */
    uint64_t msg_max;                                 /* the most bytes of one message: 1..RECORD_MSG_MAX */
    uint64_t msg_toolong;                             /* the answer to a writev that gathers more */
    uint64_t (*write_msg)(struct file *f, const struct record_msg *m);
                                                      /* a gathered message staged in frames, when
                                                         msg_max > RECORD_SCRATCH; as write's answer */
    const struct sock_ops *sock;                      /* a socket's family operations (files/sock.h);
                                                         NULL: the file is not a socket */
    /* A file read by pieces of its own (files/rw.lean's peek and commit;
       a pipe's read end: its buffers' pieces, files/pipe2.lean): the next
       at most k bytes of the current piece, `off` into it, with `want`
       still wanted by the call, into buf; *end when they end the piece;
       may wait only when `first`. NULL: every piece one read. */
    uint64_t (*peek)(struct file *f, void *buf, uint64_t off, uint64_t k, uint64_t want,
                     uint64_t first, uint64_t *end);
    void (*commit)(struct file *f, uint64_t n);       /* the piece just copied out, n bytes */
    /* A call's bracket (a pipe's call mutex, both ends'), and a write's
       copy in that faulted, n bytes of the call left. NULL: none, EFAULT. */
    void (*call_begin)(struct file *f);
    void (*call_end)(struct file *f);
    uint64_t (*write_fault)(struct file *f, uint64_t n);
};

/* A gathered writev's message when it is longer than the thread's
 * scratch stage (RECORD_SCRATCH bytes, the exec buffer's pack): its
 * n bytes in frames, byte i at part[i / RECORD_PART][i % RECORD_PART],
 * each part but the last full (files/netdev_glue.c, record_*). */
#define RECORD_SCRATCH 2048
#define RECORD_PART    4096                           /* FRAME_SIZE */
#define RECORD_PARTS   ((RECORD_MSG_MAX + RECORD_PART - 1) / RECORD_PART)
struct record_msg {
    uint64_t n;
    const uint8_t *part[RECORD_PARTS];
};
/* A multi-piece plain write to a gather_write file (netdev_glue.c). */
void record_begin(struct file *f, uint64_t n);
uint64_t record_append(struct file *f, const void *buf, uint64_t k);
uint64_t record_end(struct file *f, uint64_t n, uint64_t ret);

/* len bytes of m from byte off to dst, off + len <= m->n. */
static inline void record_msg_copy(void *dst, const struct record_msg *m, uint64_t off, uint64_t len)
{
    uint8_t *d = dst;
    while (len != 0) {
        uint64_t k = RECORD_PART - off % RECORD_PART;
        if (k > len)
            k = len;
        for (uint64_t i = 0; i < k; i++)
            d[i] = m->part[off / RECORD_PART][off % RECORD_PART + i];
        d += k;
        off += k;
        len -= k;
    }
}

/* `gen(f)` is for epoll's edge-triggered registrations
 * (files/epoll.lean): a count that goes up, before the poll queue is
 * notified, at every event that can make `poll(f)` answer an event
 * it did not: a pipe end's wait word, an eventfd's, the terminal's
 * readers'. A file with none is reported once when armed and never
 * again by an edge. */

/* poll's events and bound are syscall/syscall.h's (the dispatcher
 * names POLL_MAX_FDS, which is FD_MAX). */

/* Open-file flags: the O_* bits of the ABI (syscall/syscall.h) and,
 * above them, the kernel's own. The two modes are derived from the
 * access mode at open as Linux derives them, by (flags + 1) &
 * O_ACCMODE: O_RDONLY reads, O_WRONLY writes, O_RDWR both, and the
 * fourth value, 3, neither (a descriptor for ioctl and fstat alone),
 * as does O_PATH, which POSIX's O_EXEC and O_SEARCH are on Linux. A
 * read on a file without FILE_READ, or a write without FILE_WRITE,
 * is EBADF (files/calls.c). */
#define FILE_READ    (UINT64_C(1) << 40)  /* opened for reading */
#define FILE_WRITE   (UINT64_C(1) << 41)  /* opened for writing */
#define FILE_STREAM  (UINT64_C(1) << 42)  /* no position: a character device or pipe; the position lock is not taken */
#define FILE_RECORD  (UINT64_C(1) << 43)  /* a call's bytes are one record: a write of up to PIPE_BUF is handed
                                             to the file's write in one piece, as a pipe's, and a writev's
                                             iovecs are gathered into one message of at most its ops'
                                             msg_max, handed to write (or write_msg) once
                                             (syscall/dispatch.lean, `gather`; files/netdev_glue.c) */
#define FILE_WHOLE   (UINT64_C(1) << 44)  /* a read's bytes count whole or not at all: a copy out that faults
                                             part way is EFAULT, nothing counted (an eventfd's count;
                                             files/vfs.c, file_read_keep) */
#define FILE_MODES(flags) ((((flags) + 1) & O_ACCMODE) << 40)   /* FILE_READ | FILE_WRITE as the access mode says */

struct file {
    struct vnode *flock_v;         /* pin until file_free or LOCK_UN */
    const struct file_ops *ops;
    struct vnode *v;                /* NULL for a pipe */
    uint64_t flags;                 /* O_ACCMODE, O_NONBLOCK, O_APPEND, O_NOATIME and FILE_* */
    uint64_t refs;                  /* descriptors naming it across tables, plus callers inside an
                                       operation; RMW; freed at zero */
    struct adaptive pos_lock;       /* class file: the position, held across one read, write, readdir
                                       or lseek of a positioned file */
    uint64_t pos;
    void *priv;                     /* the operations' own */
    uint64_t serial;                /* which open file this is, among all ever made: set once by
                                       file_new, never zero, never reused (2^64 files). An epoll
                                       registration keeps it to tell a descriptor that still names
                                       its file from one closed and opened again (files/epoll.lean) */
};

/* files/vnode.c, generated from files/vnode.lean. */
struct file *file_get(struct file *f);
void file_put(struct file *f);
struct fdtable;
void file_close_put(struct fdtable *t, struct file *f);
/* Open vnode v with flags into a new file whose operations are the
 * vnode type's (a regular file's and a directory's forward to the
 * vnode's ops, a character device uses the cdev table and a block
 * device uses blkdev_ops). One reference,
 * the caller's; the file holds one of its own to v until its last
 * put. */
uint64_t file_open_vnode(struct vnode *v, uint64_t flags, struct file **out);
/* The vnode of a file the caller holds, with a reference for the
 * caller; NULL for a file over none. */
struct vnode *file_vnode_get(struct file *f);
/* A file over its own operations and no vnode (a pipe end); vfs.c. */
struct file *file_new(const struct file_ops *ops, uint64_t flags, void *priv);
/* The core's operations of a regular file's open (files/vfs.c), for a
 * filesystem that fills reg_fops to add a release of its own (the
 * tmpfs's, files/tmpfs.c: the writer open's count): the same read,
 * write and lseek over the vnode's operations at the file's position
 * (the caller's pread64 or pwrite64 offset where the calling thread
 * has one), the bodies file_for_vnode's own table holds. */
uint64_t vfs_regfile_read(struct file *f, void *buf, uint64_t n);
uint64_t vfs_regfile_write(struct file *f, const void *buf, uint64_t n);
uint64_t vfs_regfile_lseek(struct file *f, uint64_t off, uint64_t whence);

/* Staged writes (files/rw.lean, vfs.c and syscall/ucopy.c).
 * file_stages_write is nonzero for a pipe end (FILE_STREAM and
 * no vnode, as only pipe_create makes such a file,
 * file_for_vnode's file gaining its vnode before any descriptor names
 * it), a named FIFO, a record file or a batched file. All take the
 * same stage. file_write_stage: file_write_chunk over the bytes of the frame
 * fr, k <= PIPE_BUF, handed to the file's write as one piece, or
 * batched or gathered as one record above PIPE_BUF. The
 * count accepted, at most k, or 0 with *err the error. Neither takes
 * a lock of the files layer before the write itself; the frame is the
 * caller's. vfs_copy_in_stage: k bytes at user address p into the
 * frame's first k, k <= PIPE_BUF; the bytes not copied. */
struct frame;
uint64_t file_stages_write(struct file *f);
/* All regular file operations use this offset for reads and writes.
 * The thread's own offset for positioned I/O, else &f->pos under pos_lock. */
void file_save_cookie(struct file *f);
uint64_t *file_pos_word(struct file *f);
uint64_t file_write_stage(struct file *f, struct frame *fr, uint64_t k, uint64_t n, uint64_t *err);
uint64_t vfs_copy_in_stage(struct frame *fr, uint64_t p, uint64_t n);

/* --- fs_ops and mounts ---------------------------------------------- */

/* The caller owns the saved data string (empty for absent data)
 * until the hook returns. stflags is the ST_* translation of flags. */
struct mount_options {
    const char *data;
    uint64_t len, stflags;
    bool have_src, subtype;
};

/* The contract (files/INVARIANTS.md, "fs_ops"): `mount` builds the
 * filesystem over the source it is given and returns its root vnode
 * with one reference, the mount's; every vnode it makes has `mnt` the
 * record it was given, and its root's ".." is the root. `busy` is
 * asked by an unmount under the mount lock, when no walk can cross
 * into the mount: not zero while any vnode of the mount has a
 * reference beyond the filesystem's own, the mount's one to its root
 * and the unmounter's one to its root; it must be exact against the
 * filesystem's own lookups (the only way a walk already inside
 * reaches another vnode), does not block on anything a user program
 * answers, and may take only locks concurrency/LOCKORDER puts after
 * the mount lock. NULL: the filesystem is never unmounted (EBUSY).
 * `unmount` runs after a mount is unpublished and its references put,
 * with no lock held: nothing references a vnode of the mount but the
 * filesystem, which frees what `mount` made. NULL: nothing to free.
 * `statfs` answers statfs(2) and fstatfs(2) of `v`, a vnode of a
 * mount of the filesystem that the caller holds (so the mount stays):
 * it fills what it knows of *st, which vfs_statfs zeroed, and may
 * block (FUSE asks its daemon, naming v's node, as the reference
 * kernel's super_operations.statfs names its dentry). vfs_statfs
 * then sets frsize to bsize where it is 0 and adds ST_VALID, as
 * Linux's statfs_by_dentry. NULL: ENOSYS, Linux's answer for a
 * filesystem with none. */
struct fs_ops {
    /* Optional syscall hooks borrow the held target or its mount.
     * Only types with user_mount participate in fs_find_user.
     * expire can veto removal. sync follows any force_unmount before busy. */
    uint64_t (*user_mount)(struct vnode *at, const struct mount_options *opts);
    uint64_t (*remount)(struct mount *m, const struct mount_options *opts);
    uint64_t (*expire)(struct mount *m);
    void (*sync)(struct mount *m);
    void (*force_unmount)(struct mount *m);
    uint64_t (*mount)(struct mount *m, const void *source, uint64_t source_len, struct vnode **root);
    uint64_t (*busy)(struct mount *m);
    void (*unmount)(struct mount *m);
    uint64_t (*statfs)(struct vnode *v, struct kstatfs *st);
};

struct fs_type {
    const char *name;
    const struct fs_ops *ops;
    bool subtype;                   /* also accepts name.<nonempty> */
    bool no_cover;                  /* directories lack stable cover points */
    struct fs_type *next;
};

/* A mount record. The records are a pool of MOUNT_MAX, linked into
 * the table's list once, at boot, and never unlinked or freed: a
 * record's address is a record for the kernel's life (files/vfs.c).
 * `root` and `covered` are NULL in a record that is free or claimed
 * and not yet published; they are written by exchange under the
 * mount lock (files/mtabd.c; the root mount's by mount_make at boot),
 * and read with no lock by files/mtab.c's two readers. */
#define MOUNT_MAX 8                 /* mounts at one time, the root mount among them */
struct mount {
    char root_name[NAME_MAX + 1];   /* covered root child, under mount_lock */
    const struct fs_type *fs;
    struct vnode *root;             /* the filesystem's root; one reference */
    struct vnode *covered;          /* the vnode this mount covers, NULL for the root mount */
    uint64_t dev;                   /* st_dev for the vnodes of this mount */
    struct mount *next;             /* the pool's list: written at boot only */
    void *priv;
    uint64_t state;                 /* 0 free, 1 claimed (mount_alloc's compare-and-swap) */
    uint64_t expire;                /* MNT_EXPIRE mark, cleared by a walk into the mount */
    uint64_t rdonly;                /* not 0: the mount refuses every change, EROFS (MS_RDONLY,
                                       the data's ro); 0 by mount_alloc, written by the
                                       filesystem's mount before the record is published,
                                       and after that only by a remount under the mount lock
                                       (a tmpfs's, files/tmpfs.c's tmpfs_remount, by the
                                       protocol of files/INVARIANTS.md, "A tmpfs's remount") */
};

/* Whether v's mount refuses every change: the core asks it where it
 * answers EROFS for a filesystem with no operation to change v (vfs.c,
 * calls.c), each at the place the reference kernel's mnt_want_write
 * or sb_rdonly answers. A vnode with no mount (a pipe's, a socket's)
 * is not on one. */
static inline bool vnode_rdonly(const struct vnode *v)
{
    return v->mnt != NULL && v->mnt->rdonly != 0;
}

/* A regular file can implement write through its open handle. */
static inline bool vnode_can_write(const struct vnode *v)
{
    return v->ops->write != NULL || (v->ops->reg_fops != NULL && v->ops->reg_fops->write != NULL);
}

void fs_register(struct fs_type *fs);
uint64_t fs_find_user(const char *name, const struct fs_type **out, bool *subtype);
/* Mount filesystem `fs` over `source` at the root of the namespace
 * (`at` NULL: the first mount, at boot) or over the vnode `at`, which
 * the caller holds and keeps. Over a vnode: ENOSPC with MOUNT_MAX
 * mounts, the filesystem's own refusal, EBUSY where `at` is a
 * mount's root (so a second mount on one directory is refused: the
 * reference kernel stacks) or is covered already. */
uint64_t vfs_mount(const char *fs, const void *source, uint64_t source_len, struct vnode *at);
/* Unmount the mount whose root is `root`, which the caller holds;
 * the caller's reference is consumed whatever the answer. EINVAL
 * where `root` is no mount's root or is the root mount's; EBUSY
 * while the filesystem says a vnode of the mount is referenced
 * (fs_ops.busy; the reference kernel's rule for umount2 with no
 * flag). */
uint64_t vfs_umount(struct vnode *root);
uint64_t vfs_pivot(struct vnode *old, struct vnode *next, struct vnode *put);
void mount_remember(struct vnode *at, const char *path);
struct vnode *mount_child(struct vnode *dir, const char *name, uint64_t len);
struct vnode *vfs_root(void);       /* the namespace's root, one reference */
/* files/vnode.c, generated from files/vnode.lean: a mount of fs over
 * `at`, holding a reference to `at` and the filesystem's to its
 * root, or NULL with *err the refusal; and a mount's root and the
 * vnode it covers, each with a reference for the caller (NULL where
 * the word is: the root mount covers nothing). These three are the
 * boot's: of a record whose words are written once, by mount_make,
 * never unmounted, and so read with no lock; files/vfs.c calls them
 * for the root mount only (mount_covered_get has no caller). A mount
 * made after boot is files/mtabd.c's (mount_add, mount_remove,
 * mount_down, mount_up: files/mtab_prims.h, files/vnode_prims.h). */
struct mount *mount_make(const struct fs_type *fs, const void *source, uint64_t source_len, struct vnode *at,
                         uint64_t *err);
struct vnode *mount_root_get(struct mount *m);
struct vnode *mount_covered_get(struct mount *m);

/* --- Character devices ---------------------------------------------- */

#define CDEV_MAJOR_MAX 256
void cdev_register(uint64_t major, const struct file_ops *ops);

/* --- Path resolution ------------------------------------------------ */

/* files/vnode.c, generated from files/vnode.lean: one component down
 * from dir, whose reference is consumed, to *out with one reference;
 * and a path from start, whose reference is consumed, to *out with
 * one reference (with want_last false: to the last component's
 * parent, the name through `name` and `namelen`), root the caller's,
 * borrowed. An error leaves no reference. The walk follows symbolic
 * links: one that is not the path's last component, or is before a
 * slash, always; the last one where `follow` says; at most
 * SYMLINK_MAX (40) in one walk, the next is ELOOP. A link's target
 * is read from the root where it is absolute and from the directory
 * the link is in where it is not. Only umount2 preserves expiry marks. */
struct credentials;
bool cred_in_group(const struct credentials *c, uint32_t gid);
uint64_t vfs_dac(const struct credentials *c, const struct kstat *st, unsigned want);
uint64_t vfs_may(struct vnode *v, unsigned want, bool real);
uint64_t vfs_walk_step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out);
uint64_t vfs_search_step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out);
uint64_t vfs_step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out);
uint64_t vfs_walk(struct vnode *start, struct vnode *root, const char *path, bool want_last, bool follow,
                  struct vnode **out, const char **name, uint64_t *namelen, bool umount);

#define PATH_MAX_KERNEL 256         /* EXEC_STR_MAX: a path the dispatcher copies in; the AT_*
                                       flags are syscall/syscall.h's */

/* Resolve path, absolute or relative to `start` (a directory vnode;
 * NULL: the caller's cwd), to a vnode with one reference. A symbolic
 * link that is the last component is followed when `follow` is true
 * and answered itself when it is false (each call's choice: PLAN.md,
 * F4f); links elsewhere in the path as vfs_walk says. */
uint64_t vfs_lookup(struct vnode *start, const char *path, bool follow, struct vnode **out);
/* umount2's walk must leave MNT_EXPIRE's mark alone. */
uint64_t vfs_lookup_umount(const char *path, bool follow, struct vnode **out);
/* The same from the namespace's root, for the kernel's own opens at
 * boot (no group). */
uint64_t vfs_lookup_root(const char *path, bool follow, struct vnode **out);
/* The same, but returns the parent directory and the final
 * component's name, for calls that act on the name. */
uint64_t vfs_lookup_parent(struct vnode *start, const char *path, struct vnode **dir,
                           const char **name, uint64_t *namelen);
/* The path of a directory vnode from the root, NUL-terminated, into
 * buf of n bytes: the length with the NUL, or ERR(ERANGE). */
uint64_t vfs_path_of(struct vnode *v, char *buf, uint64_t n);

/* --- Operations on open files, the file layer's core ----------------- */

uint64_t vfs_getattr(struct vnode *v, struct kstat *st);
/* statfs(2) of v, which the caller holds: *st zeroed, then its
 * filesystem's fs_ops.statfs (ENOSYS when it has none), then frsize
 * and ST_VALID as Linux's statfs_by_dentry. */
uint64_t vfs_statfs(struct vnode *v, struct kstatfs *st);

/* Register the filesystems and devices (before the root mount), and,
 * after it, make the descriptor table the boot exercise's bare user
 * threads (no group) share: the console on 0, 1 and 2 (files/calls.c). */
void vfs_init(void);
void vfs_bare_init(void);
