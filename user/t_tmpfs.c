/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The tmpfs judge (PLAN.md, w2b; doc/tmpfs-survey.md, sections 1.2
 * and 4): the differential test (test/diff/run.sh, syscall/ABI.md)
 * of regular files in the root directory of a tmpfs at /tmp. Hosted
 * C against musl 1.2.5, run as init on the reference kernel and on
 * this one; no typed input.
 *
 * This kernel mounts a tmpfs on /tmp at boot. On the reference
 * kernel the program mounts one itself when /tmp is not a mount of
 * its own (its st_dev is the root's: the root there is rootfs, a
 * tmpfs too, but mounted by the kernel with strict atimes, where a
 * tmpfs mounted by mount(2) has relatime's, as this kernel's has); a
 * line not printed. Then one "t: " line a fact,
 * nothing in it that differs by design: equalities, counts and
 * errno names, never an inode number, a device number, a time or an
 * address.
 *
 * The calls made on /tmp in the first part are only w2b's: open and openat
 * with O_CREAT, O_EXCL, O_TRUNC, O_APPEND and the three access
 * modes (O_DIRECTORY to open /tmp itself and for its refusal with
 * O_CREAT), read, write, writev, lseek, close, dup, fstat, stat,
 * lstat, getdents64, unlink and unlinkat with flags 0, and for the
 * longest names openat, newfstatat and unlinkat relative to a
 * descriptor of /tmp. No
 * directory is made in that part, nothing is renamed or linked and
 * no file is mapped. The attribute calls (PLAN.md,
 * w2c) come after, in a part of their own: chmod, fchmod, fchmodat,
 * chown, fchown, lchown, fchownat, utimensat, umask, truncate,
 * ftruncate, pread64, pwrite64, fsync and fdatasync, and the times
 * each call sets. The directory calls follow (w2d): nested mkdir and
 * mkdirat, rmdir and AT_REMOVEDIR, link counts, dirfds and a removed
 * cwd, parent references kept through both nodes' removal, and 256
 * orphaned ancestors released at the deepest directory's last close.
 * A time is never printed, only whether it moved
 * ("up": later than before the call; the calls are a nap of a few
 * ticks apart, so a time set by a call is later than one set before
 * it), or a value utimensat gave.
 *
 * The frames: this kernel's own count (/dev/null's MEM_GETFRAMES,
 * files/mem.h; the reference kernel answers ENOTTY) shows that a
 * file's pages are held while it is unlinked and open, are back at
 * the last close, and are back after O_TRUNC. The lines print
 * whether that held on the kernel that can be asked, and 1 on the
 * reference kernel, as user/t_oom.c's do. Every file made is
 * unlinked, so the last listing is empty. It ends by sleeping, so
 * neither kernel has an init exit to react to.
 *
 * A line's calls are made in the order its arguments are written:
 * the tree's compiler (clang) evaluates them left to right, and
 * both kernels run the one binary. */
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>

#define PG 4096l
#define MB (1l << 20)
#define TMPFS_MAGIC 0x01021994l

static const char *en(int e)
{
    static char other[24];
    switch (e) {
    case 0: return "0";
    case ENOENT: return "ENOENT";
    case EEXIST: return "EEXIST";
    case EISDIR: return "EISDIR";
    case ENOTDIR: return "ENOTDIR";
    case EINVAL: return "EINVAL";
    case EBADF: return "EBADF";
    case ENAMETOOLONG: return "ENAMETOOLONG";
    case EBUSY: return "EBUSY";
    case EROFS: return "EROFS";
    case ENOSYS: return "ENOSYS";
    case EPERM: return "EPERM";
    case EACCES: return "EACCES";
    case ENOSPC: return "ENOSPC";
    case ENOMEM: return "ENOMEM";
    case EFBIG: return "EFBIG";
    case ENOTEMPTY: return "ENOTEMPTY";
    case ESPIPE: return "ESPIPE";
    case EFAULT: return "EFAULT";
    }
    snprintf(other, sizeof other, "errno %d", e);
    return other;
}

/* "ok" for a call that answered r >= 0, else its errno's name. */
static const char *res(long r)
{
    return r >= 0 ? "ok" : en(errno);
}

/* An open that is closed again at once: "ok" or the errno's name. */
static const char *op(const char *path, int flags)
{
    int fd = open(path, flags, 0644);
    int e = errno;
    if (fd >= 0)
        close(fd);
    errno = e;
    return res(fd);
}

/* The same, of a name in the directory d. */
static const char *opat(int d, const char *name, int flags)
{
    int fd = openat(d, name, flags, 0644);
    int e = errno;
    if (fd >= 0)
        close(fd);
    errno = e;
    return res(fd);
}

/* All n bytes written (a short write is carried on), or -1. */
static long wr_all(int fd, const void *p, long n)
{
    long done = 0;
    while (done < n) {
        long w = write(fd, (const char *)p + done, (size_t)(n - done));
        if (w <= 0)
            return -1;
        done += w;
    }
    return done;
}

/* Up to n bytes read, until the end (a short read is carried on). */
static long rd_all(int fd, void *p, long n)
{
    long done = 0;
    while (done < n) {
        long r = read(fd, (char *)p + done, (size_t)(n - done));
        if (r < 0)
            return -1;
        if (r == 0)
            break;
        done += r;
    }
    return done;
}

/* The file made or emptied, holding s. */
static int put(const char *path, const char *s)
{
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0)
        return -1;
    long w = wr_all(fd, s, (long)strlen(s));
    close(fd);
    return w < 0 ? -1 : 0;
}

/* The file's bytes as a string a line can carry: a zero byte is
 * '.', anything else unprintable '?'. "<errno>" when it cannot be
 * opened. */
static const char *text(const char *path)
{
    static char buf[128];
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        snprintf(buf, sizeof buf, "<%s>", en(errno));
        return buf;
    }
    long n = rd_all(fd, buf, sizeof buf - 1);
    close(fd);
    if (n < 0)
        n = 0;
    for (long i = 0; i < n; i++)
        if (buf[i] == 0)
            buf[i] = '.';
        else if (buf[i] < ' ' || buf[i] > '~')
            buf[i] = '?';
    buf[n] = 0;
    return buf;
}

static long size_of(const char *path)
{
    struct stat s;
    return stat(path, &s) == 0 ? (long)s.st_size : -1;
}

static const char *kind(mode_t m)
{
    return S_ISREG(m) ? "regular" : S_ISDIR(m) ? "directory" : "other";
}

/* The bytes [off, off + n) of the descriptor's file are all zero:
 * read from there in pieces of 64 KB. */
static int zeros(int fd, long off, long n)
{
    static char buf[65536];
    if (lseek(fd, off, SEEK_SET) != off)
        return 0;
    while (n > 0) {
        long want = n < (long)sizeof buf ? n : (long)sizeof buf;
        long r = rd_all(fd, buf, want);
        if (r != want)
            return 0;
        for (long i = 0; i < r; i++)
            if (buf[i] != 0)
                return 0;
        n -= r;
    }
    return 1;
}

/* getdents64's record (the kernel's; musl's struct dirent is the
 * same layout, but the call here is the raw one). */
struct ent {
    uint64_t d_ino;
    int64_t d_off;
    unsigned short d_reclen;
    unsigned char d_type;
    char d_name[];
};
#define DT_DIR_ 4
#define DT_REG_ 8

/* One getdents64 of cap bytes: its names appended to out, each
 * after a space; the answer returned. *reg and *dir count the
 * regular files and the directories among them. */
static long some(int fd, unsigned long cap, char *out, int *reg, int *dir)
{
    static char buf[4096];
    long n = syscall(SYS_getdents64, fd, buf, cap);
    for (long o = 0; o < n;) {
        struct ent *d = (struct ent *)(buf + o);
        strcat(out, " ");
        strcat(out, d->d_name);
        if (reg != NULL && d->d_type == DT_REG_)
            ++*reg;
        if (dir != NULL && d->d_type == DT_DIR_)
            ++*dir;
        o += d->d_reclen;
    }
    return n;
}

/* The names from the descriptor's position to the end, cap bytes a
 * call. */
static const char *rest(int fd, unsigned long cap)
{
    static char out[1024];
    out[0] = 0;
    while (some(fd, cap, out, NULL, NULL) > 0)
        ;
    return out[0] ? out : " (none)";
}

/* How many names /tmp holds besides "." and "..". */
static int names_in_tmp(void)
{
    static char buf[4096];
    int fd = open("/tmp", O_RDONLY | O_DIRECTORY), c = 0;
    long n;
    if (fd < 0)
        return -1;
    while ((n = syscall(SYS_getdents64, fd, buf, sizeof buf)) > 0)
        for (long o = 0; o < n;) {
            struct ent *d = (struct ent *)(buf + o);
            if (strcmp(d->d_name, ".") != 0 && strcmp(d->d_name, "..") != 0)
                c++;
            o += d->d_reclen;
        }
    close(fd);
    return c;
}

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: this kernel's count of its frames */
#define MEM_FRAMES_WORDS 19
/* This kernel's free frames, or -1 on the reference kernel (ENOTTY).
 * Free means free: frame_nfree with the frames the boot exercise's
 * threads hold for an instant given back (user/t_frames.c). */
static long free_frames(void)
{
    unsigned long w[MEM_FRAMES_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    long r = fd >= 0 && ioctl(fd, MEM_GETFRAMES, w) == 0 ? (long)(w[0] + w[3]) : -1;
    if (fd >= 0)
        close(fd);
    return r;
}

/* The byte at offset i of the patterned files. */
static unsigned char pat(long i)
{
    return (unsigned char)(i * 7 + (i >> 8) * 13 + (i >> 16) + 1);
}

#define ODD 307201l                     /* the size of the file written in odd pieces */
static unsigned char odd_w[ODD], odd_r[ODD];
static char page[4096];

/* A nap of a few of this kernel's ticks (T = 10 ms), so that a time
 * a call sets is later than every one set before it. */
static void nap(void)
{
    struct timespec t = { 0, 30000000 };
    nanosleep(&t, NULL);
}

/* The three times of a path or a descriptor, and whether each moved
 * since the last look. */
static struct timespec ta, tm, tc;
static int later(struct timespec a, struct timespec b)
{
    return b.tv_sec > a.tv_sec || (b.tv_sec == a.tv_sec && b.tv_nsec > a.tv_nsec);
}
static void look(const struct stat *x)
{
    ta = x->st_atim;
    tm = x->st_mtim;
    tc = x->st_ctim;
}
static const char *moved(const struct stat *x)
{
    static char out[48];
    snprintf(out, sizeof out, "atime %s, mtime %s, ctime %s", later(ta, x->st_atim) ? "up" : "kept",
             later(tm, x->st_mtim) ? "up" : "kept", later(tc, x->st_ctim) ? "up" : "kept");
    look(x);
    return out;
}
static const char *moved_p(const char *path)
{
    struct stat x;
    if (stat(path, &x) != 0)
        return en(errno);
    return moved(&x);
}
static void look_p(const char *path)
{
    struct stat x;
    if (stat(path, &x) == 0)
        look(&x);
}
static long blocks_of(const char *path)
{
    struct stat x;
    return stat(path, &x) == 0 ? (long)x.st_blocks : -1;
}
static unsigned mode_of(const char *path)
{
    struct stat x;
    return stat(path, &x) == 0 ? (unsigned)(x.st_mode & 07777) : 0;
}
static const char *ids_of(const char *path)
{
    static char out[32];
    struct stat x;
    if (stat(path, &x) != 0)
        return en(errno);
    snprintf(out, sizeof out, "%u:%u", (unsigned)x.st_uid, (unsigned)x.st_gid);
    return out;
}

/* Directories (PLAN.md, w2d): each line is also a reference-Linux
 * measurement, including the lifetime of an unlinked cwd and dirfd. */
static void directories(void)
{
    struct stat a = {0}, b = {0};
    int root = open("/tmp", O_RDONLY | O_DIRECTORY);
    mode_t mask = umask(0027);
    printf("t: mkdir: %s", res(mkdir("/tmp/tree", 0777)));
    stat("/tmp/tree", &a);
    printf("; mode %04o, nlink %ld; again %s\n", (unsigned)(a.st_mode & 07777),
           (long)a.st_nlink, res(mkdir("/tmp/tree", 0700)));
    umask(mask);
    int d = open("/tmp/tree", O_RDONLY | O_DIRECTORY);
    printf("t: mkdirat: %s", res(mkdirat(d, "child/", 0755)));
    fstat(d, &a);
    stat("/tmp/tree/child", &b);
    printf("; parent nlink %ld, child nlink %ld; dotdot same %d\n", (long)a.st_nlink,
           (long)b.st_nlink, stat("/tmp/tree/child/..", &b) == 0 && a.st_ino == b.st_ino);
    int c = openat(d, "child", O_RDONLY | O_DIRECTORY);
    printf("t: chdir nested: %s\n", res(chdir("/tmp/tree/child")));
    printf("t: directory listing:%s\n", rest(d, 4096));
    char buf[256];
    long n = syscall(SYS_getdents64, c, buf, sizeof buf);
    int parent_ino = 0;
    for (long off = 0; off < n;) {
        struct ent *e = (struct ent *)(buf + off);
        if (strcmp(e->d_name, "..") == 0)
            parent_ino = e->d_ino == a.st_ino;
        off += e->d_reclen;
    }
    printf("t: getdents dotdot inode is parent's %d\n", parent_ino);
    printf("t: rmdir nonempty: %s; unlink directory: %s\n", res(rmdir("/tmp/tree")), res(unlink("/tmp/tree/child")));
    int f = openat(c, "file", O_RDWR | O_CREAT | O_EXCL, 0600);
    printf("t: file under directory: %s; rmdir full: %s; rmdir file: %s\n", res(f),
           res(unlinkat(d, "child", AT_REMOVEDIR)), res(rmdir("/tmp/tree/child/file")));
    close(f);
    printf("t: unlinkat child file: %s; rmdir empty child: %s\n", res(unlinkat(c, "file", 0)),
           res(unlinkat(d, "child/", AT_REMOVEDIR)));
    fstat(d, &a);
    fstat(c, &b);
    printf("t: after rmdir: parent nlink %ld, held child nlink %ld; lookup %s; create %s\n",
           (long)a.st_nlink, (long)b.st_nlink, opat(c, "file", O_RDONLY), opat(c, "new", O_CREAT | O_RDWR));
    lseek(c, 0, SEEK_SET);
    printf("t: removed directory listing:%s\n", rest(c, 4096));
    printf("t: removed cwd: dotdot %s", res(stat("..", &b)));
    printf("; parent same %d; create %s", a.st_ino == b.st_ino, op("new", O_CREAT | O_WRONLY));
    printf("; chdir dotdot %s\n", res(chdir("..")));
    chdir("/tmp");
    printf("t: zero-extended AT_FDCWD: mkdirat %s; unlinkat %s\n",
           res(syscall(SYS_mkdirat, (unsigned)AT_FDCWD, "signed-dirfd", 0700)),
           res(syscall(SYS_unlinkat, (unsigned)AT_FDCWD, "signed-dirfd", AT_REMOVEDIR)));
    printf("t: remove held parent: %s", res(rmdir("/tmp/tree")));
    printf("; held parent's dotdot %s\n", opat(d, "..", O_DIRECTORY));
    close(d);
    printf("t: removed child keeps removed parent: %s", res(fstatat(c, "..", &b, 0)));
    printf("; parent nlink %ld; grandparent %s\n", (long)b.st_nlink, opat(c, "../..", O_DIRECTORY));
    close(c);                                      /* finally releases both orphaned parent references */

    put("/tmp/file", "x");
    printf("t: mkdir errors: file %s; file parent %s; missing parent %s; empty %s\n",
           res(mkdir("/tmp/file", 0700)), res(mkdir("/tmp/file/x", 0700)),
           res(mkdir("/tmp/missing/x", 0700)), res(mkdir("", 0700)));
    printf("t: mkdir dots: root %s; dot %s; dotdot %s\n", res(mkdir("/", 0700)),
           res(mkdir("/tmp/.", 0700)), res(mkdir("/tmp/..", 0700)));
    printf("t: rmdir errors: missing %s; file slash %s; empty %s; dot %s; dotdot %s\n",
           res(rmdir("/tmp/missing/")), res(rmdir("/tmp/file/")), res(rmdir("")),
           res(rmdir("/tmp/.")), res(rmdir("/tmp/..")));
    printf("t: rmdir mounts: root %s; tmp %s; tmp slash %s\n", res(rmdir("/")),
           res(rmdir("/tmp")), res(unlinkat(root, ".", AT_REMOVEDIR)));
    printf("t: directory at errors: bad dirfd %s; absolute ignores dirfd %s; flags %s\n",
           res(mkdirat(99, "x", 0700)), res(mkdirat(99, "/tmp/absolute", 0700)),
           res(unlinkat(root, "file", AT_REMOVEDIR | 1)));
    rmdir("/tmp/absolute");
    printf("t: directory path faults: mkdir %s; mkdirat %s; rmdir %s\n",
           res(syscall(SYS_mkdir, (void *)-1, 0700)),
           res(syscall(SYS_mkdirat, root, (void *)-1, 0700)), res(syscall(SYS_rmdir, (void *)-1)));
    char longname[257];
    memset(longname, 'q', sizeof longname - 1);
    longname[sizeof longname - 1] = 0;
    printf("t: directory long name: mkdirat %s; rmdir %s\n", res(mkdirat(root, longname, 0700)),
           res(unlinkat(root, longname, AT_REMOVEDIR)));
    unlink("/tmp/file");
    mask = umask(0);
    mkdir("/tmp/modes", 07777);
    printf("t: mkdir special bits: %04o", mode_of("/tmp/modes"));
    chown("/tmp/modes", 0, 123);
    chmod("/tmp/modes", 02775);
    mkdir("/tmp/modes/sub", 0755);
    stat("/tmp/modes/sub", &a);
    printf("; setgid child mode %04o, gid %u", (unsigned)(a.st_mode & 07777), (unsigned)a.st_gid);
    f = open("/tmp/modes/file", O_CREAT | O_RDWR, 0600);
    fstat(f, &a);
    printf("; file gid %u\n", (unsigned)a.st_gid);
    close(f);
    unlink("/tmp/modes/file");
    rmdir("/tmp/modes/sub");
    rmdir("/tmp/modes");
    umask(mask);
    /* Keep only the deepest directory open, remove every name back
     * to /tmp, then release the whole orphaned parent chain. Paths
     * are relative to dirfds, so their depth is not PATH_MAX's. */
    enum { DEPTH = 256 };
    int chain[DEPTH + 1], made = 0, removed = 0;
    chain[0] = dup(root);
    for (; made < DEPTH; made++) {
        if (mkdirat(chain[made], "deep", 0700) != 0)
            break;
        chain[made + 1] = openat(chain[made], "deep", O_RDONLY | O_DIRECTORY);
        if (chain[made + 1] < 0)
            break;
    }
    for (int i = made - 1; i >= 0; i--) {
        removed += unlinkat(chain[i], "deep", AT_REMOVEDIR) == 0;
        close(chain[i]);
    }
    int released = close(chain[made]) == 0;
    printf("t: deep directories: made %d, removed %d, last close %d\n", made, removed, released);
    close(root);
}

/* Use syscall 85 directly since libc can implement creat with open. */
static void creat_error(const char *what, const char *path)
{
    int fd = syscall(SYS_creat, path, 0600);
    printf("t: creat %s: %s\n", what, res(fd));
    if (fd >= 0)
        close(fd);
}

static void creat_cases(void)
{
    const char *path = "/tmp/created";
    struct stat before = {0}, after = {0};
    char c;
    mode_t mask = umask(0027);
    int fd = syscall(SYS_creat, path, 0xdeadbeeffffff000UL | 01766);
    printf("t: creat new: %s\n", res(fd));
    umask(mask);
    int flags = fcntl(fd, F_GETFL);
    printf("t: creat mode %04o, write-only %d, create/truncate bits %d\n",
           mode_of(path), (flags & O_ACCMODE) == O_WRONLY, flags & (O_CREAT | O_TRUNC));
    printf("t: creat read %s, write %ld\n", res(read(fd, &c, 1)), (long)write(fd, "x", 1));
    printf("t: creat fstat %s\n", res(fstat(fd, &before)));
    close(fd);

    fd = syscall(SYS_creat, path, 0600);
    printf("t: creat existing: %s\n", res(fd));
    printf("t: creat fstat %s\n", res(fstat(fd, &after)));
    printf("t: creat size %ld to %ld, same inode %d, mode %04o\n",
           (long)before.st_size, (long)after.st_size,
           before.st_dev == after.st_dev && before.st_ino == after.st_ino,
           (unsigned)(after.st_mode & 07777));
    close(fd);

    creat_error("directory", "/tmp");
    creat_error("bad pointer", (const char *)-1L);
    creat_error("empty", "");
    creat_error("missing parent", "/tmp/absent/file");
    creat_error("trailing slash", "/tmp/absent/");

    printf("t: creat symlink setup %s\n", res(symlink("target", "/tmp/dangling")));
    fd = syscall(SYS_creat, "/tmp/dangling", 0644);
    printf("t: creat dangling: %s, target mode %04o\n", res(fd), mode_of("/tmp/target"));
    close(fd);
    unlink("/tmp/dangling");
    unlink("/tmp/target");

    printf("t: creat remount ro %s\n", res(mount("tmpfs", "/tmp", "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    creat_error("read-only existing", path);
    creat_error("read-only missing", "/tmp/absent");
    printf("t: creat remount rw %s\n", res(mount("tmpfs", "/tmp", "tmpfs", MS_REMOUNT, 0)));
    unlink(path);
}

/* Use a file already present in the chosen directory so that a
 * fallback to the cwd cannot pass for a real directory descriptor. */
static void at_width(const char *kind, unsigned long d)
{
    struct stat st;
    char buf[8];
    long f = syscall(SYS_openat, d, "base", O_RDONLY, 0);
    printf("t: at %s open %s stat %s access %s access2 %s\n", kind, res(f),
           res(syscall(SYS_newfstatat, d, "base", &st, 0)),
           res(syscall(SYS_faccessat, d, "base", F_OK)),
           res(syscall(SYS_faccessat2, d, "base", F_OK, 0)));
    if (f >= 0)
        close(f);
    printf("t: at %s empty stat %s null times %s\n", kind,
           res(syscall(SYS_newfstatat, d, "", &st, AT_EMPTY_PATH)),
           res(syscall(SYS_utimensat, d, NULL, NULL, 0)));
    printf("t: at %s chmod %s chown %s times %s\n", kind,
           res(syscall(SYS_fchmodat, d, "base", 0600)),
           res(syscall(SYS_fchownat, d, "base", 0, 0, 0)),
           res(syscall(SYS_utimensat, d, "base", NULL, 0)));
    printf("t: at %s mkdir %s fifo %s symlink %s\n", kind,
           res(syscall(SYS_mkdirat, d, "sub", 0700)),
           res(syscall(SYS_mknodat, d, "fifo", S_IFIFO | 0600, 0)),
           res(syscall(SYS_symlinkat, "base", d, "sym")));
    long n = syscall(SYS_readlinkat, d, "sym", buf, sizeof buf);
    printf("t: at %s readlink %d link %s\n", kind, n == 4 && !memcmp(buf, "base", 4),
           res(syscall(SYS_linkat, d, "base", d, "hard", 0)));
    printf("t: at %s rename %s\n", kind, res(syscall(SYS_renameat, d, "hard", d, "one")));
    printf("t: at %s rename2 %s\n", kind, res(syscall(SYS_renameat2, d, "one", d, "two", 0)));
    printf("t: at %s unlink %s %s %s rmdir %s\n", kind,
           res(syscall(SYS_unlinkat, d, "two", 0)), res(syscall(SYS_unlinkat, d, "sym", 0)),
           res(syscall(SYS_unlinkat, d, "fifo", 0)), res(syscall(SYS_unlinkat, d, "sub", AT_REMOVEDIR)));
}

static void dirfd_width(void)
{
    chdir("/tmp");
    mkdir("at", 0700);
    int d = open("at", O_RDONLY | O_DIRECTORY);
    close(openat(d, "base", O_CREAT | O_RDWR, 0600));
    at_width("dir", (1UL << 32) | d);
    printf("t: at fchdir %s\n", res(syscall(SYS_fchdir, (1UL << 32) | d)));
    at_width("signed", (unsigned long)AT_FDCWD);
    at_width("zero", 0xffffff9cUL);
    at_width("high", (1UL << 32) | 0xffffff9cUL);
    unlink("base");
    chdir("/tmp");
    close(d);
    rmdir("at");
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    struct stat r0, t0;
    if (stat("/", &r0) == 0 && stat("/tmp", &t0) == 0 && r0.st_dev == t0.st_dev)
        mount("tmpfs", "/tmp", "tmpfs", 0, 0);

    struct stat s, s2;
    char b[64];
    long r;
    int fd, fd2, e;

    /* The directory at the start. */
    printf("t: /tmp is a %s\n", stat("/tmp", &s) == 0 ? kind(s.st_mode) : en(errno));
    fd = open("/tmp", O_RDONLY | O_DIRECTORY);
    printf("t: at the start it lists:%s\n", rest(fd, 4096));
    close(fd);

    /* A new file: made, written, measured, read back. */
    fd = open("/tmp/a", O_WRONLY | O_CREAT | O_TRUNC, 0644);
    printf("t: open O_WRONLY|O_CREAT|O_TRUNC of a new name: %s\n", res(fd));
    printf("t: write of 6 bytes: %ld\n", (long)write(fd, "hello\n", 6));
    memset(&s, 0, sizeof s);
    r = fstat(fd, &s);
    printf("t: fstat: %s, size %ld, nlink %ld, a %s file\n", res(r), (long)s.st_size, (long)s.st_nlink, kind(s.st_mode));
    memset(&s2, 0, sizeof s2);
    r = stat("/tmp/a", &s2);
    printf("t: stat: %s, size %ld, nlink %ld, the same file %d\n", res(r), (long)s2.st_size, (long)s2.st_nlink,
           s2.st_ino == s.st_ino && s2.st_dev == s.st_dev);
    memset(&s2, 0, sizeof s2);
    r = lstat("/tmp/a", &s2);
    printf("t: lstat: %s, size %ld, a %s file, the same file %d\n", res(r), (long)s2.st_size, kind(s2.st_mode),
           s2.st_ino == s.st_ino && s2.st_dev == s.st_dev);
    errno = 0;
    r = read(fd, b, sizeof b);
    printf("t: read from an O_WRONLY descriptor: %ld %s\n", r, en(errno));
    printf("t: close: %d\n", close(fd));
    ino_t a_ino = s.st_ino;

    fd = open("/tmp/a", O_RDONLY);
    memset(b, 0, sizeof b);
    r = read(fd, b, sizeof b);
    printf("t: open O_RDONLY: %s; read of 64: %ld, \"hello\\n\" %d\n", res(fd), r, memcmp(b, "hello\n", 7) == 0);
    printf("t: read at the end: %ld\n", (long)read(fd, b, sizeof b));
    printf("t: lseek SEEK_END 0: %ld, SEEK_CUR -2: %ld\n", (long)lseek(fd, 0, SEEK_END), (long)lseek(fd, -2, SEEK_CUR));
    memset(b, 0, sizeof b);
    r = read(fd, b, sizeof b);
    printf("t: read from there: %ld, \"o\\n\" %d\n", r, memcmp(b, "o\n", 3) == 0);
    printf("t: lseek SEEK_SET 100: %ld; read past the end: %ld\n", (long)lseek(fd, 100, SEEK_SET), (long)read(fd, b, sizeof b));
    errno = 0;
    r = lseek(fd, -1, SEEK_SET);
    printf("t: lseek SEEK_SET -1: %ld %s\n", r, en(errno));
    lseek(fd, 2, SEEK_SET);
    printf("t: lseek SEEK_SET 2, then a read of 3: %ld; the position after: %ld\n", (long)read(fd, b, 3), (long)lseek(fd, 0, SEEK_CUR));
    errno = 0;
    r = write(fd, "x", 1);
    printf("t: write to an O_RDONLY descriptor: %ld %s\n", r, en(errno));
    printf("t: the file is as it was %d\n", strcmp(text("/tmp/a"), "hello?") == 0);
    close(fd);

    /* The existing name: O_CREAT opens it, a write in the middle
     * keeps the rest, O_TRUNC empties it. */
    fd = open("/tmp/a", O_RDWR | O_CREAT, 0600);
    memset(&s, 0, sizeof s);
    fstat(fd, &s);
    printf("t: open O_RDWR|O_CREAT of the existing name: %s, size %ld, the same file %d\n", res(fd), (long)s.st_size, s.st_ino == a_ino);
    lseek(fd, 1, SEEK_SET);
    printf("t: a write of 2 at 1: %ld; size %ld; it reads %s\n", (long)write(fd, "EY", 2), size_of("/tmp/a"), text("/tmp/a"));
    lseek(fd, 0, SEEK_SET);
    printf("t: through the same descriptor, read back: %ld\n", (long)read(fd, b, 4));
    fd2 = open("/tmp/a", O_WRONLY | O_TRUNC);
    memset(&s, 0, sizeof s);
    fstat(fd2, &s);
    printf("t: open O_WRONLY|O_TRUNC: %s, size %ld, the same file %d\n", res(fd2), (long)s.st_size, s.st_ino == a_ino);
    memset(&s, 0, sizeof s);
    fstat(fd, &s);
    printf("t: the descriptor opened before sees size %ld, reads %ld at its position %ld\n", (long)s.st_size, (long)read(fd, b, 4),
           (long)lseek(fd, 0, SEEK_CUR));
    printf("t: its write of 2 there: %ld; size %ld; it reads %s\n", (long)write(fd, "xy", 2), size_of("/tmp/a"), text("/tmp/a"));
    close(fd);
    close(fd2);
    printf("t: open O_WRONLY|O_CREAT|O_TRUNC of the existing name: %s; size %ld\n", op("/tmp/a", O_WRONLY | O_CREAT | O_TRUNC), size_of("/tmp/a"));
    printf("t: open O_RDWR|O_TRUNC of a file of 3: %s; size %ld\n", (put("/tmp/a", "abc"), op("/tmp/a", O_RDWR | O_TRUNC)), size_of("/tmp/a"));

    /* The refusals of open. */
    put("/tmp/a", "abc");
    printf("t: open O_CREAT|O_EXCL of an existing name: %s; its size still %ld\n", op("/tmp/a", O_RDWR | O_CREAT | O_EXCL), size_of("/tmp/a"));
    printf("t: open O_CREAT|O_EXCL|O_TRUNC of it: %s; its size still %ld\n", op("/tmp/a", O_WRONLY | O_CREAT | O_EXCL | O_TRUNC), size_of("/tmp/a"));
    printf("t: open O_CREAT|O_EXCL of a new name: %s; size %ld\n", op("/tmp/b", O_RDWR | O_CREAT | O_EXCL), size_of("/tmp/b"));
    printf("t: and once more: %s\n", op("/tmp/b", O_RDWR | O_CREAT | O_EXCL));
    printf("t: open O_RDONLY of a missing name: %s; O_WRONLY: %s; O_WRONLY|O_TRUNC: %s\n", op("/tmp/none", O_RDONLY), op("/tmp/none", O_WRONLY),
           op("/tmp/none", O_WRONLY | O_TRUNC));
    printf("t: open O_CREAT|O_DIRECTORY of a new name: %s; the name after: %s\n", op("/tmp/new", O_RDONLY | O_CREAT | O_DIRECTORY),
           res(stat("/tmp/new", &s)));
    printf("t: open O_CREAT|O_DIRECTORY of a file: %s\n", op("/tmp/a", O_RDONLY | O_CREAT | O_DIRECTORY));
    printf("t: open O_CREAT under a missing parent: %s; O_CREAT|O_EXCL: %s\n", op("/tmp/nodir/x", O_WRONLY | O_CREAT),
           op("/tmp/nodir/x", O_WRONLY | O_CREAT | O_EXCL));
    printf("t: open O_CREAT under a file: %s; with no O_CREAT: %s\n", op("/tmp/a/x", O_WRONLY | O_CREAT), op("/tmp/a/x", O_RDONLY));
    printf("t: open O_CREAT of a new name with a slash after: %s; the name after: %s\n", op("/tmp/x/", O_WRONLY | O_CREAT), res(stat("/tmp/x", &s)));
    printf("t: open O_CREAT|O_EXCL of a new name with a slash after: %s\n", op("/tmp/x/", O_WRONLY | O_CREAT | O_EXCL));
    printf("t: open of a file with a slash after: %s; O_CREAT: %s\n", op("/tmp/a/", O_RDONLY), op("/tmp/a/", O_WRONLY | O_CREAT));
    printf("t: open of /tmp O_WRONLY|O_TRUNC: %s; O_WRONLY: %s; O_RDWR: %s; O_RDONLY|O_TRUNC: %s\n", op("/tmp", O_WRONLY | O_TRUNC),
           op("/tmp", O_WRONLY), op("/tmp", O_RDWR), op("/tmp", O_RDONLY | O_TRUNC));
    printf("t: open of /tmp O_RDONLY|O_CREAT: %s; O_WRONLY|O_CREAT: %s; O_RDONLY|O_CREAT|O_EXCL: %s\n", op("/tmp", O_RDONLY | O_CREAT),
           op("/tmp", O_WRONLY | O_CREAT), op("/tmp", O_RDONLY | O_CREAT | O_EXCL));
    fd = (int)syscall(SYS_openat, AT_FDCWD, "/tmp/b", O_WRONLY | O_CREAT | O_TRUNC, 0644);
    printf("t: openat AT_FDCWD O_WRONLY|O_CREAT|O_TRUNC: %s; write %ld; size %ld\n", res(fd), (long)write(fd, "at", 2), size_of("/tmp/b"));
    close(fd);

    /* Names: 255 bytes is the longest. Relative to a descriptor of
     * /tmp, since a whole path is at most 255 bytes on this kernel
     * (syscall/ABI.md), which "/tmp/" before such a name passes. */
    {
        static char n255[255 + 1], n256[256 + 1];
        int d = open("/tmp", O_RDONLY | O_DIRECTORY);
        memset(n255, 'n', 255);
        memset(n256, 'n', 256);
        printf("t: a name of 255 bytes: O_CREAT|O_EXCL %s, again %s", opat(d, n255, O_WRONLY | O_CREAT | O_EXCL),
               opat(d, n255, O_WRONLY | O_CREAT | O_EXCL));
        printf(", stat %s", res(fstatat(d, n255, &s, 0)));
        printf(", unlink %s", res(unlinkat(d, n255, 0)));
        printf(", stat %s\n", res(fstatat(d, n255, &s, 0)));
        printf("t: a name of 256 bytes: O_CREAT %s", opat(d, n256, O_WRONLY | O_CREAT));
        printf(", O_RDONLY %s", opat(d, n256, O_RDONLY));
        printf(", stat %s", res(fstatat(d, n256, &s, 0)));
        printf(", unlink %s\n", res(unlinkat(d, n256, 0)));
        close(d);
    }

    /* O_APPEND: every write lands at the end, whatever the
     * position; the position after is the end. */
    put("/tmp/app", "abc");
    fd = open("/tmp/app", O_WRONLY | O_APPEND);
    printf("t: O_APPEND: open %s, position %ld\n", res(fd), (long)lseek(fd, 0, SEEK_CUR));
    printf("t: lseek to 0: %ld; write of 2: %ld; the position after: %ld\n", (long)lseek(fd, 0, SEEK_SET), (long)write(fd, "de", 2),
           (long)lseek(fd, 0, SEEK_CUR));
    printf("t: lseek to 1: %ld; write of 1: %ld; the position after: %ld; it reads %s\n", (long)lseek(fd, 1, SEEK_SET), (long)write(fd, "f", 1),
           (long)lseek(fd, 0, SEEK_CUR), text("/tmp/app"));
    {
        struct iovec iv[3] = { { "gh", 2 }, { "", 0 }, { "ijk", 3 } };
        lseek(fd, 0, SEEK_SET);
        printf("t: writev of 2, 0 and 3 bytes after lseek to 0: %ld; the position after: %ld; it reads %s\n", (long)writev(fd, iv, 3),
               (long)lseek(fd, 0, SEEK_CUR), text("/tmp/app"));
    }
    fd2 = open("/tmp/app", O_WRONLY);
    printf("t: a descriptor without O_APPEND writes at its own position: %ld; it reads %s\n", (long)write(fd2, "AB", 2), text("/tmp/app"));
    printf("t: and the appender after it: %ld; it reads %s\n", (long)write(fd, "l", 1), text("/tmp/app"));
    close(fd2);
    {
        int d = dup(fd);
        printf("t: dup: %s; a write through it: %ld; the first descriptor's position: %ld; size %ld\n", res(d), (long)write(d, "m", 1),
               (long)lseek(fd, 0, SEEK_CUR), size_of("/tmp/app"));
        close(fd);
        printf("t: the first closed, a write through the dup: %ld; size %ld\n", (long)write(d, "n", 1), size_of("/tmp/app"));
        close(d);
    }
    fd = open("/tmp/app", O_WRONLY | O_APPEND | O_TRUNC);
    printf("t: open O_APPEND|O_TRUNC: %s; size %ld; write %ld; size %ld\n", res(fd), size_of("/tmp/app"), (long)write(fd, "z", 1), size_of("/tmp/app"));
    close(fd);
    unlink("/tmp/app");
    /* The shell's >>: O_CREAT|O_APPEND of a new name, twice. */
    fd = open("/tmp/app", O_WRONLY | O_CREAT | O_APPEND, 0666);
    r = write(fd, "one ", 4);
    close(fd);
    fd = open("/tmp/app", O_WRONLY | O_CREAT | O_APPEND, 0666);
    r += write(fd, "two", 3);
    close(fd);
    printf("t: open O_WRONLY|O_CREAT|O_APPEND of a new name, twice, wrote %ld: it reads %s\n", r, text("/tmp/app"));
    /* Two open files of one file, appending by turns. */
    {
        static char want[600 + 1], got[600 + 8];
        int f1 = open("/tmp/app", O_WRONLY | O_APPEND | O_TRUNC), f2 = open("/tmp/app", O_WRONLY | O_APPEND);
        int ok = f1 >= 0 && f2 >= 0;
        for (int i = 0; i < 100; i++) {
            char rec[8];
            snprintf(rec, sizeof rec, "A%02d", i);
            ok &= write(f1, rec, 3) == 3;
            memcpy(want + 6 * i, rec, 3);
            snprintf(rec, sizeof rec, "B%02d", i);
            ok &= write(f2, rec, 3) == 3;
            memcpy(want + 6 * i + 3, rec, 3);
        }
        long p1 = lseek(f1, 0, SEEK_CUR), p2 = lseek(f2, 0, SEEK_CUR);
        close(f1);
        close(f2);
        f1 = open("/tmp/app", O_RDONLY);
        r = rd_all(f1, got, sizeof got);
        close(f1);
        printf("t: two appenders by turns, 100 writes of 3 each: all written %d, size %ld, positions %ld and %ld, every byte kept in order %d\n",
               ok, size_of("/tmp/app"), p1, p2, r == 600 && memcmp(want, got, 600) == 0);
    }
    printf("t: unlink of it: %s\n", res(unlink("/tmp/app")));

    /* Holes. */
    fd = open("/tmp/hole", O_RDWR | O_CREAT | O_TRUNC, 0644);
    printf("t: a hole: lseek to 1 MB in an empty file: %ld; size %ld\n", (long)lseek(fd, MB, SEEK_SET), size_of("/tmp/hole"));
    printf("t: write of 3 there: %ld; size %ld; the position after: %ld\n", (long)write(fd, "end", 3), size_of("/tmp/hole"), (long)lseek(fd, 0, SEEK_CUR));
    memset(b, 'q', sizeof b);
    lseek(fd, PG, SEEK_SET);
    r = read(fd, b, 4);
    printf("t: read of 4 at 4096: %ld, zeros %d\n", r, b[0] == 0 && b[1] == 0 && b[2] == 0 && b[3] == 0);
    printf("t: the whole hole reads as zeros %d\n", zeros(fd, 0, MB));
    memset(b, 0, sizeof b);
    r = read(fd, b, sizeof b);
    printf("t: and after it: %ld, \"end\" %d; then at the end: %ld\n", r, memcmp(b, "end", 4) == 0, (long)read(fd, b, sizeof b));
    lseek(fd, MB - 5, SEEK_SET);
    memset(b, 'q', sizeof b);
    r = read(fd, b, sizeof b);
    printf("t: a read of 64 from 5 before the data: %ld, five zeros and \"end\" %d\n", r, memcmp(b, "\0\0\0\0\0end", 8) == 0);
    printf("t: lseek SEEK_END 0: %ld; SEEK_END 10: %ld; a read there: %ld; size %ld\n", (long)lseek(fd, 0, SEEK_END), (long)lseek(fd, 10, SEEK_END),
           (long)read(fd, b, sizeof b), size_of("/tmp/hole"));
    close(fd);
    /* A hole of more than three times 2 MB, so that a two-level
     * index of 512 by 512 pages has whole second-level frames
     * absent between two that are present. */
    {
        long far = 3 * 2 * MB + 5 * PG + 123, n = 5000;
        static unsigned char tail[5000], back[5000];
        for (long i = 0; i < n; i++)
            tail[i] = pat(i);
        fd = open("/tmp/hole", O_RDWR | O_CREAT | O_TRUNC, 0644);
        r = write(fd, "head", 4);
        printf("t: a larger hole: write of 4 at 0: %ld; lseek to 6 MB + 20603: %ld; write of 5000: %ld\n", r, (long)lseek(fd, far, SEEK_SET),
               wr_all(fd, tail, n));
        memset(&s, 0, sizeof s);
        fstat(fd, &s);
        printf("t: size %ld, which is the offset and the count %d\n", (long)s.st_size, (long)s.st_size == far + n);
        printf("t: between the two it reads as zeros %d\n", zeros(fd, 4, far - 4));
        r = rd_all(fd, back, n + 100);
        printf("t: the 5000 read back: %ld, equal %d\n", r, r == n && memcmp(tail, back, (size_t)n) == 0);
        lseek(fd, 0, SEEK_SET);
        memset(b, 'q', sizeof b);
        r = read(fd, b, 8);
        printf("t: the start reads \"head\" and four zeros %d\n", r == 8 && memcmp(b, "head\0\0\0\0", 8) == 0);
        /* four bytes across the 2 MB line, inside the hole */
        lseek(fd, 2 * MB - 2, SEEK_SET);
        r = write(fd, "WXYZ", 4);
        lseek(fd, 2 * MB - 4, SEEK_SET);
        memset(b, 'q', sizeof b);
        long r2 = read(fd, b, 8);
        printf("t: a write of 4 across 2 MB inside the hole: %ld; around it reads two zeros, the four, two zeros %d; size still %ld\n", r,
               r2 == 8 && memcmp(b, "\0\0WXYZ\0\0", 8) == 0, size_of("/tmp/hole"));
        printf("t: the hole before it still zeros %d, and after it %d\n", zeros(fd, 4, 2 * MB - 2 - 4), zeros(fd, 2 * MB + 2, far - 2 * MB - 2));
        /* the end */
        lseek(fd, far + n - 10, SEEK_SET);
        printf("t: a read of 64 from 10 before the end: %ld; at the end: %ld; lseek past it and a read: %ld\n", (long)read(fd, b, sizeof b),
               (long)read(fd, b, sizeof b), (lseek(fd, far + n + PG, SEEK_SET), (long)read(fd, b, sizeof b)));
        close(fd);
        printf("t: O_TRUNC of it: %s; size %ld; unlink: %s\n", op("/tmp/hole", O_WRONLY | O_TRUNC), size_of("/tmp/hole"), res(unlink("/tmp/hole")));
    }

    /* 307201 bytes written in odd pieces, by write and by writev,
     * and read back in other pieces. */
    {
        static const long wp[] = { 1, 7, 255, 256, 257, 4095, 4096, 4097, 10001, 3, 65537, 511, 8193 };
        static const long rp[] = { 4097, 1, 12289, 255, 5, 70001, 4096, 513 };
        unsigned long sum_w = 0, sum_r = 0;
        for (long i = 0; i < ODD; i++) {
            odd_w[i] = pat(i);
            sum_w += odd_w[i] * (unsigned long)(i % 251 + 1);
        }
        fd = open("/tmp/odd", O_WRONLY | O_CREAT | O_EXCL, 0644);
        long off = 0;
        int ok = fd >= 0, k = 0;
        while (off < ODD && ok) {
            long n = wp[k % 13];
            if (n > ODD - off)
                n = ODD - off;
            if (k % 3 == 2) {                       /* one in three by writev, in two parts */
                struct iovec iv[2] = { { odd_w + off, (size_t)(n / 2) }, { odd_w + off + n / 2, (size_t)(n - n / 2) } };
                long w = writev(fd, iv, 2);
                if (w <= 0)
                    ok = 0;
                else
                    n = w;
            } else if (wr_all(fd, odd_w + off, n) != n)
                ok = 0;
            off += n;
            k++;
        }
        close(fd);
        printf("t: %ld bytes in odd pieces: all written %d, size %ld\n", ODD, ok && off == ODD, size_of("/tmp/odd"));
        fd = open("/tmp/odd", O_RDONLY);
        off = 0;
        k = 0;
        ok = fd >= 0;
        while (off < ODD && ok) {
            long n = rp[k % 8];
            if (n > ODD - off)
                n = ODD - off;
            if (rd_all(fd, odd_r + off, n) != n)
                ok = 0;
            off += n;
            k++;
        }
        for (long i = 0; i < ODD; i++)
            sum_r += odd_r[i] * (unsigned long)(i % 251 + 1);
        printf("t: read back in other pieces: all read %d, then the end %ld, equal %d, checksums equal %d\n", ok && off == ODD,
               (long)read(fd, b, sizeof b), memcmp(odd_w, odd_r, ODD) == 0, sum_w == sum_r);
        /* a read across a page line, and one across three */
        unsigned char x[3 * 4096 + 64];
        lseek(fd, PG - 6, SEEK_SET);
        r = read(fd, x, 12);
        printf("t: a read of 12 from 6 before a page's end: %ld, equal %d\n", r, r == 12 && memcmp(x, odd_w + PG - 6, 12) == 0);
        lseek(fd, 17 * PG - 30, SEEK_SET);
        r = rd_all(fd, x, sizeof x);
        printf("t: a read of 12352 across three: %ld, equal %d\n", r, r == (long)sizeof x && memcmp(x, odd_w + 17 * PG - 30, sizeof x) == 0);
        close(fd);
        /* a write across a page line in the middle keeps both sides */
        fd = open("/tmp/odd", O_RDWR);
        lseek(fd, 40 * PG - 3, SEEK_SET);
        r = write(fd, "SIXSIX", 6);
        memcpy(odd_w + 40 * PG - 3, "SIXSIX", 6);
        lseek(fd, 0, SEEK_SET);
        long back = rd_all(fd, odd_r, ODD + 1);
        printf("t: a write of 6 across a page line: %ld; the whole read back: %ld, equal %d\n", r, back, back == ODD && memcmp(odd_w, odd_r, ODD) == 0);
        close(fd);
        printf("t: unlink of it: %s\n", res(unlink("/tmp/odd")));
    }

    /* An unlinked file still open. */
    fd = open("/tmp/u", O_RDWR | O_CREAT | O_TRUNC, 0644);
    r = write(fd, "still", 5);
    memset(&s, 0, sizeof s);
    fstat(fd, &s);
    printf("t: a new file: nlink %ld\n", (long)s.st_nlink);
    printf("t: unlink of it, open: %s; stat of the name: %s; open of the name: %s\n", res(unlink("/tmp/u")), res(stat("/tmp/u", &s2)),
           op("/tmp/u", O_RDONLY));
    memset(&s, 0, sizeof s);
    e = fstat(fd, &s);
    printf("t: fstat: %s, nlink %ld, size %ld, a %s file\n", res(e), (long)s.st_nlink, (long)s.st_size, kind(s.st_mode));
    r = write(fd, " here", 5);
    memset(&s, 0, sizeof s);
    fstat(fd, &s);
    memset(b, 0, sizeof b);
    lseek(fd, 0, SEEK_SET);
    long got = read(fd, b, sizeof b);
    printf("t: a write of 5 to it: %ld; size %ld; it reads %ld, \"still here\" %d\n", r, (long)s.st_size, got, strcmp(b, "still here") == 0);
    fd2 = open("/tmp/u", O_RDWR | O_CREAT | O_EXCL, 0644);
    memset(&s2, 0, sizeof s2);
    e = fstat(fd2, &s2);
    printf("t: a new file of the same name: O_CREAT|O_EXCL %s, size %ld, nlink %ld, its inode and the old one's %s\n", res(fd2),
           (long)s2.st_size, (long)s2.st_nlink, e == 0 && s2.st_ino != s.st_ino ? "differ" : "do not differ");
    r = write(fd2, "new", 3);
    lseek(fd, 0, SEEK_SET);
    memset(b, 0, sizeof b);
    got = read(fd, b, sizeof b);
    printf("t: a write of 3 to the new one: %ld; the old one still reads %ld, \"still here\" %d; the name reads %s\n", r, got,
           strcmp(b, "still here") == 0, text("/tmp/u"));
    lseek(fd, 2 * PG, SEEK_SET);
    r = write(fd, "far", 3);
    memset(&s, 0, sizeof s);
    fstat(fd, &s);
    printf("t: a write of 3 at 8192 to the old one: %ld; its size %ld, nlink %ld; the new one's size %ld\n", r, (long)s.st_size,
           (long)s.st_nlink, size_of("/tmp/u"));
    {
        int d = dup(fd);
        close(fd);
        memset(&s, 0, sizeof s);
        e = fstat(d, &s);
        printf("t: closed, but for a dup: fstat %s, size %ld\n", res(e), (long)s.st_size);
        printf("t: the dup closed: %d\n", close(d));
    }
    close(fd2);

    /* unlink and its refusals. */
    printf("t: unlink of a missing name: %s\n", res(unlink("/tmp/none")));
    printf("t: unlink: %s", res(unlink("/tmp/u")));
    printf("; again: %s\n", res(unlink("/tmp/u")));
    printf("t: unlinkat AT_FDCWD, flags 0: %s", res(unlinkat(AT_FDCWD, "/tmp/b", 0)));
    printf("; again: %s", res(unlinkat(AT_FDCWD, "/tmp/b", 0)));
    printf("; stat of the name: %s\n", res(stat("/tmp/b", &s)));
    printf("t: unlink under a missing parent: %s", res(unlink("/tmp/nodir/x")));
    printf("; under a file: %s", res(unlink("/tmp/a/x")));
    printf("; of a file with a slash after: %s\n", res(unlink("/tmp/a/")));
    printf("t: unlink of /tmp: %s", res(unlink("/tmp")));
    printf("; of /tmp/: %s", res(unlink("/tmp/")));
    printf("; of /tmp/.: %s", res(unlink("/tmp/.")));
    printf("; of /tmp/..: %s\n", res(unlink("/tmp/..")));
    printf("t: unlinkat of /tmp, flags 0: %s; a still there, size %ld\n", res(unlinkat(AT_FDCWD, "/tmp", 0)), size_of("/tmp/a"));
    /* The last name of the two calls this grain adds: none, only
     * slashes, "." and "..", and a slash after a name. */
    printf("t: the empty path: open O_WRONLY|O_CREAT %s", op("", O_WRONLY | O_CREAT));
    printf("; unlink %s\n", res(unlink("")));
    printf("t: the path /: open O_WRONLY|O_CREAT %s", op("/", O_WRONLY | O_CREAT));
    printf("; unlink %s\n", res(unlink("/")));
    printf("t: the path //: open O_WRONLY|O_CREAT %s", op("//", O_WRONLY | O_CREAT));
    printf("; unlink %s\n", res(unlink("//")));
    printf("t: /tmp/.: open O_WRONLY|O_CREAT %s", op("/tmp/.", O_WRONLY | O_CREAT));
    printf("; O_WRONLY|O_CREAT|O_EXCL %s", op("/tmp/.", O_WRONLY | O_CREAT | O_EXCL));
    printf("; unlink %s\n", res(unlink("/tmp/.")));
    printf("t: /tmp/..: open O_WRONLY|O_CREAT %s", op("/tmp/..", O_WRONLY | O_CREAT));
    printf("; O_WRONLY|O_CREAT|O_EXCL %s", op("/tmp/..", O_WRONLY | O_CREAT | O_EXCL));
    printf("; unlink %s\n", res(unlink("/tmp/..")));
    printf("t: a slash after an existing file: unlink %s", res(unlink("/tmp/a/")));
    printf("; open O_WRONLY|O_CREAT %s", op("/tmp/a/", O_WRONLY | O_CREAT));
    printf("; the file still there, size %ld\n", size_of("/tmp/a"));
    printf("t: a slash after a missing name: unlink %s", res(unlink("/tmp/none/")));
    printf("; open O_WRONLY|O_CREAT %s", op("/tmp/none/", O_WRONLY | O_CREAT));
    printf("; the name after: %s\n", res(stat("/tmp/none", &s)));
    printf("t: unlink of a: %s; names left in /tmp: %d\n", res(unlink("/tmp/a")), names_in_tmp());

    /* The directory's listing: newest first after "." and "..", the
     * types, a rewind, and a change between two calls (the survey's
     * measured row, by its method: a first call whose buffer holds
     * two records, then unlinks and a create, then the rest). */
    {
        static const char *const six[] = { "/tmp/a", "/tmp/b", "/tmp/c", "/tmp/d", "/tmp/e", "/tmp/f" };
        static char out[1024];
        int made = 0, reg = 0, dir = 0;
        for (int i = 0; i < 6; i++)
            made += put(six[i], "") == 0;
        fd = open("/tmp", O_RDONLY | O_DIRECTORY);
        out[0] = 0;
        long n = some(fd, 4096, out, &reg, &dir);
        printf("t: a b c d e f made %d; getdents64: %ld bytes:%s\n", made, n, out);
        printf("t: d_type: %d directories, %d regular files\n", dir, reg);
        printf("t: getdents64 at the end: %ld\n", (long)syscall(SYS_getdents64, fd, out, sizeof out));
        printf("t: lseek to 0: %ld; from there:%s\n", (long)lseek(fd, 0, SEEK_SET), rest(fd, 4096));
        lseek(fd, 0, SEEK_SET);
        out[0] = 0;
        n = some(fd, 48, out, NULL, NULL);
        printf("t: after a rewind, a buffer of 48: %ld bytes:%s\n", n, out);
        e = unlink("/tmp/d") == 0 && unlink("/tmp/a") == 0 && put("/tmp/z", "") == 0;
        printf("t: d and a unlinked and z made %d; the rest:%s\n", e, rest(fd, 4096));
        printf("t: after a rewind:%s\n", rest((lseek(fd, 0, SEEK_SET), fd), 4096));
        /* the same with the position among the files */
        lseek(fd, 0, SEEK_SET);
        out[0] = 0;
        n = some(fd, 96, out, NULL, NULL);
        printf("t: after a rewind, a buffer of 96: %ld bytes:%s\n", n, out);
        e = unlink("/tmp/e") == 0 && put("/tmp/y", "") == 0;
        printf("t: e unlinked and y made %d; the rest, a record a call:%s\n", e, rest(fd, 24));
        printf("t: after a rewind, a record a call:%s\n", rest((lseek(fd, 0, SEEK_SET), fd), 24));
        lseek(fd, 0, SEEK_SET);
        errno = 0;
        n = syscall(SYS_getdents64, fd, out, 8);
        printf("t: a buffer of 8: %ld %s\n", n, en(errno));
        /* a second open of the directory has a position of its own */
        fd2 = open("/tmp", O_RDONLY | O_DIRECTORY);
        out[0] = 0;
        some(fd2, 72, out, NULL, NULL);
        printf("t: a second open, a buffer of 72:%s; the first, from its start:%s\n", out, rest(fd, 4096));
        close(fd2);
        e = 0;
        for (int i = 0; i < 6; i++)
            e += unlink(six[i]) == 0;
        e += unlink("/tmp/z") == 0;
        e += unlink("/tmp/y") == 0;
        printf("t: the five left unlinked %d; after a rewind:%s\n", e, rest((lseek(fd, 0, SEEK_SET), fd), 4096));
        close(fd);
    }

    /* The frames, where they can be counted: a file of 320 pages
     * takes at least 300 of the free ones; unlinked and still open
     * it keeps them; the last close gives them back, to within 16
     * of the count before; O_TRUNC gives them back too. */
    {
        enum { PAGES = 320, HELD = 300, NEAR = 16 };
        int held = 1, kept = 1, back = 1, held2 = 1, trunc = 1, here;
        memset(page, 0x5a, sizeof page);
        long f0 = free_frames();
        here = f0 >= 0;
        fd = open("/tmp/frames", O_RDWR | O_CREAT | O_EXCL, 0644);
        int wrote = fd >= 0;
        for (int i = 0; i < PAGES; i++)
            wrote &= wr_all(fd, page, PG) == PG;
        long f1 = free_frames();
        e = unlink("/tmp/frames");
        long f2 = free_frames();
        memset(&s, 0, sizeof s);
        fstat(fd, &s);
        lseek(fd, (PAGES - 1) * PG, SEEK_SET);
        r = read(fd, page, PG);
        close(fd);
        long f3 = free_frames();
        if (here) {
            held = f1 <= f0 - HELD;
            kept = f2 <= f0 - HELD;
            back = f3 >= f0 - NEAR && f3 <= f0 + NEAR;
        }
        printf("t: %d pages written %d, unlinked %s, nlink %ld, size %ld, the last page read %ld\n", PAGES, wrote, res(e), (long)s.st_nlink,
               (long)s.st_size, r);
        printf("t: frames: the file held its pages' %d, unlinked and open still %d, back at the last close %d\n", held, kept, back);
        memset(page, 0x5a, sizeof page);
        fd = open("/tmp/frames", O_RDWR | O_CREAT | O_EXCL, 0644);
        wrote = fd >= 0;
        for (int i = 0; i < PAGES; i++)
            wrote &= wr_all(fd, page, PG) == PG;
        f1 = free_frames();
        fd2 = open("/tmp/frames", O_WRONLY | O_TRUNC);
        f2 = free_frames();
        if (here) {
            held2 = f1 <= f0 - HELD;
            trunc = f2 >= f0 - NEAR && f2 <= f0 + NEAR;
        }
        memset(&s, 0, sizeof s);
        fstat(fd, &s);
        printf("t: %d pages written again %d, O_TRUNC by a second open %s, size %ld\n", PAGES, wrote, res(fd2), (long)s.st_size);
        printf("t: frames: held %d, back after O_TRUNC %d\n", held2, trunc);
        close(fd);
        close(fd2);
        printf("t: unlink of it: %s\n", res(unlink("/tmp/frames")));
    }

    /* The attribute calls (PLAN.md, w2c). */
    {
        struct timespec tt[2];
        int p[2];
        unsigned old;

        /* umask: 022 at the start, a create's mode masked by it, the
         * old one answered and the new one cut to 0777. */
        old = (unsigned)umask(077);
        fd = open("/tmp/m", O_WRONLY | O_CREAT | O_EXCL, 0666);
        printf("t: umask was %03o; a create of 0666 under 077: %s, mode %04o\n", old, res(fd), mode_of("/tmp/m"));
        close(fd);
        old = (unsigned)syscall(SYS_umask, 0123456);  /* deliberately test the bits libc diagnoses */
        printf("t: umask(0123456) answers %03o, then umask(022) %03o\n", old, (unsigned)umask(022));
        unlink("/tmp/m");

        /* A new file's attributes and times. */
        fd = open("/tmp/t", O_RDWR | O_CREAT | O_EXCL, 0644);
        memset(&s, 0, sizeof s);
        fstat(fd, &s);
        printf("t: a new file: mode %04o, owner %u:%u, blocks %ld, its three times one %d\n", (unsigned)(s.st_mode & 07777),
               (unsigned)s.st_uid, (unsigned)s.st_gid, (long)s.st_blocks,
               !later(s.st_atim, s.st_mtim) && !later(s.st_mtim, s.st_atim) && !later(s.st_mtim, s.st_ctim) &&
                   !later(s.st_ctim, s.st_mtim));
        look(&s);
        nap();
        r = write(fd, "abcde", 5);
        printf("t: write of 5: %ld; %s; blocks %ld\n", r, moved_p("/tmp/t"), blocks_of("/tmp/t"));
        nap();
        r = write(fd, "", 0);
        printf("t: write of 0: %ld; %s\n", r, moved_p("/tmp/t"));
        nap();
        r = pread(fd, b, sizeof b, 0);
        printf("t: a read after the write: %ld; %s\n", r, moved_p("/tmp/t"));
        nap();
        r = pread(fd, b, sizeof b, 0);
        printf("t: a second read: %ld; %s\n", r, moved_p("/tmp/t"));

        /* chmod and its kin: the bits read back, the type kept, the
         * ctime moved, the mtime not. */
        nap();
        printf("t: chmod 0600: %s; mode %04o; %s\n", res(chmod("/tmp/t", 0600)), mode_of("/tmp/t"), moved_p("/tmp/t"));
        nap();
        printf("t: chmod 0600 again: %s; %s\n", res(chmod("/tmp/t", 0600)), moved_p("/tmp/t"));
        printf("t: fchmod 07777: %s; mode %04o, a regular file %d\n", res(fchmod(fd, 07777)), mode_of("/tmp/t"),
               stat("/tmp/t", &s2) == 0 && S_ISREG(s2.st_mode));
        printf("t: chmod 0107644 (type bits in the argument): %s; mode %04o, a regular file %d\n",
               res(chmod("/tmp/t", 0107644)), mode_of("/tmp/t"), stat("/tmp/t", &s2) == 0 && S_ISREG(s2.st_mode));
        printf("t: fchmodat 0640: %s; mode %04o\n", res(syscall(SYS_fchmodat, AT_FDCWD, "/tmp/t", 0640)), mode_of("/tmp/t"));
        printf("t: chmod of a missing name: %s; of the empty path: %s; fchmod of a closed descriptor: %s\n",
               res(chmod("/tmp/none", 0600)), res(chmod("", 0600)), res(fchmod(99, 0600)));

        /* chown and its kin: the ids read back, -1 keeping one, the
         * set-id bits of a regular file cleared as the reference
         * kernel clears them, the ctime moved. */
        look_p("/tmp/t");
        nap();
        printf("t: chown 0:0: %s; %s; %s\n", res(chown("/tmp/t", 0, 0)), ids_of("/tmp/t"), moved_p("/tmp/t"));
        nap();
        printf("t: chown -1:-1: %s; %s; %s\n", res(chown("/tmp/t", -1, -1)), ids_of("/tmp/t"), moved_p("/tmp/t"));
        chmod("/tmp/t", 06755);
        printf("t: chown 5:6 of 06755: %s; %s, mode %04o\n", res(chown("/tmp/t", 5, 6)), ids_of("/tmp/t"), mode_of("/tmp/t"));
        chmod("/tmp/t", 02745);
        printf("t: chown -1:-1 of 02745: %s; mode %04o\n", res(chown("/tmp/t", -1, -1)), mode_of("/tmp/t"));
        chmod("/tmp/t", 02755);
        printf("t: chown -1:-1 of 02755: %s; mode %04o\n", res(chown("/tmp/t", -1, -1)), mode_of("/tmp/t"));
        printf("t: fchown 7:-1: %s; %s\n", res(fchown(fd, 7, -1)), ids_of("/tmp/t"));
        printf("t: lchown -1:8: %s; %s\n", res(lchown("/tmp/t", -1, 8)), ids_of("/tmp/t"));
        printf("t: fchownat AT_EMPTY_PATH 1:1: %s; %s\n", res(fchownat(fd, "", 1, 1, AT_EMPTY_PATH)), ids_of("/tmp/t"));
        printf("t: fchownat with an unknown flag: %s; chown of a missing name: %s; fchown of a closed descriptor: %s\n",
               res(fchownat(AT_FDCWD, "/tmp/t", 0, 0, 0x1234)), res(chown("/tmp/none", 0, 0)), res(fchown(99, 0, 0)));
        chown("/tmp/t", 0, 0);
        chmod("/tmp/t", 0644);

        /* utimensat: times given read back, UTIME_OMIT keeps one,
         * UTIME_NOW and NULL are now, both omitted changes nothing. */
        look_p("/tmp/t");
        nap();
        tt[0].tv_sec = 1000;
        tt[0].tv_nsec = 5;
        tt[1].tv_sec = 2000;
        tt[1].tv_nsec = 7;
        r = utimensat(AT_FDCWD, "/tmp/t", tt, 0);
        stat("/tmp/t", &s);
        printf("t: utimensat 1000.5 2000.7: %s; atime %ld.%ld, mtime %ld.%ld, ctime up %d\n", res(r), (long)s.st_atim.tv_sec,
               s.st_atim.tv_nsec, (long)s.st_mtim.tv_sec, s.st_mtim.tv_nsec, later(tc, s.st_ctim));
        look(&s);
        nap();
        tt[0].tv_nsec = UTIME_OMIT;
        tt[1].tv_nsec = UTIME_OMIT;
        printf("t: utimensat both UTIME_OMIT: %s; %s\n", res(utimensat(AT_FDCWD, "/tmp/t", tt, 0)), moved_p("/tmp/t"));
        nap();
        tt[1].tv_nsec = UTIME_NOW;
        r = utimensat(AT_FDCWD, "/tmp/t", tt, 0);
        stat("/tmp/t", &s);
        printf("t: utimensat UTIME_OMIT, UTIME_NOW: %s; atime still 1000.5 %d; %s\n", res(r),
               s.st_atim.tv_sec == 1000 && s.st_atim.tv_nsec == 5, moved(&s));
        nap();
        printf("t: utimensat NULL: %s; %s\n", res(utimensat(AT_FDCWD, "/tmp/t", NULL, 0)), moved_p("/tmp/t"));
        nap();
        printf("t: utimensat of the descriptor, no path: %s; %s\n", res(syscall(SYS_utimensat, fd, 0, 0, 0)),
               moved_p("/tmp/t"));
        tt[0].tv_sec = 0;
        tt[0].tv_nsec = 1000000000;
        tt[1].tv_sec = 0;
        tt[1].tv_nsec = 0;
        printf("t: utimensat refusals: a nanosecond of 10^9 %s; ", res(utimensat(AT_FDCWD, "/tmp/t", tt, 0)));
        printf("no path and AT_FDCWD %s; ", res(syscall(SYS_utimensat, AT_FDCWD, 0, 0, 0)));
        printf("no path and a flag %s; ", res(syscall(SYS_utimensat, fd, 0, 0, AT_SYMLINK_NOFOLLOW)));
        printf("an unknown flag %s; ", res(utimensat(AT_FDCWD, "/tmp/t", NULL, 0x1234)));
        printf("a missing name %s; ", res(utimensat(AT_FDCWD, "/tmp/none", NULL, 0)));
        printf("AT_SYMLINK_NOFOLLOW %s\n", res(utimensat(AT_FDCWD, "/tmp/t", NULL, AT_SYMLINK_NOFOLLOW)));

        /* truncate and ftruncate: sizes, the times (even to the size
         * it was), the position kept, and bytes past a cut that is
         * inside a page reading zeros after the file grows again. */
        look_p("/tmp/t");
        nap();
        printf("t: ftruncate to the size it has (5): %s; %s\n", res(ftruncate(fd, 5)), moved_p("/tmp/t"));
        nap();
        printf("t: ftruncate to 10: %s; size %ld; %s\n", res(ftruncate(fd, 10)), size_of("/tmp/t"), moved_p("/tmp/t"));
        nap();
        printf("t: truncate to 3: %s; size %ld; it reads %s; %s\n", res(truncate("/tmp/t", 3)), size_of("/tmp/t"), text("/tmp/t"),
               moved_p("/tmp/t"));
        lseek(fd, 2, SEEK_SET);
        printf("t: ftruncate to 0 and to 4: %s %s; it reads %s; the position %ld\n", res(ftruncate(fd, 0)), res(ftruncate(fd, 4)),
               text("/tmp/t"), (long)lseek(fd, 0, SEEK_CUR));
        memset(page, 'x', sizeof page);
        ftruncate(fd, 0);
        r = pwrite(fd, page, PG, 0) == PG && pwrite(fd, page, PG, 2 * PG) == PG;
        printf("t: pages 0 and 2 written %ld: size %ld, blocks %ld\n", r, size_of("/tmp/t"), blocks_of("/tmp/t"));
        printf("t: ftruncate to 100: %s; size %ld, blocks %ld\n", res(ftruncate(fd, 100)), size_of("/tmp/t"), blocks_of("/tmp/t"));
        printf("t: ftruncate to 12288: %s; size %ld, blocks %ld; bytes 100 to 12287 zero %d\n", res(ftruncate(fd, 3 * PG)),
               size_of("/tmp/t"), blocks_of("/tmp/t"), zeros(fd, 100, 3 * PG - 100));
        ftruncate(fd, 0);
        r = pwrite(fd, page, PG, 0);
        ftruncate(fd, 1000);
        r = pwrite(fd, "y", 1, 2 * PG + 5);
        printf("t: a page of x cut to 1000, then a byte at 8197: %ld; size %ld; bytes 1000 to 8196 zero %d, the first 1000 x %d\n", r,
               size_of("/tmp/t"), zeros(fd, 1000, 2 * PG + 5 - 1000),
               pread(fd, page, 1000, 0) == 1000 && memchr(page, 0, 1000) == NULL && page[0] == 'x' && page[999] == 'x');
        {
            int h = open("/tmp/h", O_RDWR | O_CREAT | O_EXCL, 0644);
            r = pwrite(h, "abcde", 5, 0);
            long b1 = blocks_of("/tmp/h");
            r = pwrite(h, "abc", 3, MB);
            long b2 = blocks_of("/tmp/h");
            ftruncate(h, 0);
            printf("t: blocks: 5 bytes %ld; with 3 more past a hole at 1 MB %ld; truncated to 0 %ld\n", b1, b2, blocks_of("/tmp/h"));
            close(h);
            unlink("/tmp/h");
        }
        fd2 = open("/tmp/t", O_RDONLY);
        printf("t: ftruncate refusals: read-only %s; -1 %s; a closed descriptor %s", res(ftruncate(fd2, 0)), res(ftruncate(fd, -1)),
               res(ftruncate(99, 0)));
        close(fd2);
        fd2 = open("/tmp", O_RDONLY | O_DIRECTORY);
        printf("; a directory %s", res(ftruncate(fd2, 0)));
        pipe(p);
        printf("; a pipe %s\n", res(ftruncate(p[1], 0)));
        printf("t: truncate refusals: /tmp %s; -1 %s; a missing name %s\n", res(truncate("/tmp", 0)), res(truncate("/tmp/t", -1)),
               res(truncate("/tmp/none", 0)));

        /* pread64 and pwrite64: at their offset, the position kept,
         * an O_APPEND file written at its end. */
        ftruncate(fd, 0);
        pwrite(fd, "0123456789", 10, 0);
        lseek(fd, 7, SEEK_SET);
        memset(b, 0, sizeof b);
        r = pread(fd, b, 3, 2);
        printf("t: pread of 3 at 2: %ld, %s; the position %ld\n", r, b, (long)lseek(fd, 0, SEEK_CUR));
        r = pwrite(fd, "XY", 2, 20);
        printf("t: pwrite of 2 at 20: %ld; size %ld; the position %ld; it reads %s\n", r, size_of("/tmp/t"),
               (long)lseek(fd, 0, SEEK_CUR), text("/tmp/t"));
        printf("t: pread at the end: %ld; past it: %ld; of 0 at 2^62: %ld\n", (long)pread(fd, b, 3, 22), (long)pread(fd, b, 3, 100),
               (long)pread(fd, b, 0, 1l << 62));
        printf("t: pread refusals: a negative offset %s; ", res(pread(fd, b, 3, -1)));
        printf("pwrite at a negative offset %s; ", res(pwrite(fd, b, 3, -1)));
        printf("a directory %s; ", res(pread(fd2, b, 3, 0)));
        printf("pwrite to it %s; ", res(pwrite(fd2, b, 3, 0)));
        printf("a pipe %s; ", res(pread(p[0], b, 1, 0)));
        printf("pwrite to it %s; ", res(pwrite(p[1], "x", 1, 0)));
        printf("a closed descriptor %s\n", res(pread(99, b, 1, 0)));
        fd2 = (close(fd2), open("/tmp/t", O_WRONLY | O_APPEND));
        r = pwrite(fd2, "zz", 2, 0);
        printf("t: pwrite of 2 at 0 to an O_APPEND file: %ld; it reads %s; its position %ld; pread of it %s\n", r, text("/tmp/t"),
               (long)lseek(fd2, 0, SEEK_CUR), res(pread(fd2, b, 1, 0)));
        close(fd2);
        fd2 = open("/dev/null", O_RDWR);
        printf("t: /dev/null: pread %ld, pwrite %ld\n", (long)pread(fd2, b, 1, 0), (long)pwrite(fd2, "x", 1, 0));
        close(fd2);
        fd2 = open("/bin/t_tmpfs", O_RDONLY);
        memset(b, 0, sizeof b);
        r = pread(fd2, b, 3, 1);
        printf("t: pread of 3 at 1 of a file of the root: %ld, %s\n", r, b);
        close(fd2);

        /* fsync and fdatasync: 0 for a file and a directory, EINVAL
         * for a pipe or a device. */
        fd2 = open("/tmp", O_RDONLY | O_DIRECTORY);
        printf("t: fsync: a file %s, fdatasync %s, a directory %s, a pipe %s, a closed descriptor %s", res(fsync(fd)),
               res(fdatasync(fd)), res(fsync(fd2)), res(fsync(p[1])), res(fsync(99)));
        close(fd2);
        fd2 = open("/dev/null", O_RDWR);
        printf(", /dev/null %s\n", res(fsync(fd2)));
        close(fd2);
        close(p[0]);
        close(p[1]);

        /* A directory's times at a create and an unlink, a file's
         * ctime at its unlink, and O_TRUNC's. */
        look_p("/tmp");
        nap();
        fd2 = open("/tmp/c", O_WRONLY | O_CREAT | O_EXCL, 0644);
        printf("t: /tmp at a create: %s\n", moved_p("/tmp"));
        r = write(fd2, "abc", 3);
        memset(&s, 0, sizeof s);
        fstat(fd2, &s);
        look(&s);
        nap();
        close(open("/tmp/c", O_WRONLY | O_TRUNC));
        printf("t: O_TRUNC of a file of 3: %s\n", moved_p("/tmp/c"));
        nap();
        close(open("/tmp/c", O_WRONLY | O_TRUNC));
        printf("t: O_TRUNC of a file of 0: %s\n", moved_p("/tmp/c"));
        look_p("/tmp");
        nap();
        printf("t: unlink of the open file: %s; /tmp: %s", res(unlink("/tmp/c")), moved_p("/tmp"));
        memset(&s2, 0, sizeof s2);
        fstat(fd2, &s2);
        printf("; the file's ctime up %d\n", later(s.st_ctim, s2.st_ctim));
        close(fd2);
        stat("/tmp", &s);
        printf("t: /tmp: mode %04o, owner %u:%u\n", (unsigned)(s.st_mode & 07777), (unsigned)s.st_uid, (unsigned)s.st_gid);
        close(fd);
        printf("t: unlink of t: %s\n", res(unlink("/tmp/t")));
        {
            struct statfs f1, f2;
            int r1 = statfs("/tmp", &f1), d = open("/tmp", O_RDONLY | O_DIRECTORY);
            int r2 = fstatfs(d, &f2);
            close(d);
            printf("t: statfs of /tmp: %s, type %#lx, bsize %ld, namelen %ld, bfree <= blocks %d; "
                   "fstatfs: %s, the same %d\n", res(r1), (long)f1.f_type, (long)f1.f_bsize, (long)f1.f_namelen,
                   f1.f_bfree <= f1.f_blocks, res(r2),
                   f2.f_type == f1.f_type && f2.f_bsize == f1.f_bsize && f2.f_blocks == f1.f_blocks);
            int w = open("/tmp/sf", O_WRONLY | O_CREAT | O_TRUNC, 0600);
            statfs("/tmp", &f1);
            wr_all(w, page, PG);
            fsync(w);
            statfs("/tmp", &f2);
            printf("t: a page written: bfree one fewer %d\n", f2.f_bfree + 1 == f1.f_bfree);
            close(w);
            unlink("/tmp/sf");
        }
    }

    directories();
    creat_cases();
    dirfd_width();
    printf("t: names left in /tmp at the end: %d\n", names_in_tmp());
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
