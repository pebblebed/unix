/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of links on the tmpfs (PLAN.md, w2f; doc/tmpfs-survey.md,
 * sections 1.2 and 4): link, linkat, symlink and symlinkat on the
 * tmpfs at /tmp, against the reference kernel's tmpfs, in test/diff's
 * list. Hosted C against musl 1.2.5, run as init on both kernels; no
 * typed input.
 *
 * This kernel mounts a tmpfs on /tmp at boot; on the reference kernel
 * the program mounts one itself when /tmp is not a mount of its own
 * (user/t_tmpfs.c's rule; a line not printed). Then one "t: " line a
 * fact, nothing in it that differs by design: equalities, counts,
 * kinds, modes and errno names, never an inode number, a device
 * number, a time or an address; a time only as whether it moved.
 *
 * Covered: a hard link's two names of one node (the same st_ino,
 * nlink 2 then 1, the bytes through either, the times a link sets),
 * a link of a symbolic link with and without AT_SYMLINK_FOLLOW, every
 * refusal of link and linkat (ENOENT, EEXIST, EPERM for a directory,
 * EXDEV across mounts, ENOTDIR, ELOOP, ENAMETOOLONG, EINVAL for a
 * flag, a name in a removed directory, the dots and a trailing
 * slash); a symbolic link's lstat (its kind, mode 0777 whatever the
 * umask, its size the text's length, nlink 1), readlink, the walk
 * through tmpfs links (absolute, relative, in a subdirectory, to a
 * directory, a chain of 40 and of 41, a loop), getdents' DT_LNK, a
 * dangling link, O_CREAT through one (its target made, through a
 * chain too; O_EXCL's EEXIST, O_NOFOLLOW's ELOOP, a missing parent's
 * ENOENT, a trailing slash's EISDIR), unlink of one name of two and
 * of a link (its target kept), and symlink's refusals; the count of
 * nodes (statfs's f_ffree) a symlink takes and a link does not, and
 * a tmpfs mounted with nr_inodes full: ENOSPC for a symlink, a link
 * made. Rename is not here (w2e). Every name made is removed, so the
 * last listing is empty. It ends by sleeping, as t_tmpfs does. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include "frame_words.h"

/* A buffer of a ring of eight, so that one line can print several
 * answers of one helper. */
static char *ring(void)
{
    static char bufs[8][320];
    static unsigned k;
    return bufs[k++ % 8];
}

static const char *en(int e)
{
    char *other = ring();
    switch (e) {
    case 0: return "0";
    case ENOENT: return "ENOENT";
    case EEXIST: return "EEXIST";
    case EISDIR: return "EISDIR";
    case ENOTDIR: return "ENOTDIR";
    case EINVAL: return "EINVAL";
    case EBADF: return "EBADF";
    case ENAMETOOLONG: return "ENAMETOOLONG";
    case EROFS: return "EROFS";
    case ENOSYS: return "ENOSYS";
    case EPERM: return "EPERM";
    case EXDEV: return "EXDEV";
    case ELOOP: return "ELOOP";
    case ENOSPC: return "ENOSPC";
    case EMLINK: return "EMLINK";
    case EFAULT: return "EFAULT";
    case ENOTEMPTY: return "ENOTEMPTY";
    }
    snprintf(other, 320, "errno %d", e);
    return other;
}

/* "ok" for a call that answered r >= 0, else its errno's name. */
static const char *res(long r)
{
    return r >= 0 ? "ok" : en(errno);
}

static const char *op(const char *path, int flags)
{
    int fd = open(path, flags, 0644);
    int e = errno;
    if (fd >= 0)
        close(fd);
    errno = e;
    return res(fd);
}

/* The raw calls, so that musl adds nothing (link and symlink are
 * their own numbers on x86-64). */
static long sys_link(const char *a, const char *b) { return syscall(SYS_link, a, b); }
static long sys_linkat(int da, const char *a, int db, const char *b, int fl)
{
    return syscall(SYS_linkat, (long)da, a, (long)db, b, (long)fl);
}
static long sys_symlink(const char *t, const char *b) { return syscall(SYS_symlink, t, b); }
static long sys_symlinkat(const char *t, int d, const char *b) { return syscall(SYS_symlinkat, t, (long)d, b); }

static int put(const char *path, const char *s)
{
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0)
        return -1;
    long w = write(fd, s, strlen(s));
    close(fd);
    return w == (long)strlen(s) ? 0 : -1;
}

/* The file's bytes, "<errno>" when it cannot be opened. */
static const char *text(const char *path)
{
    char *buf = ring();
    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        snprintf(buf, 320, "<%s>", en(errno));
        return buf;
    }
    long n = read(fd, buf, 95);
    close(fd);
    if (n < 0)
        n = 0;
    buf[n] = 0;
    if (n > 0 && buf[n - 1] == '\n')
        buf[n - 1] = 0;
    return buf;
}

static const char *kind(mode_t m)
{
    return S_ISLNK(m) ? "link" : S_ISREG(m) ? "file" : S_ISDIR(m) ? "dir" : "other";
}

/* lstat's kind, mode, size and nlink of a path, or its errno. */
static const char *lst(const char *path)
{
    char *out = ring();
    struct stat s;
    if (lstat(path, &s) != 0)
        return en(errno);
    snprintf(out, 320, "%s %04o size %ld nlink %ld", kind(s.st_mode), (unsigned)(s.st_mode & 07777),
             (long)s.st_size, (long)s.st_nlink);
    return out;
}

/* stat's kind and nlink (a path followed), or its errno. */
static const char *st(const char *path)
{
    char *out = ring();
    struct stat s;
    if (stat(path, &s) != 0)
        return en(errno);
    snprintf(out, 320, "%s nlink %ld", kind(s.st_mode), (long)s.st_nlink);
    return out;
}

/* Whether two paths (stat a, lstat b) are one node. */
static int same(const char *a, const char *b, int follow_b)
{
    struct stat x, y;
    if (stat(a, &x) != 0)
        return -1;
    if ((follow_b ? stat(b, &y) : lstat(b, &y)) != 0)
        return -1;
    return x.st_dev == y.st_dev && x.st_ino == y.st_ino;
}

/* readlink's text, or its errno. */
static const char *rl(const char *path, size_t n)
{
    char *buf = ring();
    memset(buf, 0, 320);
    long r = readlink(path, buf, n);
    if (r < 0)
        return en(errno);
    buf[r] = 0;
    return buf;
}

/* A nap of a few of this kernel's ticks, so that a time a call sets
 * is later than every one set before it (t_tmpfs.c's). */
static void nap(void)
{
    struct timespec t = { 0, 30000000 };
    nanosleep(&t, NULL);
}
static int later(struct timespec a, struct timespec b)
{
    return b.tv_sec > a.tv_sec || (b.tv_sec == a.tv_sec && b.tv_nsec > a.tv_nsec);
}

/* The listing of a directory: each name with its d_type's letter. */
static const char *listing(const char *path)
{
    static char out[512];
    char buf[2048];
    out[0] = 0;
    int fd = open(path, O_RDONLY | O_DIRECTORY);
    if (fd < 0)
        return en(errno);
    long n;
    char names[16][64];
    char types[16];
    int k = 0;
    while ((n = syscall(SYS_getdents64, (long)fd, buf, (long)sizeof buf)) > 0) {
        for (long off = 0; off < n;) {
            struct {
                uint64_t ino;
                int64_t off;
                unsigned short reclen;
                unsigned char type;
                char name[];
            } *d = (void *)(buf + off);
            if (strcmp(d->name, ".") != 0 && strcmp(d->name, "..") != 0 && k < 16) {
                snprintf(names[k], sizeof names[k], "%s", d->name);
                types[k] = d->type == DT_LNK ? 'l' : d->type == DT_REG ? 'f' : d->type == DT_DIR ? 'd' : '?';
                k++;
            }
            off += d->reclen;
        }
    }
    close(fd);
    /* sorted, so that the order is not compared (t_tmpfs judges it) */
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            if (strcmp(names[j], names[i]) < 0) {
                char t[64];
                memcpy(t, names[i], 64);
                memcpy(names[i], names[j], 64);
                memcpy(names[j], t, 64);
                char c = types[i];
                types[i] = types[j];
                types[j] = c;
            }
    for (int i = 0; i < k; i++) {
        size_t l = strlen(out);
        snprintf(out + l, sizeof out - l, " %s:%c", names[i], types[i]);
    }
    return k ? out : " (empty)";
}

/* The free nodes statfs reports of a path's filesystem. */
static long ffree(const char *path)
{
    struct statfs f;
    return statfs(path, &f) == 0 ? (long)f.f_ffree : -1;
}

static void hard_links(void)
{
    struct stat a, b, d0, d1;
    put("/tmp/a", "hello");
    stat("/tmp/a", &a);
    stat("/tmp", &d0);
    nap();
    printf("t: link a b: %s\n", res(sys_link("/tmp/a", "/tmp/b")));
    stat("/tmp/a", &b);
    stat("/tmp", &d1);
    printf("t: after the link: a %s; b %s; one node %d\n", st("/tmp/a"), st("/tmp/b"), same("/tmp/a", "/tmp/b", 1));
    printf("t: the link moved: a's ctime %s, a's mtime %s, the directory's mtime %s, ctime %s\n",
           later(a.st_ctim, b.st_ctim) ? "up" : "kept", later(a.st_mtim, b.st_mtim) ? "up" : "kept",
           later(d0.st_mtim, d1.st_mtim) ? "up" : "kept", later(d0.st_ctim, d1.st_ctim) ? "up" : "kept");
    printf("t: b reads \"%s\"\n", text("/tmp/b"));
    int fd = open("/tmp/b", O_WRONLY | O_APPEND);
    long w = write(fd, " world", 6);
    close(fd);
    printf("t: appended through b: %ld; a reads \"%s\"\n", w, text("/tmp/a"));
    printf("t: listing:%s\n", listing("/tmp"));
    printf("t: unlink a: %s; a %s; b %s, reads \"%s\"\n", res(unlink("/tmp/a")), st("/tmp/a"), st("/tmp/b"),
           text("/tmp/b"));
    printf("t: link b a again: %s; nlink of b %s\n", res(sys_link("/tmp/b", "/tmp/a")), st("/tmp/b"));
    long f0 = ffree("/tmp");
    printf("t: three more names: %s %s %s; b %s; free nodes three fewer %d\n", res(sys_link("/tmp/b", "/tmp/c")),
           res(sys_link("/tmp/a", "/tmp/e")), res(sys_linkat(AT_FDCWD, "/tmp/c", AT_FDCWD, "/tmp/f", 0)), st("/tmp/b"),
           ffree("/tmp") == f0 - 3);
    unlink("/tmp/c");
    unlink("/tmp/e");
    unlink("/tmp/f");
    printf("t: three unlinked: b %s; free nodes back %d\n", st("/tmp/b"), ffree("/tmp") == f0);

    /* a name in a subdirectory, and the *at forms */
    mkdir("/tmp/sub", 0755);
    int t = open("/tmp", O_RDONLY | O_DIRECTORY), s = open("/tmp/sub", O_RDONLY | O_DIRECTORY);
    printf("t: linkat into sub by dirfds: %s; sub/b one node with b %d; sub nlink %s\n",
           res(sys_linkat(t, "b", s, "b", 0)), same("/tmp/b", "/tmp/sub/b", 0), st("/tmp/sub"));
    printf("t: link sub/b sub/c (relative to cwd /tmp): %s\n",
           (chdir("/tmp") == 0) ? res(sys_link("sub/b", "sub/c")) : en(errno));
    chdir("/");
    printf("t: b %s; unlink sub/b sub/c: %s %s; b %s\n", st("/tmp/b"), res(unlink("/tmp/sub/b")),
           res(unlink("/tmp/sub/c")), st("/tmp/b"));

    /* the refusals */
    printf("t: link of a missing name: %s; to an existing name: %s; to itself: %s\n",
           res(sys_link("/tmp/none", "/tmp/x")), res(sys_link("/tmp/b", "/tmp/a")), res(sys_link("/tmp/b", "/tmp/b")));
    printf("t: link of a directory: %s; of /tmp: %s; of /: %s\n", res(sys_link("/tmp/sub", "/tmp/x")),
           res(sys_link("/tmp", "/tmp/x")), res(sys_link("/", "/tmp/x")));
    printf("t: link across filesystems: /etc/motd into /tmp %s; /dev/null into /tmp %s; onto /etc/motd %s\n",
           res(sys_link("/etc/motd", "/tmp/x")), res(sys_link("/dev/null", "/tmp/x")),
           res(sys_link("/tmp/b", "/etc/motd")));
    printf("t: link under a missing parent: %s; under a file: %s; through a file: %s\n",
           res(sys_link("/tmp/b", "/tmp/nodir/x")), res(sys_link("/tmp/b", "/tmp/a/x")),
           res(sys_link("/tmp/a/x", "/tmp/x")));
    printf("t: link to the dots: %s %s; to /tmp/: %s; to /: %s\n", res(sys_link("/tmp/b", "/tmp/.")),
           res(sys_link("/tmp/b", "/tmp/sub/..")), res(sys_link("/tmp/b", "/tmp/")), res(sys_link("/tmp/b", "/")));
    printf("t: link to a new name with a slash: %s; to an existing one: %s; from a file with a slash: %s\n",
           res(sys_link("/tmp/b", "/tmp/x/")), res(sys_link("/tmp/b", "/tmp/a/")), res(sys_link("/tmp/b/", "/tmp/x")));
    printf("t: link of empty paths: %s %s\n", res(sys_link("", "/tmp/x")), res(sys_link("/tmp/b", "")));
    printf("t: linkat flags: AT_SYMLINK_NOFOLLOW %s; 0x1 %s; AT_REMOVEDIR %s\n",
           res(sys_linkat(AT_FDCWD, "/tmp/b", AT_FDCWD, "/tmp/x", AT_SYMLINK_NOFOLLOW)),
           res(sys_linkat(AT_FDCWD, "/tmp/b", AT_FDCWD, "/tmp/x", 1)),
           res(sys_linkat(AT_FDCWD, "/tmp/b", AT_FDCWD, "/tmp/x", AT_REMOVEDIR)));
    int f = open("/tmp/b", O_RDONLY);
    printf("t: linkat by a bad dirfd: old %s, new %s; by a file's: old %s, new %s\n",
           res(sys_linkat(99, "b", AT_FDCWD, "/tmp/x", 0)), res(sys_linkat(AT_FDCWD, "/tmp/b", 99, "x", 0)),
           res(sys_linkat(f, "b", AT_FDCWD, "/tmp/x", 0)), res(sys_linkat(AT_FDCWD, "/tmp/b", f, "x", 0)));
    printf("t: linkat with an absolute path ignores the dirfd: %s\n", res(sys_linkat(99, "/tmp/b", 99, "/tmp/x", 0)));
    unlink("/tmp/x");
    close(f);
    {
        char n255[256], n256[257];
        memset(n255, 'n', 255);
        n255[255] = 0;
        memset(n256, 'n', 256);
        n256[256] = 0;
        printf("t: link to a name of 255: %s, its nlink %s", res(sys_linkat(t, "b", t, n255, 0)), st("/tmp/b"));
        printf("; of 256: %s; unlink %s\n", res(sys_linkat(t, "b", t, n256, 0)), res(unlinkat(t, n255, 0)));
    }
    {
        mkdir("/tmp/gone", 0755);
        int g = open("/tmp/gone", O_RDONLY | O_DIRECTORY);
        rmdir("/tmp/gone");
        printf("t: link into a removed directory: %s; symlink into it: %s\n",
               res(sys_linkat(AT_FDCWD, "/tmp/b", g, "x", 0)), res(sys_symlinkat("x", g, "y")));
        close(g);
    }
    {
        int o = open("/tmp/b", O_RDONLY), q = open("/tmp/b", O_PATH), dd = open("/tmp/sub", O_RDONLY | O_DIRECTORY);
        int pp[2];
        pipe(pp);
        printf("t: AT_EMPTY_PATH: of an open file %s, nlink %s; of an O_PATH one %s; of a directory %s; "
               "of a pipe %s; of a bad descriptor %s; with a path %s\n",
               res(sys_linkat(o, "", AT_FDCWD, "/tmp/e1", AT_EMPTY_PATH)), st("/tmp/b"),
               res(sys_linkat(q, "", AT_FDCWD, "/tmp/e2", AT_EMPTY_PATH)),
               res(sys_linkat(dd, "", AT_FDCWD, "/tmp/e3", AT_EMPTY_PATH)),
               res(sys_linkat(pp[0], "", AT_FDCWD, "/tmp/e4", AT_EMPTY_PATH)),
               res(sys_linkat(99, "", AT_FDCWD, "/tmp/e5", AT_EMPTY_PATH)),
               res(sys_linkat(t, "b", AT_FDCWD, "/tmp/e6", AT_EMPTY_PATH)));
        printf("t: an empty path without it: %s\n", res(sys_linkat(o, "", AT_FDCWD, "/tmp/e7", 0)));
        unlink("/tmp/e1");
        unlink("/tmp/e2");
        unlink("/tmp/e6");
        int u = open("/tmp/u", O_RDWR | O_CREAT, 0644);
        unlink("/tmp/u");
        printf("t: AT_EMPTY_PATH of an unlinked open file: %s; onto an existing name: %s\n",
               res(sys_linkat(u, "", AT_FDCWD, "/tmp/e8", AT_EMPTY_PATH)),
               res(sys_linkat(u, "", AT_FDCWD, "/tmp/b", AT_EMPTY_PATH)));
        close(u);
        close(o);
        close(q);
        close(dd);
        close(pp[0]);
        close(pp[1]);
    }
    close(t);
    close(s);
    printf("t: unlink a, b: %s %s; rmdir sub %s\n", res(unlink("/tmp/a")), res(unlink("/tmp/b")),
           res(rmdir("/tmp/sub")));
}

/* Set the link's own times. Wait past the ctime tick so a second
 * access distinguishes default relatime from strictatime. */
static void link_times(const char *path, int follow)
{
    struct timespec old[2] = { { 1, 0 }, { 1, 0 } };
    struct stat a, b, c, target;
    char buf[8];
    int set = utimensat(AT_FDCWD, path, old, AT_SYMLINK_NOFOLLOW);
    int kept = !set && !lstat(path, &a) && a.st_atime == 1;
    nap();
    long first = follow ? stat(path, &target) : readlink(path, buf, sizeof buf);
    int moved = !lstat(path, &b) && kept && later(a.st_atim, b.st_atim);
    nap();
    long second = follow ? stat(path, &target) : readlink(path, buf, sizeof buf);
    int same_time = !lstat(path, &c) && moved && b.st_atime == c.st_atime &&
                    b.st_atim.tv_nsec == c.st_atim.tv_nsec;
    printf("t: %s %s: lstat kept %d, accesses ok %d, atime up %d then kept %d\n",
           follow ? "follow" : "readlink", path, kept, first >= 0 && second >= 0, moved, same_time);
}

/* Reset and inspect the link itself even when open sees a slash. */
static void link_open(const char *path, int flags, int slash)
{
    struct timespec old[2] = { { 1, 0 }, { 1, 0 } };
    struct stat st;
    char name[64];
    snprintf(name, sizeof name, "%s%s", path, slash ? "/" : "");
    int set = utimensat(AT_FDCWD, path, old, AT_SYMLINK_NOFOLLOW);
    const char *answer = op(name, flags);
    const char *times = set || lstat(path, &st) ? "failed" :
                        st.st_atime == 1 && st.st_atim.tv_nsec == 0 ? "kept" : "moved";
    const char *how = flags & O_PATH ? "O_EXCL|O_PATH" : flags & O_EXCL ? "O_EXCL" : "O_NOFOLLOW";
    printf("t: open %s O_CREAT|%s: %s, atime %s\n", name, how, answer, times);
}

/* Only the tmpfs data and index owners matter here. Kernel thread
 * units use neither. Linux has no frame census. */
static long link_frames(void)
{
    unsigned long w[FRAME_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    if (fd < 0)
        return -1;
    long frames = frame_words_quiet(fd, w) ? 0 : (long)(w[14] + w[15]);
    close(fd);
    return frames;
}

static void room(const char *when)
{
    struct statfs f;
    if (statfs("/tmp/m", &f))
        printf("t: %s statfs failed\n", when);
    else
        printf("t: %s free %ld available %ld\n", when, (long)f.f_bfree, (long)f.f_bavail);
}

static void link_pages(void)
{
    char target[129];
    memset(target, '/', 128);
    target[128] = 0;
    mkdir("/tmp/m", 0755);
    long frames = link_frames();
    printf("t: one page mount: %s\n", res(mount("tmpfs", "/tmp/m", "tmpfs", 0, "size=4096")));
    printf("t: 127 bytes: %s\n", res(sys_symlink(target + 1, "/tmp/m/s")));
    room("short");
    printf("t: 128 bytes: %s\n", res(sys_symlink(target, "/tmp/m/l")));
    room("long");
    link_times("/tmp/m/l", 1);
    long nodes = ffree("/tmp/m");
    printf("t: full existing: %s\n", res(sys_symlink(target, "/tmp/m/l")));
    printf("t: full new: %s\n", res(sys_symlink(target, "/tmp/m/new")));
    printf("t: failed link: %s, nodes back %d\n", lst("/tmp/m/new"), ffree("/tmp/m") == nodes);
    printf("t: full hard link: %s\n", res(sys_link("/tmp/m/l", "/tmp/m/alias")));
    unlink("/tmp/m/l");
    room("one name left");
    int fd = open("/tmp/m/alias", O_PATH | O_NOFOLLOW);
    unlink("/tmp/m/alias");
    room("held without names");
    close(fd);
    room("last close");
    printf("t: link frames back %d\n", link_frames() == frames);
    printf("t: reuse %s\n", res(sys_symlink(target, "/tmp/m/l")));
    struct timespec old[2] = { { 1, 0 }, { 1, 0 } };
    struct stat s;
    int set = utimensat(AT_FDCWD, "/tmp/m/l", old, AT_SYMLINK_NOFOLLOW);
    printf("t: remount read-only: %s\n", res(mount("tmpfs", "/tmp/m", "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    printf("t: read-only follow kept atime %d\n", !set && !stat("/tmp/m/l", &s) &&
           !lstat("/tmp/m/l", &s) && s.st_atime == 1);
    printf("t: unmount with long link: %s\n", res(umount("/tmp/m")));
    printf("t: unmount frames back %d\n", link_frames() == frames);
    rmdir("/tmp/m");
}

static void symlinks(void)
{
    put("/tmp/f", "target bytes");
    struct stat d0, d1;
    stat("/tmp", &d0);
    nap();
    long f0 = ffree("/tmp");
    printf("t: symlink f to /tmp/s: %s; free nodes one fewer %d\n", res(sys_symlink("/tmp/f", "/tmp/s")),
           ffree("/tmp") == f0 - 1);
    stat("/tmp", &d1);
    printf("t: the directory's mtime %s, ctime %s\n", later(d0.st_mtim, d1.st_mtim) ? "up" : "kept",
           later(d0.st_ctim, d1.st_ctim) ? "up" : "kept");
    printf("t: lstat s: %s; stat s: %s; one node with f %d\n", lst("/tmp/s"), st("/tmp/s"), same("/tmp/f", "/tmp/s", 1));
    {
        struct stat x;
        lstat("/tmp/s", &x);
        printf("t: the link's owner %u:%u; its times all set %d\n", (unsigned)x.st_uid, (unsigned)x.st_gid,
               x.st_mtim.tv_sec != 0 && x.st_ctim.tv_sec != 0 && x.st_atim.tv_sec != 0);
    }
    link_times("/tmp/s", 1);
    link_times("/tmp/s", 0);
    printf("t: readlink s: \"%s\"; into 4 bytes: \"%s\"; of f: %s; of /tmp: %s\n", rl("/tmp/s", 299),
           rl("/tmp/s", 4), rl("/tmp/f", 299), rl("/tmp", 299));
    printf("t: read through s: \"%s\"\n", text("/tmp/s"));
    umask(077);
    printf("t: symlink under umask 077: %s; lstat %s\n", res(sys_symlink("f", "/tmp/r")), lst("/tmp/r"));
    umask(022);
    printf("t: relative r reads \"%s\"; readlink \"%s\"\n", text("/tmp/r"), rl("/tmp/r", 299));
    mkdir("/tmp/d", 0755);
    printf("t: in a subdirectory: %s %s; d/up reads \"%s\"; d/abs reads \"%s\"\n",
           res(sys_symlink("../f", "/tmp/d/up")), res(sys_symlink("/tmp/s", "/tmp/d/abs")), text("/tmp/d/up"),
           text("/tmp/d/abs"));
    printf("t: a link to a directory: %s; through it: %s; stat %s; lstat %s\n", res(sys_symlink("d", "/tmp/dl")),
           text("/tmp/dl/up"), st("/tmp/dl"), lst("/tmp/dl"));
    printf("t: d's listing:%s\n", listing("/tmp/d"));
    printf("t: listing:%s\n", listing("/tmp"));

    /* the refusals */
    printf("t: symlink onto an existing name: %s; onto a link: %s; onto a directory: %s\n",
           res(sys_symlink("x", "/tmp/f")), res(sys_symlink("x", "/tmp/s")), res(sys_symlink("x", "/tmp/d")));
    printf("t: symlink under a missing parent: %s; under a file: %s; onto /etc/motd: %s\n",
           res(sys_symlink("x", "/tmp/nodir/y")), res(sys_symlink("x", "/tmp/f/y")), res(sys_symlink("x", "/etc/motd")));
    printf("t: symlink of an empty target: %s; to an empty name: %s; to the dots: %s %s; with a slash: %s\n",
           res(sys_symlink("", "/tmp/y")), res(sys_symlink("x", "")), res(sys_symlink("x", "/tmp/.")),
           res(sys_symlink("x", "/tmp/d/..")), res(sys_symlink("x", "/tmp/y/")));
    {
        char t255[256], n256[257];
        memset(t255, 't', 255);
        t255[255] = 0;
        memset(n256, 'n', 256);
        n256[256] = 0;
        int t = open("/tmp", O_RDONLY | O_DIRECTORY);
        printf("t: a target of 255: %s, lstat %s", res(sys_symlinkat(t255, t, "long")), lst("/tmp/long"));
        {
            struct stat x, y, z127, z128;
            char t127[128], t128[129];
            memset(t127, 'u', 127);
            t127[127] = 0;
            memset(t128, 'v', 128);
            t128[128] = 0;
            sys_symlink("short", "/tmp/short");
            sys_symlink(t127, "/tmp/l127");
            sys_symlink(t128, "/tmp/l128");
            lstat("/tmp/long", &x);
            lstat("/tmp/short", &y);
            lstat("/tmp/l127", &z127);
            lstat("/tmp/l128", &z128);
            printf("; st_blocks %ld, of 5 bytes %ld, of 127 %ld, of 128 %ld", (long)x.st_blocks, (long)y.st_blocks,
                   (long)z127.st_blocks, (long)z128.st_blocks);
            unlink("/tmp/short");
            unlink("/tmp/l127");
            unlink("/tmp/l128");
        }
        printf("; readlink of it the same %d", strcmp(rl("/tmp/long", 299), t255) == 0);
        printf("; a name of 256: %s; by a bad dirfd: %s\n", res(sys_symlinkat("x", t, n256)),
               res(sys_symlinkat("x", 99, "y")));
        unlinkat(t, "long", 0);
        close(t);
    }

    /* dangling, loops, chains */
    printf("t: a dangling link: %s; lstat %s; stat %s; open %s\n", res(sys_symlink("/tmp/made", "/tmp/dang")),
           lst("/tmp/dang"), st("/tmp/dang"), op("/tmp/dang", O_RDONLY));
    int excl = O_CREAT | O_EXCL | O_RDWR;
    link_open("/tmp/s", excl, 0);
    link_open("/tmp/dang", excl, 0);
    printf("t: made after O_EXCL: %s\n", st("/tmp/made"));
    link_open("/tmp/dang", O_CREAT | O_NOFOLLOW | O_RDWR, 0);
    printf("t: made after O_NOFOLLOW: %s\n", st("/tmp/made"));
    link_open("/tmp/s", excl, 1);
    link_open("/tmp/dang", excl, 1);
    link_open("/tmp/dl", excl, 1);
    link_open("/tmp/s", O_PATH | O_CREAT | O_EXCL, 0);
    link_open("/tmp/dang", O_PATH | O_CREAT | O_EXCL, 0);
    link_open("/tmp/dl", O_PATH | O_CREAT | O_EXCL, 1);
    printf("t: O_CREAT|O_EXCL with slash: root %s, dot %s, missing parent %s, file parent %s\n",
           op("/", excl), op("/tmp/./", excl), op("/tmp/nodir/x/", excl), op("/tmp/f/x/", excl));
    printf("t: O_CREAT through it: %s; made %s, mode %s; dang still %s\n", op("/tmp/dang", O_CREAT | O_WRONLY),
           st("/tmp/made"), lst("/tmp/made"), lst("/tmp/dang"));
    printf("t: O_CREAT again: %s; O_CREAT|O_EXCL now: %s\n", op("/tmp/dang", O_CREAT | O_WRONLY),
           op("/tmp/dang", O_CREAT | O_EXCL | O_WRONLY));
    sys_symlink("made2", "/tmp/d/rel");
    sys_symlink("rel", "/tmp/d/rel2");
    printf("t: O_CREAT through a relative chain in d: %s; d/made2 %s\n", op("/tmp/d/rel2", O_CREAT | O_RDWR),
           st("/tmp/d/made2"));
    sys_symlink("/tmp/nodir/x", "/tmp/dnp");
    sys_symlink("/tmp/slashed/", "/tmp/dsl");
    sys_symlink("/tmp/d", "/tmp/ddir");
    printf("t: O_CREAT through a link with no parent: %s; with a slash: %s; slashed %s; to a directory: %s\n",
           op("/tmp/dnp", O_CREAT | O_WRONLY), op("/tmp/dsl", O_CREAT | O_WRONLY), st("/tmp/slashed"),
           op("/tmp/ddir", O_CREAT | O_WRONLY));
    sys_symlink("loop2", "/tmp/loop1");
    sys_symlink("loop1", "/tmp/loop2");
    link_open("/tmp/loop1", excl, 0);
    printf("t: a loop: stat %s; lstat %s; open %s; O_CREAT %s; a path through it %s\n", st("/tmp/loop1"),
           lst("/tmp/loop1"), op("/tmp/loop1", O_RDONLY), op("/tmp/loop1", O_CREAT | O_WRONLY), st("/tmp/loop1/x"));
    printf("t: O_NOFOLLOW of s: %s; O_NOFOLLOW|O_PATH: %s\n", op("/tmp/s", O_RDONLY | O_NOFOLLOW),
           op("/tmp/s", O_PATH | O_NOFOLLOW));
    {
        char a[32], b[32];
        for (int i = 0; i < 41; i++) {
            snprintf(a, sizeof a, "/tmp/c%02d", i);
            snprintf(b, sizeof b, "c%02d", i + 1);
            if (i == 40)
                snprintf(b, sizeof b, "f");
            sys_symlink(b, a);
        }
        printf("t: a chain of 40: \"%s\"; of 41: %s; c40 \"%s\"\n", text("/tmp/c01"), text("/tmp/c00"),
               text("/tmp/c40"));
        for (int i = 0; i < 41; i++) {
            snprintf(a, sizeof a, "/tmp/c%02d", i);
            unlink(a);
        }
    }

    /* hard links of a link */
    printf("t: link of s (not followed): %s; s2 %s; s %s\n", res(sys_link("/tmp/s", "/tmp/s2")), lst("/tmp/s2"),
           lst("/tmp/s"));
    printf("t: linkat AT_SYMLINK_FOLLOW of s: %s; s3 %s; f %s; one node with f %d\n",
           res(sys_linkat(AT_FDCWD, "/tmp/s", AT_FDCWD, "/tmp/s3", AT_SYMLINK_FOLLOW)), lst("/tmp/s3"), st("/tmp/f"),
           same("/tmp/f", "/tmp/s3", 0));
    printf("t: linkat AT_SYMLINK_FOLLOW of a dangling link: %s; of a loop: %s; link of the loop: %s\n",
           res(sys_linkat(AT_FDCWD, "/tmp/dnp", AT_FDCWD, "/tmp/x", AT_SYMLINK_FOLLOW)),
           res(sys_linkat(AT_FDCWD, "/tmp/loop1", AT_FDCWD, "/tmp/x", AT_SYMLINK_FOLLOW)),
           res(sys_link("/tmp/loop1", "/tmp/x")));
    printf("t: x %s; unlink x %s\n", lst("/tmp/x"), res(unlink("/tmp/x")));
    printf("t: linkat AT_SYMLINK_FOLLOW of a link to a directory: %s; link of it: %s\n",
           res(sys_linkat(AT_FDCWD, "/tmp/dl", AT_FDCWD, "/tmp/x", AT_SYMLINK_FOLLOW)), res(sys_link("/tmp/dl", "/tmp/x")));
    unlink("/tmp/x");

    /* removal */
    printf("t: rmdir of a link to a directory: %s; with a slash: %s; unlink with a slash: %s\n", res(rmdir("/tmp/dl")),
           res(rmdir("/tmp/dl/")), res(unlink("/tmp/dl/")));
    printf("t: unlink s: %s; s2 %s; f %s, reads \"%s\"\n", res(unlink("/tmp/s")), lst("/tmp/s2"), st("/tmp/f"),
           text("/tmp/f"));
    f0 = ffree("/tmp");
    printf("t: unlink s2: %s; free nodes one more %d\n", res(unlink("/tmp/s2")), ffree("/tmp") == f0 + 1);
    const char *names[] = { "/tmp/r", "/tmp/dl", "/tmp/dang", "/tmp/made", "/tmp/dnp", "/tmp/dsl", "/tmp/ddir",
                            "/tmp/loop1", "/tmp/loop2", "/tmp/s3", "/tmp/f", "/tmp/d/up", "/tmp/d/abs",
                            "/tmp/d/rel", "/tmp/d/rel2", "/tmp/d/made2", "/tmp/slashed" };
    int bad = 0;
    for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++)
        if (unlink(names[i]) != 0 && strcmp(names[i], "/tmp/slashed") != 0)
            bad++;
    printf("t: the rest unlinked, refused %d; rmdir d %s\n", bad, res(rmdir("/tmp/d")));
}

/* A tmpfs of three nodes (nr_inodes=3: its root and two more) on a
 * directory of /tmp: a link across the two mounts is EXDEV; at the
 * limit a symlink is ENOSPC, a hard link takes no node. */
static void small_mount(void)
{
    mkdir("/tmp/m", 0755);
    printf("t: mount of nr_inodes=3 on /tmp/m: %s\n", res(mount("tmpfs", "/tmp/m", "tmpfs", 0, "nr_inodes=3")));
    put("/tmp/m/a", "a");
    put("/tmp/q", "q");
    printf("t: link across the mounts: in %s; out %s; symlink across them: %s\n",
           res(sys_link("/tmp/q", "/tmp/m/q")), res(sys_link("/tmp/m/a", "/tmp/q2")),
           res(sys_symlink("/tmp/q", "/tmp/m/s")));
    printf("t: free nodes %ld; another symlink: %s; a link: %s; onto a name there: %s %s; a's nlink %s\n",
           ffree("/tmp/m"), res(sys_symlink("x", "/tmp/m/s2")), res(sys_link("/tmp/m/a", "/tmp/m/a2")),
           res(sys_link("/tmp/m/a", "/tmp/m/s")), res(sys_symlink("x", "/tmp/m/a")), st("/tmp/m/a"));
    printf("t: through s: \"%s\"; unlink s %s; free nodes %ld\n", text("/tmp/m/s"), res(unlink("/tmp/m/s")),
           ffree("/tmp/m"));
    printf("t: link a a2: %s; free nodes %ld; a symlink: %s; unlink a: %s; free nodes %ld; a2 %s\n",
           res(sys_link("/tmp/m/a", "/tmp/m/a2")), ffree("/tmp/m"), res(sys_symlink("x", "/tmp/m/s")),
           res(unlink("/tmp/m/a")), ffree("/tmp/m"), st("/tmp/m/a2"));
    printf("t: unlink a2: %s; free nodes %ld\n", res(unlink("/tmp/m/a2")), ffree("/tmp/m"));
    {
        int u = open("/tmp/m/u", O_RDWR | O_CREAT, 0644);
        unlink("/tmp/m/u");
        put("/tmp/m/f", "f");
        printf("t: full nr_inodes, unlinked open file onto existing name: %s (ffree %ld)\n",
               res(sys_linkat(u, "", AT_FDCWD, "/tmp/m/f", AT_EMPTY_PATH)), ffree("/tmp/m"));
        /* Known difference (syscall/ABI.md, linkat): name_charge runs before
         * tmpfs_dir_insert, so at a full nr_inodes limit linking an unlinked
         * node to a free name answers ENOSPC here where Linux answers ENOENT. */
        printf("d: full nr_inodes, unlinked open file onto free name: %s\n",
               res(sys_linkat(u, "", AT_FDCWD, "/tmp/m/g", AT_EMPTY_PATH)));
        unlink("/tmp/m/f");
        close(u);
    }
    printf("t: free nodes %ld; umount %s\n", ffree("/tmp/m"), res(umount("/tmp/m")));
    unlink("/tmp/q");
    rmdir("/tmp/m");
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    struct stat r0, t0;
    if (stat("/", &r0) == 0 && stat("/tmp", &t0) == 0 && r0.st_dev == t0.st_dev)
        mount("tmpfs", "/tmp", "tmpfs", 0, 0);
    umask(022);
    printf("t: at the start /tmp lists:%s\n", listing("/tmp"));
    hard_links();
    symlinks();
    link_pages();
    small_mount();
    printf("t: at the end /tmp lists:%s\n", listing("/tmp"));
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
