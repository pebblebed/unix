/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of symbolic links (PLAN.md, f4a): hosted C against musl
 * 1.2.5, run as init on the reference Linux kernel and on this one
 * over the gate's initramfs (the links under /lnk, user/
 * initramfs.manifest), in test/diff's list since F4f. One "t: " line per fact both must agree on: what a path
 * through a link names, a link as the last component followed and
 * not, the limit on links followed and ELOOP, openat's O_NOFOLLOW,
 * O_PATH, O_PATH with O_NOFOLLOW and O_DIRECTORY on a link,
 * readlinkat (an empty path on an O_PATH link too), stat against
 * lstat and newfstatat's AT_SYMLINK_NOFOLLOW, faccessat, chdir and
 * exec through a link, and a directory's listing of its links. It
 * ends by sleeping, as t_file does. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

/* Which of nine objects a stat is of, by device and inode number; 0
 * for none of them (t_file.c's landmarks, and the link directory). */
static int landmark(const struct stat *st)
{
    static const char *const marks[] = { "/", "/etc", "/etc/motd", "/etc/empty", "/dev", "/dev/null",
                                         "/bin", "/lnk", "/bin/hello" };
    for (unsigned i = 0; i < sizeof marks / sizeof marks[0]; i++) {
        struct stat m;
        if (stat(marks[i], &m) == 0 && m.st_dev == st->st_dev && m.st_ino == st->st_ino)
            return (int)i + 1;
    }
    return 0;
}

/* The kind of a mode, as a letter. */
static char kind(mode_t m)
{
    return S_ISLNK(m) ? 'l' : S_ISDIR(m) ? 'd' : S_ISREG(m) ? 'f' : S_ISCHR(m) ? 'c' : '?';
}

/* readlinkat into a buffer of n bytes: the result, its errno, the
 * bytes it filled and whether the byte after them was left alone (a
 * readlink writes no NUL). */
static void readlink_line(const char *what, int dirfd, const char *path, size_t n)
{
    char buf[256];
    memset(buf, '#', sizeof buf);
    errno = 0;
    long r = syscall(SYS_readlinkat, (long)dirfd, path, buf, (long)n);
    int e = errno;
    int kept = r >= 0 && r < (long)sizeof buf - 1 ? buf[r] == '#' : -1;
    if (r >= 0 && r < (long)sizeof buf)
        buf[r] = 0;
    printf("t: readlink %s: %ld errno %d \"%s\" next kept %d\n", what, r, e, r > 0 ? buf : "", kept);
}

/* readlink, the call without a directory: as readlinkat at AT_FDCWD. */
static void readlink89_line(const char *what, const char *path, size_t n)
{
    char buf[256];
    memset(buf, '#', sizeof buf);
    errno = 0;
    long r = syscall(SYS_readlink, path, buf, (long)n);
    int e = errno;
    int kept = r >= 0 && r < (long)sizeof buf - 1 ? buf[r] == '#' : -1;
    if (r >= 0 && r < (long)sizeof buf)
        buf[r] = 0;
    printf("t: readlink89 %s: %ld errno %d \"%s\" next kept %d\n", what, r, e, r > 0 ? buf : "", kept);
}

/* The exec'd child: what it was started as, then exit 7. */
static void child_report(char **argv)
{
    printf("t: exec child: %s\n", argv[1]);
    fflush(stdout);
    _exit(7);
}

/* fork, execve the path, wait: the exec's errno in the child (exit
 * 100 + errno) or the child's own exit 7. */
static void exec_line(const char *path)
{
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        char *argv[] = { (char *)path, "child", (char *)path, NULL };
        char *envp[] = { NULL };
        execve(path, argv, envp);
        _exit(100 + errno);
    }
    int status = 0;
    waitpid(pid, &status, 0);
    int code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    printf("t: exec %s: exit %d\n", path, code);
}

int main(int argc, char **argv)
{
    if (argc == 3 && strcmp(argv[1], "child") == 0)
        child_report(argv + 1);

    struct stat st;
    char buf[256];

    /* what a path through links names: which object, or which error
     * (t_file.c's "names", with links in the path) */
    static const char *const names[] = {
        "/lnk/motd", "/lnk/rel", "/lnk/etc", "/lnk/etc/", "/lnk/etc/motd", "/lnk/etc/.",
        "/lnk/etc/..", "/lnk/etc/../bin", "/lnk/etcrel", "/lnk/etcrel/motd", "/lnk/etcrel/..",
        "/lnk/null", "/lnk/motd/", "/lnk/motd/x", "/lnk/motd/.", "/lnk/dangling", "/lnk/dangling/",
        "/lnk/dangling/x", "/lnk/loop1", "/lnk/loop1/x", "/lnk/self", "/lnk/chain", "/lnk/dot",
        "/lnk/dot/motd", "/lnk/dot/dot/dot/etc/motd", "/lnk/up", "/lnk/up/etc/motd", "/lnk/root",
        "/lnk/root/..", "/lnk/slash", "/lnk/slash/etc", "/lnk/hello", "/lnk/c01", "/lnk/c00",
        "/lnk/c40", "/lnk/c39/x", "/lnk/d/back", "/lnk/d/back/motd", "lnk/motd", "lnk/etc/motd",
        "motd", "etc/motd", "/lnk/./motd", "/lnk/../lnk/motd",
        /* a target that ends in a slash asks for a directory where the
         * link is the path's last, and asks nothing where more follows */
        "/lnk/fslash", "/lnk/fslash/", "/lnk/fslash/x", "/lnk/dslash", "/lnk/dslash/motd",
        "/lnk/dslash/../lnk/motd", "/lnk/tofs", "/lnk/tofs/", "/lnk/lslash", "/lnk/lslash/motd",
        "/lnk/lslash/..",
    };
    for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++) {
        if (i == 38)
            chdir("/");
        if (i == 40)
            chdir("/lnk");
        errno = 0;
        int sr = stat(names[i], &st);
        int se = errno;
        errno = 0;
        int lr = lstat(names[i], &st);
        int le = errno;
        int lk = lr == 0 ? kind(st.st_mode) : '-';
        stat(names[i], &st);
        printf("t: names %u %s: stat %d errno %d object %d; lstat %d errno %d kind %c\n", i, names[i], sr,
               se, sr == 0 ? landmark(&st) : -1, lr, le, lk);
    }
    chdir("/");

    /* the limit on links followed: a chain of 41, c00 to c40, the
     * last to /etc/motd */
    errno = 0;
    int fd = open("/lnk/c00", O_RDONLY);
    int e = errno;
    printf("t: limit: open 41 links %d errno %d\n", fd >= 0, e);
    if (fd >= 0)
        close(fd);
    errno = 0;
    fd = open("/lnk/c01", O_RDONLY);
    e = errno;
    printf("t: limit: open 40 links %d errno %d\n", fd >= 0, e);
    if (fd >= 0)
        close(fd);

    /* stat against lstat of a link: the target's, the link's own */
    int r = stat("/lnk/motd", &st);
    printf("t: stat link %d kind %c size %lld\n", r, kind(st.st_mode), (long long)st.st_size);
    r = lstat("/lnk/motd", &st);
    printf("t: lstat link %d kind %c size %lld mode %o nlink %d\n", r, kind(st.st_mode),
           (long long)st.st_size, st.st_mode & 07777, (int)st.st_nlink);
    r = lstat("/lnk/etc", &st);
    printf("t: lstat dir link %d kind %c size %lld\n", r, kind(st.st_mode), (long long)st.st_size);
    errno = 0;
    r = syscall(SYS_newfstatat, (long)AT_FDCWD, "/lnk/motd", &st, (long)AT_SYMLINK_NOFOLLOW);
    e = errno;
    printf("t: newfstatat nofollow %d errno %d kind %c\n", r, e, kind(st.st_mode));
    errno = 0;
    r = syscall(SYS_newfstatat, (long)AT_FDCWD, "/lnk/motd", &st, 0L);
    e = errno;
    printf("t: newfstatat follow %d errno %d kind %c\n", r, e, kind(st.st_mode));
    int dirfd = open("/lnk", O_RDONLY | O_DIRECTORY);
    errno = 0;
    r = syscall(SYS_newfstatat, (long)dirfd, "rel", &st, (long)AT_SYMLINK_NOFOLLOW);
    e = errno;
    printf("t: newfstatat dirfd nofollow %d errno %d kind %c size %lld\n", r, e, kind(st.st_mode),
           (long long)st.st_size);
    errno = 0;
    r = syscall(SYS_newfstatat, (long)dirfd, "rel", &st, 0L);
    e = errno;
    printf("t: newfstatat dirfd follow %d errno %d object %d\n", r, e, r == 0 ? landmark(&st) : -1);

    /* openat on a link as the last component */
    static const struct { const char *path; int flags; } opens[] = {
        { "/lnk/motd", O_RDONLY },
        { "/lnk/motd", O_RDONLY | O_NOFOLLOW },
        { "/lnk/etc/motd", O_RDONLY | O_NOFOLLOW },
        { "/etc/motd", O_RDONLY | O_NOFOLLOW },
        { "/lnk/motd", O_PATH },
        { "/lnk/motd", O_PATH | O_NOFOLLOW },
        { "/lnk/dangling", O_PATH | O_NOFOLLOW },
        { "/lnk/loop1", O_PATH | O_NOFOLLOW },
        { "/lnk/loop1", O_PATH },
        { "/lnk/etc", O_RDONLY | O_DIRECTORY },
        { "/lnk/motd", O_RDONLY | O_DIRECTORY },
        { "/lnk/etc", O_RDONLY | O_DIRECTORY | O_NOFOLLOW },
        { "/lnk/etc", O_PATH | O_DIRECTORY | O_NOFOLLOW },
        { "/lnk/etc/", O_RDONLY | O_NOFOLLOW },
        { "/lnk/dangling", O_RDONLY },
        { "/lnk/loop1", O_RDONLY },
        { "/lnk/self", O_RDONLY },
        { "/lnk/null", O_RDWR },
        { "/lnk/chain", O_RDONLY },
    };
    for (unsigned i = 0; i < sizeof opens / sizeof opens[0]; i++) {
        errno = 0;
        fd = open(opens[i].path, opens[i].flags);
        e = errno;
        int fr = fd >= 0 ? fstat(fd, &st) : -1;
        int obj = fr == 0 && !S_ISLNK(st.st_mode) ? landmark(&st) : -1;
        char k = fr == 0 ? kind(st.st_mode) : '-';
        printf("t: open %s 0%o: %d errno %d fstat %d kind %c object %d\n", opens[i].path, opens[i].flags,
               fd >= 0, e, fr, k, obj);
        if (fd >= 0)
            close(fd);
    }
    fd = open("/lnk/rel", O_RDONLY);
    long got = read(fd, buf, sizeof buf - 1);
    if (got > 0 && buf[got - 1] == '\n')
        got--;
    buf[got > 0 ? got : 0] = 0;
    printf("t: read through a link %ld: %s\n", got, buf);
    close(fd);

    /* readlinkat */
    readlink_line("abs", AT_FDCWD, "/lnk/motd", 100);
    readlink_line("rel", AT_FDCWD, "/lnk/rel", 100);
    readlink_line("short", AT_FDCWD, "/lnk/rel", 4);
    readlink_line("zero", AT_FDCWD, "/lnk/rel", 0);
    readlink_line("zero, a file", AT_FDCWD, "/etc/motd", 0);
    readlink_line("zero, missing", AT_FDCWD, "/nowhere", 0);
    /* the size is an int: -1 is EINVAL, and bits above 32 are not read */
    readlink_line("negative, missing", AT_FDCWD, "/nowhere", (size_t)-1);
    readlink_line("past 32 bits", AT_FDCWD, "/lnk/rel", ((size_t)1 << 32) + 4);
    readlink89_line("rel", "/lnk/rel", 100);
    readlink89_line("short", "/lnk/rel", 4);
    readlink89_line("zero, missing", "/nowhere", 0);
    /* a buffer outside the user half, or unmapped: EFAULT at the copy,
     * after the lookup (a missing path is ENOENT first) */
    static const struct { const char *what, *path; long buf; } bad_bufs[] = {
        { "unmapped", "/lnk/rel", 16 },
        { "kernel half", "/lnk/rel", (long)0xffff800000000000UL },
        { "unmapped, missing", "/nowhere", 16 },
    };
    for (unsigned i = 0; i < sizeof bad_bufs / sizeof bad_bufs[0]; i++) {
        errno = 0;
        long r = syscall(SYS_readlinkat, (long)AT_FDCWD, bad_bufs[i].path, bad_bufs[i].buf, 100L);
        int e = errno;
        printf("t: readlink buffer %s: %ld errno %d\n", bad_bufs[i].what, r, e);
    }
    readlink_line("missing", AT_FDCWD, "/nowhere", 100);
    readlink_line("dangling", AT_FDCWD, "/lnk/dangling", 100);
    readlink_line("loop", AT_FDCWD, "/lnk/loop1", 100);
    readlink_line("chain", AT_FDCWD, "/lnk/chain", 100);
    readlink_line("through a link", AT_FDCWD, "/lnk/etc/motd", 100);
    readlink_line("dir link", AT_FDCWD, "/lnk/etc", 100);
    readlink_line("dir link slash", AT_FDCWD, "/lnk/etc/", 100);
    readlink_line("a file", AT_FDCWD, "/etc/motd", 100);
    readlink_line("dirfd", dirfd, "rel", 100);
    readlink_line("dirfd link to dir", dirfd, "etc", 100);
    fd = open("/lnk/motd", O_PATH | O_NOFOLLOW);
    readlink_line("O_PATH link empty", fd, "", 100);
    close(fd);
    fd = open("/lnk/motd", O_PATH);
    readlink_line("O_PATH target empty", fd, "", 100);
    close(fd);

    /* faccessat: the target's, a dangling link's none */
    static const struct { const char *path; int mode; } access_cases[] = {
        { "/lnk/motd", F_OK }, { "/lnk/motd", R_OK }, { "/lnk/motd", X_OK }, { "/lnk/hello", X_OK },
        { "/lnk/dangling", F_OK }, { "/lnk/loop1", F_OK }, { "/lnk/etc/motd", R_OK }, { "/lnk/null", W_OK },
    };
    for (unsigned i = 0; i < sizeof access_cases / sizeof access_cases[0]; i++) {
        errno = 0;
        r = syscall(SYS_faccessat, (long)AT_FDCWD, access_cases[i].path, (long)access_cases[i].mode);
        e = errno;
        printf("t: faccessat %s %d: %d errno %d\n", access_cases[i].path, access_cases[i].mode, r, e);
    }

    /* chdir through a link: the directory is the target, its path the
     * target's */
    errno = 0;
    r = chdir("/lnk/etc");
    e = errno;
    char *cwd = getcwd(buf, sizeof buf);
    printf("t: chdir dir link %d errno %d cwd %s\n", r, e, cwd ? cwd : "(null)");
    r = stat("motd", &st);
    printf("t: then stat motd %d object %d\n", r, r == 0 ? landmark(&st) : -1);
    r = stat("..", &st);
    printf("t: then stat .. %d object %d\n", r, r == 0 ? landmark(&st) : -1);
    chdir("/lnk");
    errno = 0;
    r = chdir("etcrel");
    e = errno;
    cwd = getcwd(buf, sizeof buf);
    printf("t: chdir relative dir link %d errno %d cwd %s\n", r, e, cwd ? cwd : "(null)");
    chdir("/");
    static const char *const chdirs[] = { "/lnk/motd", "/lnk/dangling", "/lnk/loop1", "/lnk/dot", "/lnk/root" };
    for (unsigned i = 0; i < sizeof chdirs / sizeof chdirs[0]; i++) {
        errno = 0;
        r = chdir(chdirs[i]);
        e = errno;
        cwd = getcwd(buf, sizeof buf);
        printf("t: chdir %s %d errno %d cwd %s\n", chdirs[i], r, e, cwd ? cwd : "(null)");
        chdir("/");
    }

    /* exec through a link */
    exec_line("/lnk/me");
    exec_line("/lnk/merel");
    exec_line("/lnk/dangling");
    exec_line("/lnk/loop1");
    exec_line("/lnk/etc");

    /* the listing of a directory of links: each name with its type */
    /* (one call or several: this kernel hands out a chunk of records
     * a call, syscall/ABI.md) */
    char ents[4096];
    int links = 0, dirs = 0, others = 0;
    for (;;) {
        long n = syscall(SYS_getdents64, (long)dirfd, ents, (long)sizeof ents);
        if (n <= 0)
            break;
        for (long off = 0; off < n;) {
            struct dirent *d = (struct dirent *)(ents + off);
            if (strcmp(d->d_name, ".") != 0 && strcmp(d->d_name, "..") != 0) {
                if (d->d_type == DT_LNK)
                    links++;
                else if (d->d_type == DT_DIR)
                    dirs++;
                else
                    others++;
            }
            off += d->d_reclen;
        }
    }
    printf("t: listing /lnk: %d links %d dirs %d others\n", links, dirs, others);
    close(dirfd);

    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
