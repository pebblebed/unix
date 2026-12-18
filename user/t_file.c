/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The fourth differential test (test/diff/run.sh, syscall/ABI.md):
 * files. Hosted C against musl 1.2.5, run as init on the reference
 * Linux kernel and on this one over the same initramfs
 * (user/initramfs.manifest), printing one "t: " line per fact both
 * must agree on: the archive's files read, stat, directories listed,
 * descriptors duplicated and closed, the devices, the current
 * directory, and the errors. Nothing that differs by design: the
 * initramfs is writable on Linux and read-only here, so the link
 * we make is in /tmp, writable on both. The last section remounts
 * the reference root read-only so that both answer for a
 * read-only root (EROFS among the answers); the terminal is
 * user/t_tty.c's. It ends by sleeping, so neither kernel has an
 * init exit to react to. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/sysmacros.h>
#include <unistd.h>

static int by_name(const void *a, const void *b)
{
    return strcmp(*(char *const *)a, *(char *const *)b);
}

/* The names in a directory, through getdents64, sorted: the order a
 * filesystem lists them in is its own. */
/* Which of seven objects a stat is of, by device and inode number; 0 for none of them. */
static int landmark(const struct stat *st)
{
    static const char *const marks[] = { "/", "/etc", "/etc/motd", "/etc/empty", "/dev", "/dev/null", "/bin" };
    for (unsigned i = 0; i < sizeof marks / sizeof marks[0]; i++) {
        struct stat m;
        if (stat(marks[i], &m) == 0 && m.st_dev == st->st_dev && m.st_ino == st->st_ino)
            return (int)i + 1;
    }
    return 0;
}

static void list_dir(const char *path)
{
    int fd = open(path, O_RDONLY | O_DIRECTORY);
    printf("t: opendir %s %d\n", path, fd >= 0);
    char buf[1024];
    char *names[64];
    int n = 0;
    for (;;) {
        long got = syscall(SYS_getdents64, fd, buf, sizeof buf);
        if (got <= 0) {
            printf("t: getdents64 end %ld\n", got);
            break;
        }
        for (long off = 0; off < got;) {
            struct dirent *d = (struct dirent *)(buf + off);
            if (n < 64)
                names[n++] = strdup(d->d_name);
            off += d->d_reclen;
        }
    }
    qsort(names, (size_t)n, sizeof names[0], by_name);
    printf("t: %s has %d entries:", path, n);
    for (int i = 0; i < n; i++)
        printf(" %s", names[i]);
    printf("\n");
    close(fd);
}

/* Which of the four events a pipe end reports now, with a zero
 * timeout; the rest (POLLRDNORM, POLLWRNORM) masked off, Linux's own. */
static int pipe_events(int fd)
{
    struct pollfd pf = { .fd = fd, .events = POLLIN | POLLOUT };
    if (poll(&pf, 1, 0) < 0)
        return -1;
    return pf.revents & (POLLIN | POLLOUT | POLLHUP | POLLERR);
}

/* The byte at position i of a stream: a pattern that shows a byte
 * out of place. */
static unsigned char pat(long i)
{
    return (unsigned char)(i * 7 + 3);
}

/* Read exactly n bytes, by as many reads as it takes: how a pipe
 * splits a stream between reads is each kernel's own. Whether the
 * bytes are positions from..from+n-1 of the pattern, or -1 on an
 * early end. */
static int read_pat(int fd, long from, long n)
{
    static unsigned char in[4096];
    long have = 0;
    int ok = 1;
    while (have < n) {
        long want = n - have < (long)sizeof in ? n - have : (long)sizeof in;
        long got = read(fd, in, (size_t)want);
        if (got <= 0)
            return -1;
        for (long i = 0; i < got; i++)
            ok &= in[i] == pat(from + have + i);
        have += got;
    }
    return ok;
}

/* Read up to n bytes into buf, by as many reads as it takes, ending
 * early only at the end of the file: the count read. */
static long read_full(int fd, unsigned char *buf, long n)
{
    long have = 0;
    while (have < n) {
        long got = read(fd, buf + have, (size_t)(n - have));
        if (got <= 0)
            break;
        have += got;
    }
    return have;
}

/* A writer of `recs` records of PIPE_BUF bytes, each all `letter`;
 * exits 6 when every write took its whole record, else 7. */
static void record_writer(int fd, int letter, int recs)
{
    static unsigned char rec[4096];
    memset(rec, letter, sizeof rec);
    int ok = 1;
    for (int i = 0; i < recs; i++)
        ok &= write(fd, rec, sizeof rec) == (long)sizeof rec;
    _exit(ok ? 6 : 7);
}

/* The exec'd child: its argument descriptors' state, then exit 7. */
/* One line of the path helpers' cases: the call's result, its errno
 * (read before anything else runs) and one fact of the result. */
static void resolve_line(const char *what, long r, int fact)
{
    int e = errno;
    printf("t: resolve %s %ld errno %d %d\n", what, r, e, fact);
}

static void child_check(char **argv)
{
    int keep = atoi(argv[2]), drop = atoi(argv[3]);
    printf("t: after exec: kept %d dropped %d\n", fcntl(keep, F_GETFD) >= 0, fcntl(drop, F_GETFD) < 0);
    fflush(stdout);
    _exit(7);
}

/* Check the raw syscall and musl's wrapper independently. With zero
 * flags musl uses the older three-argument faccessat. */
static void access_at(const char *what, long dir, const char *path, long mode, long flags)
{
    errno = 0;
    long raw = syscall(SYS_faccessat2, dir, (long)path, mode, flags);
    int re = errno;
    errno = 0;
    int libc = faccessat((int)dir, path, (int)mode, (int)flags);
    int le = errno;
    printf("t: faccessat2 %s mode %lx flags %lx: %ld errno %d musl %d errno %d\n",
           what, mode, flags, raw, re, libc, le);
}

/* Raw calls bypass musl's empty-name shortcut. Compare the complete
 * records locally, including the kernel's own inode and timestamps. */
static int at_stat(long fd, const char *path, struct stat *st, long flags)
{
    return syscall(SYS_newfstatat, fd, path, st, flags) < 0 ? errno : 0;
}

static int at_access(long fd, const char *path, int mode, int flags)
{
    return syscall(SYS_faccessat2, fd, path, mode, flags) < 0 ? errno : 0;
}

static void empty_fd(const char *name, long fd)
{
    const int e = AT_EMPTY_PATH;
    struct stat a = {0}, b = {0};
    int r = fd == AT_FDCWD ? stat(".", &a) : syscall(SYS_fstat, fd, &a);
    int err = at_stat(fd, "", &b, e);
    printf("t: empty %s stat %d same %d access", name, err,
           !err && !r && !memcmp(&a, &b, sizeof a));
    for (int mode = 0; mode <= 8; mode++)
        printf(" %d", at_access(fd, "", mode, e));
    printf("\n");
    printf("t: empty %s missing %d/%d relative %d/%d flagged %d/%d\n", name,
           at_stat(fd, "", &b, 0), at_access(fd, "", F_OK, 0),
           at_stat(fd, ".", &b, 0), at_access(fd, ".", F_OK, 0),
           at_stat(fd, ".", &a, e), at_access(fd, ".", F_OK, e));
    printf("t: empty %s flags %d/%d unknown %d/%d fault %d\n", name,
           at_stat(fd, "", &a, e | AT_SYMLINK_NOFOLLOW | AT_NO_AUTOMOUNT),
           at_access(fd, "", F_OK, e | AT_SYMLINK_NOFOLLOW | AT_EACCESS),
           at_stat(fd, "", &b, e | 1), at_access(fd, "", F_OK, e | 1),
           at_stat(fd, "", (void *)1, e));
}

static void empty_files(void)
{
    int p[2];
    if (pipe(p) < 0)
        return;
    int fds[] = { p[0], p[1], socket(AF_UNIX, SOCK_STREAM, 0),
                  socket(AF_UNIX, SOCK_DGRAM, 0), epoll_create1(0), eventfd(0, 0) };
    const char *names[] = { "reader", "writer", "stream", "dgram", "epoll", "eventfd" };
    struct stat st[6] = {0};
    for (int i = 0; i < 6; i++) {
        empty_fd(names[i], fds[i]);
        if (!at_stat(fds[i], "", &st[i], AT_EMPTY_PATH))
            printf("t: empty %s mode %o links %lu size %ld block %ld blocks %ld inode %d\n",
                   names[i], st[i].st_mode, st[i].st_nlink, st[i].st_size,
                   st[i].st_blksize, st[i].st_blocks, st[i].st_ino != 0);
        close(fds[i]);
    }
    printf("t: same inode pipe %d sockets %d anon %d\n", st[0].st_ino == st[1].st_ino,
           st[2].st_ino == st[3].st_ino, st[4].st_ino == st[5].st_ino);
    empty_fd("closed", p[0]);
    empty_fd("invalid", -1);
    empty_fd("cwd", AT_FDCWD);
}

static void access_paths(void)
{
    int dir = open("/etc", O_RDONLY | O_DIRECTORY);
    int file = open("/etc/motd", O_RDONLY);
    int path = open("/etc/motd", O_PATH);
    int link = open("/lnk/dangling", O_PATH | O_NOFOLLOW);
    const int nofollow = AT_SYMLINK_NOFOLLOW;
    const int empty = AT_EMPTY_PATH;
    const int cwd = AT_FDCWD;
    static const int modes[] = { F_OK, R_OK, W_OK, X_OK };
    for (unsigned i = 0; i < sizeof modes / sizeof modes[0]; i++) {
        access_at("relative file", dir, "motd", modes[i], AT_EACCESS);
        access_at("link", cwd, "/lnk/motd", modes[i], nofollow);
        access_at("dangling", cwd, "/lnk/dangling", modes[i], nofollow);
    }
    access_at("follow file", cwd, "/lnk/motd", X_OK, 0);
    access_at("follow dangling", cwd, "/lnk/dangling", F_OK, AT_EACCESS);
    access_at("nofollow dangling", cwd, "/lnk/dangling", F_OK, nofollow | AT_EACCESS);
    access_at("file link slash", cwd, "/lnk/motd/", F_OK, nofollow);
    access_at("dir link slash", cwd, "/lnk/etc/", F_OK, nofollow);
    access_at("dangling slash", cwd, "/lnk/dangling/", F_OK, nofollow);
    access_at("cwd", cwd, "", F_OK, empty);
    access_at("zero-extended cwd", (unsigned)cwd, "", F_OK, empty);
    access_at("directory", dir, "", X_OK, empty | AT_EACCESS);
    access_at("file", file, "", F_OK, empty);
    access_at("file", file, "", X_OK, empty);
    access_at("O_PATH", path, "", R_OK, empty);
    access_at("link fd", link, "", F_OK, empty | nofollow | AT_EACCESS);
    access_at("bad fd", 99, "", F_OK, empty);
    access_at("empty without flag", 99, "", F_OK, 0);
    access_at("nonempty", dir, "motd", R_OK, empty);
    access_at("relative to file", file, "motd", F_OK, empty);
    access_at("upper bits", dir, "motd", 1L << 32, 1L << 32);
    empty_fd("O_PATH file", path);
    empty_fd("O_PATH link", link);
    int pd = open("/etc", O_PATH | O_DIRECTORY);
    empty_fd("O_PATH dir", pd);
    close(pd);
    close(link);
    close(path);
    close(file);
    close(dir);

    /* Invalid arguments win even over a fault copying the name. */
    access_at("missing", cwd, "/nowhere", F_OK, AT_SYMLINK_FOLLOW);
    access_at("missing", cwd, "/nowhere", 8, AT_EACCESS);
    access_at("bad pointer", cwd, (char *)1, F_OK, AT_EACCESS);
    access_at("bad pointer", cwd, (char *)1, F_OK, 1);
    access_at("bad pointer", cwd, (char *)-1, 8, nofollow);
    access_at("null", cwd, NULL, F_OK, empty);
}

/* Observe the shared status through a duplicate. Compare all the
 * other bits against this kernel's own starting flags. */
static void nonblock(const char *name, int fd, int *ro)
{
    int other = dup(fd), before = fcntl(other, F_GETFL);
    int values[] = { 1, 0, -1, 42, 0 };
    int ok = before >= 0;
    for (int i = 0; i < 5; i++) {
        int expected = values[i] ? before | O_NONBLOCK : before;
        int r = ioctl(fd, FIONBIO, &values[i]);
        ok &= r == 0 && fcntl(other, F_GETFL) == expected;
    }
    int r = ioctl(fd, FIONBIO, ro);
    int set = fcntl(other, F_GETFL) == (before | O_NONBLOCK);
    int bad = ioctl(fd, FIONBIO, NULL) < 0 ? errno : 0;
    printf("t: FIONBIO %s toggle %d readonly %d %d fault %d unchanged %d\n",
           name, ok, r, set, bad, fcntl(other, F_GETFL) == (before | O_NONBLOCK));
    close(other);
    close(fd);
}

static void inq(const char *name, int fd)
{
    int out[] = { 99, 1234 };
    int err = ioctl(fd, FIONREAD, out) < 0 ? errno : 0;
    int bad = ioctl(fd, FIONREAD, NULL) < 0 ? errno : 0;
    printf("t: FIONREAD %s errno %d count %d guard %d bad %d\n", name, err, out[0], out[1], bad);
}

static void inq_tests(int *ro)
{
    unsigned char tty[64] = {0};
    long tc = syscall(SYS_ioctl, 1, 0xdead00000000UL | TCGETS, tty);
    long win = syscall(SYS_ioctl, 1, ~0xffffffffUL | TIOCGWINSZ, tty);
    printf("t: ioctl upper tty %ld %ld\n", tc, win);

    int p[2], one = 1, n = -1;
    char b[2];
    if (pipe(p) == 0) {
        inq("empty pipe", p[0]);
        long r = syscall(SYS_ioctl, p[0], 0xdead00005421UL, &one);
        printf("t: ioctl upper FIONBIO %ld set %d\n", r, !!(fcntl(p[0], F_GETFL) & O_NONBLOCK));
        write(p[1], "abcdef", 6);
        read(p[0], b, sizeof b);
        r = syscall(SYS_ioctl, p[0], 0xffffffff0000541bUL, &n);
        printf("t: ioctl upper FIONREAD %ld %d\n", r, n);
        inq("writer", p[1]);
        close(p[1]);
        printf("t: FIONREAD readonly %d\n", ioctl(p[0], FIONREAD, ro) < 0 ? errno : 0);
        inq("reader", p[0]);
        close(p[0]);
    }

    mkfifo("/tmp/inq", 0600);
    int fd = open("/tmp/inq", O_RDWR);
    write(fd, "xyz", 3);
    inq("fifo", fd);
    close(fd);
    unlink("/tmp/inq");

    fd = open("/tmp/inq", O_CREAT | O_RDWR, 0600);
    inq("empty file", fd);
    write(fd, "abcde", 5);
    lseek(fd, 2, SEEK_SET);
    inq("tmpfs", fd);
    lseek(fd, 9, SEEK_SET);
    inq("past EOF", fd);
    lseek(fd, 0x100000007L, SEEK_SET);
    inq("large offset", fd);
    close(fd);
    unlink("/tmp/inq");

    inq("bad fd", -1);
    const char *names[] = { "archive", "directory", "path", "null", "eventfd", "epoll" };
    int fds[] = { open("/etc/motd", O_RDONLY), open("/", O_RDONLY), open("/", O_PATH),
                  open("/dev/null", O_RDONLY), eventfd(0, 0), epoll_create1(0) };
    for (unsigned i = 0; i < sizeof fds / sizeof fds[0]; i++) {
        inq(names[i], fds[i]);
        close(fds[i]);
    }
}

static void nonblock_tests(void)
{
    int *ro = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ro == MAP_FAILED) {
        puts("t: FIONBIO mmap failed");
        return;
    }
    *ro = 1;
    printf("t: FIONBIO protect %d\n", mprotect(ro, 4096, PROT_READ));
    inq_tests(ro);
    nonblock("file", open("/etc/motd", O_RDONLY | O_APPEND), ro);
    nonblock("directory", open("/", O_RDONLY), ro);
    nonblock("null", open("/dev/null", O_RDWR), ro);
    nonblock("epoll", epoll_create1(0), ro);
    nonblock("eventfd", eventfd(0, 0), ro);
    int p[2];
    if (pipe(p) == 0) {
        nonblock("pipe read", p[0], ro);
        nonblock("pipe write", p[1], ro);
    }
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, p) == 0) {
        nonblock("unix stream", p[0], ro);
        close(p[1]);
    }
    if (socketpair(AF_UNIX, SOCK_DGRAM, 0, p) == 0) {
        nonblock("unix dgram", p[0], ro);
        close(p[1]);
    }
    int fd = open("/", O_PATH);
    for (int i = 0; i < 2; i++) {
        int good = ioctl(fd, FIONBIO, ro) < 0 ? errno : 0;
        int bad = ioctl(fd, FIONBIO, NULL) < 0 ? errno : 0;
        printf("t: FIONBIO %s %d %d\n", i ? "closed" : "path", good, bad);
        if (!i)
            close(fd);
    }
    munmap(ro, 4096);
}

/* Use the same file for both passes. Socket calls distinguish a
 * valid non-socket (ENOTSOCK) from a missing descriptor (EBADF).
 * Print failures as negative errno and normalize addresses. */
static void raw_fd(const char *name, long r)
{
    printf("t: raw %s %ld\n", name, r < 0 ? -errno : r);
}

static void descriptor_width(void)
{
    const unsigned long high = 0xdead000000000000UL;
    const char *path = "tmp/width";
    int file = open(path, O_CREAT | O_EXCL | O_RDWR, 0600);
    if (file < 0)
        return;
    for (int pass = 0; pass < 2; pass++) {
        printf("t: raw descriptors %s\n", pass ? "high bits" : "-1");
        unsigned long fd = pass ? high | (unsigned)file : 0xffffffffL;
        unsigned long dir = pass ? high | (unsigned)AT_FDCWD : 0xffffffffL;
        char b[256] = { 0 };
        struct stat st;
        struct iovec vec = { b, 1 };
        struct flock lock = { .l_type = F_WRLCK, .l_whence = SEEK_SET };
        raw_fd("write", syscall(SYS_write, fd, b, 1));
        raw_fd("writev", syscall(SYS_writev, fd, &vec, 1));
        raw_fd("lseek", syscall(SYS_lseek, fd, 0, SEEK_SET));
        raw_fd("read", syscall(SYS_read, fd, b, 1));
        raw_fd("readv", syscall(SYS_readv, fd, &vec, 1));
        raw_fd("pread", syscall(SYS_pread64, fd, b, 1, 0));
        raw_fd("pwrite", syscall(SYS_pwrite64, fd, b, 1, 0));
        raw_fd("fstat", syscall(SYS_fstat, fd, &st));
        raw_fd("fstatfs", syscall(SYS_fstatfs, fd, b));
        raw_fd("getdents64", syscall(SYS_getdents64, fd, b, sizeof b));
        raw_fd("fsync", syscall(SYS_fsync, fd));
        raw_fd("fdatasync", syscall(SYS_fdatasync, fd));
        raw_fd("ftruncate", syscall(SYS_ftruncate, fd, 4096));
        raw_fd("fchmod", syscall(SYS_fchmod, fd, 0600));
        raw_fd("fchown", syscall(SYS_fchown, fd, 0, 0));
        raw_fd("fchmodat", syscall(SYS_fchmodat, dir, path, 0600));
        raw_fd("fchownat", syscall(SYS_fchownat, dir, path, 0, 0, 0));
        raw_fd("faccessat", syscall(SYS_faccessat, dir, path, F_OK));
        raw_fd("readlinkat", syscall(SYS_readlinkat, dir, path, b, sizeof b));
        raw_fd("fcntl", syscall(SYS_fcntl, fd, F_GETFD));
        raw_fd("getlk", syscall(SYS_fcntl, fd, F_GETLK, &lock));
        raw_fd("flock", syscall(SYS_flock, fd, LOCK_UN));
        raw_fd("ioctl", syscall(SYS_ioctl, fd, FIONREAD, b));
        long addr = syscall(SYS_mmap, NULL, 4096, PROT_READ, MAP_PRIVATE, fd, 0);
        raw_fd("mmap", addr < 0 ? addr : 0);
        if (addr >= 0)
            munmap((void *)addr, 4096);

        struct msghdr msg = { 0 };
        struct sockaddr sa = { .sa_family = AF_UNIX };
        socklen_t len = sizeof sa;
        int opt = 1;
        raw_fd("bind", syscall(SYS_bind, fd, &sa, sizeof sa));
        raw_fd("listen", syscall(SYS_listen, fd, 1));
        raw_fd("accept", syscall(SYS_accept, fd, NULL, NULL));
        raw_fd("accept4", syscall(SYS_accept4, fd, NULL, NULL, 0));
        raw_fd("sockname", syscall(SYS_getsockname, fd, &sa, &len));
        raw_fd("peername", syscall(SYS_getpeername, fd, &sa, &len));
        raw_fd("getsockopt", syscall(SYS_getsockopt, fd, SOL_SOCKET, SO_TYPE, b, &len));
        raw_fd("setsockopt", syscall(SYS_setsockopt, fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof opt));
        raw_fd("sendto", syscall(SYS_sendto, fd, b, 1, 0, NULL, 0));
        raw_fd("recvfrom", syscall(SYS_recvfrom, fd, b, 1, 0, NULL, NULL));
        raw_fd("sendmsg", syscall(SYS_sendmsg, fd, &msg, 0));
        raw_fd("recvmsg", syscall(SYS_recvmsg, fd, &msg, 0));
        raw_fd("shutdown", syscall(SYS_shutdown, fd, SHUT_RDWR));

        long copy = syscall(SYS_dup, fd);
        raw_fd("dup", copy);
        if (copy >= 0)
            close(copy);
        raw_fd("dup2", syscall(SYS_dup2, fd, high | 50));
        raw_fd("dup3", syscall(SYS_dup3, fd, high | 50, O_CLOEXEC));
        raw_fd("close", syscall(SYS_close, fd));
    }
    close(50);
    unlink(path);
}

int main(int argc, char **argv)
{
    if (argc == 4 && strcmp(argv[1], "child") == 0)
        child_check(argv);

    descriptor_width();
    nonblock_tests();

    /* a file of the archive, read whole */
    int fd = open("/etc/motd", O_RDONLY);
    printf("t: open /etc/motd %d\n", fd >= 0);
    char buf[256];
    long got = read(fd, buf, sizeof buf - 1);
    buf[got > 0 ? got : 0] = 0;
    printf("t: read %ld bytes: %s", got, buf);
    printf("t: read at end %ld\n", read(fd, buf, sizeof buf));
    printf("t: lseek to 8 %ld\n", lseek(fd, 8, SEEK_SET));
    got = read(fd, buf, 2);
    buf[got > 0 ? got : 0] = 0;
    printf("t: read %ld after lseek: %s\n", got, buf);
    printf("t: lseek end %ld, cur %ld\n", lseek(fd, 0, SEEK_END), lseek(fd, 0, SEEK_CUR));
    printf("t: lseek negative %ld errno %d\n", lseek(fd, -100, SEEK_SET), errno);
    struct stat st;
    printf("t: fstat %d regular %d size %lld nlink %d\n", fstat(fd, &st), S_ISREG(st.st_mode),
           (long long)st.st_size, (int)st.st_nlink);
    printf("t: fstat mode %o uid %d\n", st.st_mode & 0777, (int)st.st_uid);
    printf("t: write to a read-only descriptor %ld errno %d\n", write(fd, "x", 1), errno);
    printf("t: close %d, close again %d errno %d\n", close(fd), close(fd), errno);
    printf("t: read a closed descriptor %ld errno %d\n", read(fd, buf, 1), errno);

    /* the fourth access mode, 3, and O_PATH: handles that neither
     * read nor write */
    fd = open("/etc/motd", 3);
    errno = 0;
    printf("t: open with access mode 3 %d read %ld errno %d", fd >= 0, read(fd, buf, 1), errno);
    errno = 0;
    printf(" write %ld errno %d fstat %d\n", write(fd, "x", 1), errno, fstat(fd, &st));
    close(fd);
    fd = open("/dev/null", O_PATH);
    errno = 0;
    printf("t: O_PATH %d read %ld errno %d fstat %d chr %d\n", fd >= 0, read(fd, buf, 1), errno, fstat(fd, &st),
           S_ISCHR(st.st_mode));
    close(fd);

    /* a short read into a small buffer, then the rest */
    fd = open("/etc/hostname", O_RDONLY);
    got = read(fd, buf, 4);
    buf[got > 0 ? got : 0] = 0;
    printf("t: read 4 of hostname: %s\n", buf);
    got = read(fd, buf, 100);
    buf[got > 0 ? got : 0] = 0;
    printf("t: then %ld: %s", got, buf);
    close(fd);

    /* stdio over the file layer */
    FILE *f = fopen("/etc/motd", "r");
    char line[128];
    printf("t: fgets %s", fgets(line, sizeof line, f) ? line : "(null)\n");
    printf("t: fgets at end %d\n", fgets(line, sizeof line, f) == NULL);
    fclose(f);

    /* the errors of a lookup */
    errno = 0;
    printf("t: open missing %d errno %d\n", open("/etc/missing", O_RDONLY), errno);
    errno = 0;
    printf("t: open through a file %d errno %d\n", open("/etc/motd/x", O_RDONLY), errno);
    errno = 0;
    printf("t: open a directory and read %d", (fd = open("/etc", O_RDONLY)) >= 0);
    printf(" %ld errno %d\n", read(fd, buf, 10), errno);
    close(fd);
    errno = 0;
    printf("t: open a file O_DIRECTORY %d errno %d\n", open("/etc/motd", O_RDONLY | O_DIRECTORY), errno);
    errno = 0;
    printf("t: open with a trailing slash %d errno %d\n", open("/etc/motd/", O_RDONLY), errno);
    errno = 0;
    printf("t: open O_EXCL on an existing file %d errno %d\n",
           open("/etc/motd", O_RDONLY | O_CREAT | O_EXCL, 0644), errno);

    /* stat by path, of the devices too */
    printf("t: stat /etc %d dir %d\n", stat("/etc", &st), S_ISDIR(st.st_mode));
    printf("t: stat /etc/empty nlink %d\n", (int)st.st_nlink >= 2);
    printf("t: stat /dev/null %d chr %d major %d minor %d\n", stat("/dev/null", &st), S_ISCHR(st.st_mode),
           (int)major(st.st_rdev), (int)minor(st.st_rdev));
    printf("t: stat /dev/zero %d chr %d major %d minor %d mode %o\n", stat("/dev/zero", &st),
           S_ISCHR(st.st_mode), (int)major(st.st_rdev), (int)minor(st.st_rdev), st.st_mode & 0777);
    printf("t: lstat /bin/hello %d regular %d exec %d\n", lstat("/bin/hello", &st), S_ISREG(st.st_mode),
           (st.st_mode & 0111) != 0);
    errno = 0;
    printf("t: stat missing %d errno %d\n", stat("/nowhere", &st), errno);
    printf("t: stat . %d dir %d\n", stat(".", &st), S_ISDIR(st.st_mode));
    printf("t: stat /../etc/../etc/./motd %d size %lld\n", stat("/../etc/../etc/./motd", &st),
           (long long)st.st_size);

    /* what a path names, case by case (files/INVARIANTS.md, "Path walk"): which object, or which error.
     * An object is told by its device and inode numbers against seven landmarks, so the line is the
     * same on any kernel that names the same object. */
    static char longname[300];
    static char longdir[320];
    memset(longname, 'a', 299);
    longname[0] = '/';
    memcpy(longdir, "/etc/", 5);
    memset(longdir + 5, 'a', 299);
    memcpy(longdir + 5 + 299, "/x", 2);
    /* Not here: a name longer than NAME_MAX under a file ("/etc/motd/aaa..."), ENOTDIR on Linux. A
     * path that long is longer than this kernel's PATH_MAX_KERNEL and is ENAMETOOLONG before the walk
     * sees it (files/INVARIANTS.md, "Path walk"); the walk's own answer there is ENOTDIR (vfs.c,
     * path_component). */
    static const char *const names[] = {
        "/", "//", "/.", "/..", "/../..", "/etc/", "/etc//", "/etc/.", "/etc/..", "//etc///motd",
        "/etc/./motd", "/etc/motd/.", "/etc/motd/..", "/etc/motd//", "/etc/missing/", "/etc/missing/..",
        "/etc/missing/x", "/etc/motd/x/..", "/etc/empty/..", "/etc/empty/../motd", "/dev/../etc/motd",
        "/dev/./null", "/dev/null/", "/dev/null/.", "/bin/../dev/../etc", longname, longdir,
        ".", "..", "./", "../", "../..", "motd", "motd/", "./motd", "../etc/motd", "empty/../motd",
        "empty/..", "../dev/null", "missing/..", "",
    };
    chdir("/etc");
    for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++) {
        errno = 0;
        int sr = stat(names[i], &st);
        int se = errno;
        printf("t: names %u: %d errno %d object %d\n", i, sr, se, sr == 0 ? landmark(&st) : -1);
    }
    chdir("/");

    /* directories */
    list_dir("/etc");
    list_dir("/dev");
    list_dir("/");

    /* /dev/zero and /dev/null */
    fd = open("/dev/zero", O_RDWR);
    memset(buf, 0x55, sizeof buf);
    got = read(fd, buf, 200);
    int zeros = 1;
    for (int i = 0; i < 200; i++)
        if (buf[i] != 0)
            zeros = 0;
    printf("t: /dev/zero read %ld zeros %d tail kept %d\n", got, zeros, (unsigned char)buf[200] == 0x55);
    printf("t: /dev/zero write %ld\n", write(fd, buf, 77));
    printf("t: /dev/zero lseek %ld\n", lseek(fd, 1000, SEEK_SET));
    close(fd);
    fd = open("/dev/null", O_RDWR);
    printf("t: /dev/null read %ld write %ld\n", read(fd, buf, 100), write(fd, buf, 100));
    printf("t: /dev/null fstat chr %d\n", fstat(fd, &st) == 0 && S_ISCHR(st.st_mode));
    close(fd);

    /* a large read of zeros, longer than any chunk */
    fd = open("/dev/zero", O_RDONLY);
    static unsigned char big[70000];
    memset(big, 1, sizeof big);
    got = read(fd, big, sizeof big);
    long nonzero = 0;
    for (size_t i = 0; i < sizeof big; i++)
        nonzero += big[i] != 0;
    printf("t: /dev/zero big read %ld nonzero %ld\n", got, nonzero);
    close(fd);

    /* descriptors: dup, dup2, dup3, fcntl, close-on-exec */
    fd = open("/etc/motd", O_RDONLY | O_CLOEXEC);
    int d = dup(fd);
    printf("t: dup gives the next descriptor %d\n", d == fd + 1);
    printf("t: dup shares the position %ld\n", lseek(d, 0, SEEK_CUR));
    read(fd, buf, 8);
    printf("t: position through the copy %ld\n", lseek(d, 0, SEEK_CUR));
    printf("t: cloexec on the original %d, not on the copy %d\n", fcntl(fd, F_GETFD), fcntl(d, F_GETFD));
    printf("t: dup2 onto 10 %d\n", dup2(fd, 10));
    printf("t: dup2 onto itself %d\n", dup2(fd, fd));
    errno = 0;
    printf("t: dup3 onto itself %d errno %d\n", dup3(fd, fd, 0), errno);
    printf("t: dup3 with cloexec %d flag %d\n", dup3(fd, 11, O_CLOEXEC), fcntl(11, F_GETFD));
    printf("t: fcntl F_DUPFD from 20 %d\n", fcntl(fd, F_DUPFD, 20));
    printf("t: fcntl F_GETFL %d\n", fcntl(fd, F_GETFL) & O_ACCMODE);
    printf("t: fcntl F_SETFL nonblock %d then %d\n", fcntl(fd, F_SETFL, O_NONBLOCK),
           (fcntl(fd, F_GETFL) & O_NONBLOCK) != 0);
    printf("t: fcntl F_SETFD %d then %d\n", fcntl(d, F_SETFD, FD_CLOEXEC), fcntl(d, F_GETFD));
    errno = 0;
    printf("t: dup of a closed descriptor %d errno %d\n", dup(99), errno);
    errno = 0;
    printf("t: fcntl of a closed descriptor %d errno %d\n", fcntl(99, F_GETFD), errno);
    close(fd); close(d); close(10); close(11); close(20);

    /* descriptors as Linux refuses them (PLAN.md, F1b's c11): an
     * O_PATH descriptor serves fstat, fcntl's dups, F_GETFD, F_SETFD
     * and F_GETFL and nothing else (EBADF); fcntl looks the
     * descriptor up before the request; F_DUPFD's minimum is bounded
     * by RLIMIT_NOFILE (EINVAL) */
    {
        int pr = open("/etc/motd", O_PATH);
        int pd = open("/etc", O_PATH | O_DIRECTORY);
        int pc = open("/dev/null", O_PATH);
        long r1, e1, r2, e2, r3, e3, r4, e4, r5, e5;
        struct stat ps;
        char tio[64];
        errno = 0; r1 = lseek(pr, 0, SEEK_SET); e1 = errno;
        errno = 0; r2 = syscall(SYS_ioctl, (long)pc, 0x5401L, (long)tio); e2 = errno;
        errno = 0; r3 = syscall(SYS_getdents64, (long)pd, (long)buf, (long)sizeof buf); e3 = errno;
        errno = 0; r4 = fstat(pd, &ps); e4 = errno;
        printf("t: O_PATH lseek %ld errno %ld ioctl %ld errno %ld getdents64 %ld errno %ld fstat %ld errno %ld dir %d\n",
               r1, e1, r2, e2, r3, e3, r4, e4, r4 == 0 && S_ISDIR(ps.st_mode));
        errno = 0; r1 = syscall(SYS_fcntl, (long)pr, (long)F_SETFL, (long)O_NONBLOCK); e1 = errno;
        errno = 0; r2 = syscall(SYS_fcntl, (long)pr, 9999L, 0L); e2 = errno;
        errno = 0; r3 = syscall(SYS_fcntl, (long)pr, (long)F_GETFL, 0L); e3 = errno;
        errno = 0; r4 = syscall(SYS_fcntl, (long)pr, (long)F_GETFD, 0L); e4 = errno;
        errno = 0; r5 = syscall(SYS_fcntl, (long)pr, (long)F_DUPFD, 40L); e5 = errno;
        printf("t: O_PATH fcntl F_SETFL %ld errno %ld unknown %ld errno %ld F_GETFL path %d errno %ld"
               " F_GETFD %ld errno %ld F_DUPFD %ld errno %ld\n",
               r1, e1, r2, e2, r3 >= 0 && (r3 & O_PATH) != 0, e3, r4, e4, r5, e5);
        close(40);
        errno = 0; r1 = syscall(SYS_fcntl, 99L, 9999L, 0L); e1 = errno;
        errno = 0; r2 = syscall(SYS_fcntl, (long)pr, (long)F_DUPFD, 1L << 20); e2 = errno;
        errno = 0; r3 = syscall(SYS_fcntl, (long)pr, (long)F_DUPFD_CLOEXEC, 5000L); e3 = errno;
        errno = 0; r4 = syscall(SYS_fcntl, (long)pr, (long)F_DUPFD, (1L << 32) + 41); e4 = errno;
        printf("t: fcntl unknown on a closed descriptor %ld errno %ld, F_DUPFD from 1<<20 %ld errno %ld,"
               " F_DUPFD_CLOEXEC from 5000 %ld errno %ld, F_DUPFD from 2^32+41 %ld errno %ld\n",
               r1, e1, r2, e2, r3, e3, r4, e4);
        if (r4 >= 0)
            close((int)r4);
        close(pr); close(pd); close(pc);
    }

    /* the current directory */
    char cwd[128];
    printf("t: getcwd %s\n", getcwd(cwd, sizeof cwd));
    printf("t: chdir /etc %d\n", chdir("/etc"));
    printf("t: getcwd %s\n", getcwd(cwd, sizeof cwd));
    fd = open("motd", O_RDONLY);
    printf("t: open relative %d\n", fd >= 0);
    close(fd);
    printf("t: chdir empty %d\n", chdir("empty"));
    printf("t: getcwd %s\n", getcwd(cwd, sizeof cwd));
    errno = 0;
    printf("t: getcwd too small %d errno %d\n", getcwd(cwd, 4) == NULL, errno);
    printf("t: chdir .. %d\n", chdir(".."));
    printf("t: getcwd %s\n", getcwd(cwd, sizeof cwd));
    errno = 0;
    printf("t: chdir to a file %d errno %d\n", chdir("motd"), errno);
    errno = 0;
    printf("t: chdir missing %d errno %d\n", chdir("nowhere"), errno);
    printf("t: chdir / %d\n", chdir("/"));

    /* openat, faccessat, access */
    int etc = open("/etc", O_RDONLY | O_DIRECTORY);
    fd = openat(etc, "motd", O_RDONLY);
    printf("t: openat relative to a directory %d\n", fd >= 0);
    close(fd);
    errno = 0;
    printf("t: openat relative to a file %d errno %d\n", openat(0, "motd", O_RDONLY), errno);
    printf("t: fstatat %d\n", fstatat(etc, "hostname", &st, 0) == 0 && st.st_size == 10);
    printf("t: faccessat F_OK %d\n", faccessat(etc, "motd", F_OK, 0));
    close(etc);
    printf("t: access F_OK %d R_OK %d X_OK of hello %d\n", access("/etc/motd", F_OK), access("/etc/motd", R_OK),
           access("/bin/hello", X_OK));
    errno = 0;
    printf("t: access X_OK of a text file %d errno %d\n", access("/etc/noexec", X_OK), errno);
    errno = 0;
    printf("t: access missing %d errno %d\n", access("/etc/missing", F_OK), errno);
    errno = 0;
    printf("t: readlink of a file %ld errno %d\n", readlink("/etc/motd", buf, sizeof buf), errno);

    /* the path helpers (files/resolve.lean, start_dir and resolve):
     * dirfd, the empty path and AT_EMPTY_PATH, by raw calls (musl's
     * fstatat takes an empty path with AT_EMPTY_PATH on a descriptor to
     * SYS_fstat). The cwd is /; 99 is no descriptor. */
    {
        struct stat rs;
        int rf = open("/etc/motd", O_RDONLY);
        long rr;
        int dir;
        /* an empty path with AT_EMPTY_PATH and AT_FDCWD: the cwd */
        errno = 0;
        rr = syscall(SYS_newfstatat, (long)AT_FDCWD, (long)"", (long)&rs, (long)AT_EMPTY_PATH);
        dir = rr == 0 && S_ISDIR(rs.st_mode);
        resolve_line("stat AT_FDCWD empty AT_EMPTY_PATH", rr, dir);
        /* an empty path with AT_EMPTY_PATH on a descriptor: its own
         * file, a directory or not (a pipe's is owed: ENOTDIR here) */
        struct stat ms;
        int reg;
        fstat(rf, &ms);
        errno = 0;
        rr = syscall(SYS_newfstatat, (long)rf, (long)"", (long)&rs, (long)AT_EMPTY_PATH);
        reg = rr == 0 && S_ISREG(rs.st_mode) && rs.st_size == ms.st_size;
        resolve_line("stat file empty AT_EMPTY_PATH", rr, reg);
        errno = 0;
        resolve_line("stat bad empty AT_EMPTY_PATH",
                     syscall(SYS_newfstatat, 99L, (long)"", (long)&rs, (long)AT_EMPTY_PATH), 0);
        /* an absolute path: dirfd not looked at */
        int size;
        errno = 0;
        rr = syscall(SYS_newfstatat, 99L, (long)"/etc/motd", (long)&rs, 0L);
        size = rr == 0 && rs.st_size == ms.st_size;
        resolve_line("stat bad absolute", rr, size);
        errno = 0;
        rr = syscall(SYS_newfstatat, (long)rf, (long)"/etc/motd", (long)&rs, 0L);
        size = rr == 0 && rs.st_size == ms.st_size;
        resolve_line("stat file absolute", rr, size);
        errno = 0;
        rr = syscall(SYS_openat, 99L, (long)"/etc/motd", (long)O_RDONLY, 0L);
        resolve_line("openat bad absolute", rr >= 0, 0);
        if (rr >= 0)
            close((int)rr);
        errno = 0;
        resolve_line("readlinkat bad absolute",
                     syscall(SYS_readlinkat, 99L, (long)"/etc/motd", (long)buf, (long)sizeof buf), 0);
        /* an empty path without AT_EMPTY_PATH: ENOENT before dirfd */
        errno = 0;
        resolve_line("stat bad empty", syscall(SYS_newfstatat, 99L, (long)"", (long)&rs, 0L), 0);
        errno = 0;
        resolve_line("stat file empty", syscall(SYS_newfstatat, (long)rf, (long)"", (long)&rs, 0L), 0);
        errno = 0;
        resolve_line("openat bad empty", syscall(SYS_openat, 99L, (long)"", (long)O_RDONLY, 0L), 0);
        errno = 0;
        resolve_line("readlinkat file empty",
                     syscall(SYS_readlinkat, (long)rf, (long)"", (long)buf, (long)sizeof buf), 0);
        /* readlinkat looks an empty path up from dirfd itself, with no
         * AT_EMPTY_PATH (grain c15): EBADF for no descriptor, ENOENT
         * for what is not a link (the cwd, a directory, an O_PATH
         * handle, a pipe) */
        {
            int rd = open("/etc", O_RDONLY | O_DIRECTORY);
            int rp = open("/etc/motd", O_PATH);
            int rq = open("/etc", O_PATH | O_DIRECTORY);
            int pp[2] = { -1, -1 };
            int piped = pipe(pp) == 0;
            errno = 0;
            resolve_line("readlinkat bad empty",
                         syscall(SYS_readlinkat, 99L, (long)"", (long)buf, (long)sizeof buf), 0);
            errno = 0;
            resolve_line("readlinkat AT_FDCWD empty",
                         syscall(SYS_readlinkat, (long)AT_FDCWD, (long)"", (long)buf, (long)sizeof buf), 0);
            errno = 0;
            resolve_line("readlinkat dir empty",
                         syscall(SYS_readlinkat, (long)rd, (long)"", (long)buf, (long)sizeof buf), rd >= 0);
            errno = 0;
            resolve_line("readlinkat O_PATH file empty",
                         syscall(SYS_readlinkat, (long)rp, (long)"", (long)buf, (long)sizeof buf), rp >= 0);
            errno = 0;
            resolve_line("readlinkat O_PATH dir empty",
                         syscall(SYS_readlinkat, (long)rq, (long)"", (long)buf, (long)sizeof buf), rq >= 0);
            errno = 0;
            resolve_line("readlinkat pipe empty",
                         syscall(SYS_readlinkat, (long)pp[0], (long)"", (long)buf, (long)sizeof buf), piped);
            if (piped) {
                close(pp[0]);
                close(pp[1]);
            }
            close(rq);
            close(rp);
            close(rd);
        }
        close(rf);
    }

    /* exec of something that is not an executable */
    errno = 0;
    printf("t: exec a text file %d errno %d\n", execl("/etc/noexec", "noexec", (char *)0), errno);
    errno = 0;
    printf("t: exec a directory %d errno %d\n", execl("/etc", "etc", (char *)0), errno);
    errno = 0;
    printf("t: exec missing %d errno %d\n", execl("/bin/missing", "missing", (char *)0), errno);

    /* pipes: a parent and a child, the end of the file at the last
     * writer's close, EPIPE at the last reader's, the flags */
    int pfd[2], status = 0;
    printf("t: pipe %d\n", pipe(pfd));
    printf("t: pipe ends %d %d\n", pfd[0], pfd[1]);
    printf("t: fstat pipe fifo %d\n", fstat(pfd[0], &st) == 0 && S_ISFIFO(st.st_mode));
    errno = 0;
    printf("t: lseek pipe %ld errno %d\n", lseek(pfd[0], 0, SEEK_SET), errno);
    errno = 0;
    printf("t: read the write end %ld errno %d, write the read end %ld errno %d\n", read(pfd[1], buf, 1), errno,
           write(pfd[0], "x", 1), errno);
    fflush(stdout);
    pid_t pw = fork();
    if (pw == 0) {
        close(pfd[0]);
        for (int i = 0; i < 1000; i++) {              /* more than a pipe holds at once: the writer sleeps */
            char line[16];
            int n = snprintf(line, sizeof line, "%04d\n", i);
            if (write(pfd[1], line, (size_t)n) != n)
                _exit(2);
        }
        close(pfd[1]);
        _exit(3);
    }
    close(pfd[1]);
    long total = 0, lines = 0;
    for (;;) {
        got = read(pfd[0], buf, 37);                 /* odd sizes: records straddle reads */
        if (got <= 0)
            break;
        total += got;
        for (long i = 0; i < got; i++)
            lines += buf[i] == '\n';
    }
    printf("t: pipe read %ld bytes %ld lines, then %ld\n", total, lines, got);
    waitpid(pw, &status, 0);
    printf("t: writer exited %d\n", WIFEXITED(status) ? WEXITSTATUS(status) : -1);
    close(pfd[0]);

    printf("t: pipe2 cloexec nonblock %d\n", pipe2(pfd, O_CLOEXEC | O_NONBLOCK));
    printf("t: both ends cloexec %d %d, nonblock %d %d\n", fcntl(pfd[0], F_GETFD), fcntl(pfd[1], F_GETFD),
           (fcntl(pfd[0], F_GETFL) & O_NONBLOCK) != 0, (fcntl(pfd[1], F_GETFL) & O_NONBLOCK) != 0);
    errno = 0;
    printf("t: empty nonblocking read %ld errno %d\n", read(pfd[0], buf, 10), errno);
    printf("t: write %ld read %ld\n", write(pfd[1], "hello", 5), read(pfd[0], buf, 10));
    signal(SIGPIPE, SIG_IGN);
    close(pfd[0]);
    errno = 0;
    printf("t: write with no reader %ld errno %d\n", write(pfd[1], "x", 1), errno);
    close(pfd[1]);
    int qfd[2];
    pipe(qfd);
    close(qfd[1]);
    printf("t: read with no writer %ld\n", read(qfd[0], buf, 10));
    close(qfd[0]);
    errno = 0;
    printf("t: pipe2 bad flags %d errno %d\n", pipe2(pfd, O_APPEND), errno);
    int dupped = dup(0);
    printf("t: dup over a pipe's descriptors %d\n", dupped >= 0);
    close(dupped);
    /* a pointer that faults: EFAULT, and no descriptor left installed
     * (the next one made has the number the last one had; Linux copies
     * the two numbers out before it installs either: PLAN.md, c13) */
    errno = 0;
    printf("t: pipe2 bad pointer %ld errno %d\n", syscall(SYS_pipe2, (int *)16, 0), errno);
    int after = dup(0);
    printf("t: no descriptor left by it %d\n", after == dupped);
    close(after);
    errno = 0;
    printf("t: pipe bad pointer %ld errno %d\n", syscall(SYS_pipe, (int *)16), errno);
    after = dup(0);
    printf("t: none left by pipe either %d\n", after == dupped);
    close(after);

    /* the pipe as files/pipe2.lean has it (PLAN.md, the pipe's row,
     * g2). A 5000-byte write, more than this kernel's ring holds, from
     * a child, read back in three parts, in order, after 3000 bytes
     * have moved the ring's start so the write wraps it; then the end
     * of the file once the writer is gone and the bytes drained. */
    static unsigned char out[5000];
    pipe(pfd);
    for (long i = 0; i < 3000; i++)
        out[i] = pat(i);
    printf("t: pipe 3000 in %ld, back in order %d\n", write(pfd[1], out, 3000), read_pat(pfd[0], 0, 3000));
    fflush(stdout);
    pw = fork();
    if (pw == 0) {
        close(pfd[0]);
        for (long i = 0; i < 5000; i++)
            out[i] = pat(3000 + i);
        _exit(write(pfd[1], out, 5000) == 5000 ? 4 : 5);
    }
    close(pfd[1]);
    int r1 = read_pat(pfd[0], 3000, 1700);
    int r2 = read_pat(pfd[0], 4700, 1700);
    int r3 = read_pat(pfd[0], 6400, 1600);
    printf("t: pipe 5000 across the wrap, in order %d %d %d\n", r1, r2, r3);
    waitpid(pw, &status, 0);
    printf("t: wrap writer exited %d\n", WIFEXITED(status) ? WEXITSTATUS(status) : -1);
    printf("t: drained, no writer: read %ld\n", read(pfd[0], buf, 10));
    close(pfd[0]);

    /* two writers at once, each writing records of PIPE_BUF bytes of
     * one letter: a write of at most PIPE_BUF goes in whole on both
     * kernels (here through the write's stage frame, files/rw.lean,
     * PLAN.md g7a), so every record the reader finds at a multiple of
     * PIPE_BUF in the stream is one letter throughout */
    pipe(pfd);
    fflush(stdout);
    pid_t wa = fork();
    if (wa == 0) {
        close(pfd[0]);
        record_writer(pfd[1], 'a', 16);
    }
    pid_t wb = fork();
    if (wb == 0) {
        close(pfd[0]);
        record_writer(pfd[1], 'b', 16);
    }
    close(pfd[1]);
    static unsigned char rec[4096];
    long recs = 0, mixed = 0, as = 0, bs = 0, tail;
    while ((tail = read_full(pfd[0], rec, sizeof rec)) == (long)sizeof rec) {
        long same = 1;
        for (long i = 1; i < tail; i++)
            same &= rec[i] == rec[0];
        recs++;
        mixed += !same;
        as += same && rec[0] == 'a';
        bs += same && rec[0] == 'b';
    }
    close(pfd[0]);
    int sa, sb;
    waitpid(wa, &sa, 0);
    waitpid(wb, &sb, 0);
    printf("t: two writers: %ld records of 4096, %ld mixed, %ld a, %ld b, tail %ld\n",
           recs, mixed, as, bs, tail);
    printf("t: record writers exited %d %d\n", WIFEXITED(sa) ? WEXITSTATUS(sa) : -1,
           WIFEXITED(sb) ? WEXITSTATUS(sb) : -1);

    /* EPIPE on a blocking end, SIGPIPE ignored, with bytes still in
     * the pipe when the last reader goes */
    pipe(pfd);
    write(pfd[1], "abc", 3);
    close(pfd[0]);
    errno = 0;
    printf("t: blocking write with no reader %ld errno %d\n", write(pfd[1], "x", 1), errno);
    close(pfd[1]);

    /* EAGAIN at both edges of a non-blocking pipe: empty for a read,
     * full for a write (how much it holds is each kernel's own) */
    pipe2(pfd, O_NONBLOCK);
    errno = 0;
    printf("t: nonblocking read of an empty pipe %ld errno %d\n", read(pfd[0], buf, 10), errno);
    memset(out, 'f', 1024);
    long filled = 0, wr = 0;
    int odd = 0;
    errno = 0;
    while ((wr = write(pfd[1], out, 1024)) > 0) {
        odd |= wr != 1024;
        filled += wr;
        if (filled > (1L << 24))
            break;
    }
    printf("t: nonblocking fill %d, then %ld errno %d, short writes %d\n", filled > 0, wr, errno, odd);

    /* poll on each end in the four states: full, bytes, empty, and
     * each with the other side gone */
    printf("t: poll full: read end %d write end %d\n", pipe_events(pfd[0]), pipe_events(pfd[1]));
    close(pfd[0]);
    close(pfd[1]);
    pipe(pfd);
    printf("t: poll empty: read end %d write end %d\n", pipe_events(pfd[0]), pipe_events(pfd[1]));
    write(pfd[1], "xy", 2);
    printf("t: poll bytes: read end %d write end %d\n", pipe_events(pfd[0]), pipe_events(pfd[1]));
    close(pfd[1]);
    printf("t: poll bytes, no writer: read end %d\n", pipe_events(pfd[0]));
    read(pfd[0], buf, 2);
    printf("t: poll drained, no writer: read end %d\n", pipe_events(pfd[0]));
    close(pfd[0]);
    pipe(pfd);
    close(pfd[0]);
    printf("t: poll no reader: write end %d\n", pipe_events(pfd[1]));
    close(pfd[1]);

    /* descriptors across fork and exec: a child inherits the copy,
     * exec drops the close-on-exec one */
    int keep = open("/etc/motd", O_RDONLY);
    int drop = open("/etc/motd", O_RDONLY | O_CLOEXEC);
    printf("t: before exec: %d %d open\n", fcntl(keep, F_GETFD) >= 0, fcntl(drop, F_GETFD) >= 0);
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        char k[16], dr[16];
        snprintf(k, sizeof k, "%d", keep);
        snprintf(dr, sizeof dr, "%d", drop);
        execl("/bin/t_file", "t_file", "child", k, dr, (char *)0);
        _exit(99);
    }
    waitpid(pid, &status, 0);
    printf("t: child exited %d\n", WIFEXITED(status) ? WEXITSTATUS(status) : -1);
    close(keep);
    close(drop);

    /* Descriptors up to RLIMIT_NOFILE (PLAN.md, grain c19): a table
     * holds what the limit reports. F_DUPFD and dup2 reach 128, 500
     * and 1023; the limit itself is no descriptor (EINVAL as a
     * minimum, EBADF as dup2's target) and a full top is EMFILE; a
     * forked child has the high descriptors and a program after exec
     * the ones not marked close-on-exec. */
    {
        struct rlimit rl = { 0, 0 };
        int gr = getrlimit(RLIMIT_NOFILE, &rl);
        printf("t: RLIMIT_NOFILE %d soft %ld\n", gr, (long)rl.rlim_cur);
        int hf = open("/etc/motd", O_RDONLY);
        static const int high[] = { 128, 500, 1023 };
        for (unsigned i = 0; i < sizeof high / sizeof high[0]; i++) {
            long r1, e1, g1, c1, r2, e2, p2, c2;
            errno = 0; r1 = fcntl(hf, F_DUPFD, high[i]); e1 = errno;
            g1 = fcntl(high[i], F_GETFD);
            c1 = close(high[i]);
            errno = 0; r2 = dup2(hf, high[i]); e2 = errno;
            p2 = lseek(high[i], 0, SEEK_CUR);
            c2 = close(high[i]);
            printf("t: descriptor %d: F_DUPFD %ld errno %ld flag %ld close %ld, dup2 %ld errno %ld position %ld close %ld\n",
                   high[i], r1, e1, g1, c1, r2, e2, p2, c2);
        }
        long r1, e1, r2, e2, r3, e3, r4, e4;
        errno = 0; r1 = fcntl(hf, F_DUPFD, 1024); e1 = errno;
        errno = 0; r2 = dup2(hf, 1024); e2 = errno;
        errno = 0; r3 = dup3(hf, 1024, O_CLOEXEC); e3 = errno;
        printf("t: the limit is no descriptor: F_DUPFD from 1024 %ld errno %ld, dup2 onto 1024 %ld errno %ld,"
               " dup3 onto 1024 %ld errno %ld\n", r1, e1, r2, e2, r3, e3);
        errno = 0; r1 = dup2(hf, 1023); e1 = errno;
        errno = 0; r2 = fcntl(hf, F_DUPFD, 1023); e2 = errno;
        errno = 0; r3 = fcntl(hf, F_DUPFD, 1022); e3 = errno;
        errno = 0; r4 = fcntl(hf, F_DUPFD, 1022); e4 = errno;
        printf("t: the top: dup2 onto 1023 %ld errno %ld, F_DUPFD from 1023 %ld errno %ld,"
               " from 1022 %ld errno %ld, again %ld errno %ld\n", r1, e1, r2, e2, r3, e3, r4, e4);
        close(1022);
        errno = 0; r1 = dup3(hf, 500, O_CLOEXEC); e1 = errno;
        printf("t: before fork: 1023 open %d, 500 close-on-exec %d (dup3 %ld errno %ld), 128 closed %d\n",
               fcntl(1023, F_GETFD) == 0, fcntl(500, F_GETFD) == FD_CLOEXEC, r1, e1, fcntl(128, F_GETFD) < 0);
        fflush(stdout);
        pid = fork();
        if (pid == 0) {
            int a = fcntl(1023, F_GETFD) == 0, b = fcntl(500, F_GETFD) == FD_CLOEXEC, c = fcntl(128, F_GETFD) < 0;
            long pos = lseek(1023, 0, SEEK_CUR);
            printf("t: forked child: 1023 open %d, 500 close-on-exec %d, 128 closed %d, position %ld\n", a, b, c, pos);
            fflush(stdout);
            execl("/bin/t_file", "t_file", "child", "1023", "500", (char *)0);
            _exit(99);
        }
        waitpid(pid, &status, 0);
        printf("t: child with high descriptors exited %d\n", WIFEXITED(status) ? WEXITSTATUS(status) : -1);
        int ca = close(1023), cb = close(500);
        printf("t: close 1023 %d, 500 %d\n", ca, cb);
        close(hf);
    }

    /* /tmp is writable on both kernels before the remount. */
    printf("t: create dangling link %d\n", symlink("absent", "/tmp/l"));
    access_at("writable link", AT_FDCWD, "/tmp/l", W_OK, AT_SYMLINK_NOFOLLOW);
    unlink("/tmp/l");

    /* Paths on a read-only root (PLAN.md, grain c12). Remount
     * Linux's initramfs read-only to match this kernel's root. */
    mount("none", "/", NULL, MS_REMOUNT | MS_RDONLY, NULL);
    empty_files();
    access_paths();
    errno = 0;
    printf("t: ro: access X_OK of a directory with no execute bit %d errno %d\n", access("/root/nox", X_OK),
           errno);
    errno = 0;
    printf("t: ro: access W_OK of a file %d errno %d\n", access("/etc/motd", W_OK), errno);
    errno = 0;
    printf("t: ro: access W_OK of a directory %d errno %d\n", access("/etc", W_OK), errno);
    errno = 0;
    printf("t: ro: access W_OK of a device %d errno %d\n", access("/dev/null", W_OK), errno);

    /* openat on the read-only root: O_TRUNC asks to write whatever the
     * access mode (EROFS for a file, EISDIR for a directory, nothing
     * with O_PATH). Not here, owed to the walk to a parent (PLAN.md,
     * g6): O_CREAT of a name whose parent is missing ("/nowhere/new")
     * or of the empty path, ENOENT on Linux, and of "/etc/new/",
     * EISDIR there; any ENOENT with O_CREAT is EROFS here. */
    static const struct { const char *path; int flags; } ro_opens[] = {
        { "/etc/new", O_RDONLY | O_CREAT },
        { "/etc/motd/new", O_RDONLY | O_CREAT },
        { "/etc/motd", O_RDONLY | O_CREAT },
        { "/etc/motd", O_RDONLY | O_TRUNC },
        { "/etc", O_RDONLY | O_TRUNC },
        { "/etc", O_RDONLY | O_TRUNC | O_DIRECTORY },
        { "/etc/motd", O_RDONLY | O_TRUNC | O_DIRECTORY },
        { "/etc/motd", O_RDONLY | O_TRUNC | O_PATH },
        { "/etc", O_RDONLY | O_TRUNC | O_PATH },
        { "/etc", O_WRONLY },
        { "/etc", O_WRONLY | O_TRUNC },
        { "/etc/motd", 3 | O_TRUNC },
        { "/dev/null", O_RDONLY | O_TRUNC },
    };
    for (unsigned i = 0; i < sizeof ro_opens / sizeof ro_opens[0]; i++) {
        errno = 0;
        fd = open(ro_opens[i].path, ro_opens[i].flags, 0644);
        printf("t: ro: open \"%s\" 0%o: %d errno %d\n", ro_opens[i].path, ro_opens[i].flags, fd >= 0, errno);
        if (fd >= 0)
            close(fd);
    }

    printf("t: done\n");
    fflush(stdout);
    pause();
}
