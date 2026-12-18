/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Raw time calls bypass musl's clock wrappers. Compare statx with
 * each kernel's own stat so inode and device numbers may differ. */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/sysmacros.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

#define BAD ((void *)1)
#define HIGH ((void *)-1)
#define CHECK(expr) do { if (!(expr)) printf("t: failed %d %s\n", __LINE__, #expr); } while (0)
#define FAIL(expr, err) CHECK((expr) == -1 && errno == (err))

static void clocks(void)
{
    struct timespec lo, hi;
    struct timeval tv = {-1, -1};
    int tz[2] = {1, 2};
    long t = -1;
    CHECK(clock_gettime(CLOCK_REALTIME, &lo) == 0);
    long first = syscall(SYS_time, NULL);
    long second = syscall(SYS_time, &t);
    CHECK(first >= lo.tv_sec && second >= first && t == second);
    FAIL(syscall(SYS_time, BAD), EFAULT);
    CHECK(syscall(SYS_gettimeofday, NULL, NULL) == 0);
    CHECK(syscall(SYS_gettimeofday, NULL, tz) == 0 && !tz[0] && !tz[1]);
    CHECK(syscall(SYS_gettimeofday, &tv, NULL) == 0 && tv.tv_sec >= second);
    tz[0] = tz[1] = 1;
    CHECK(syscall(SYS_gettimeofday, &tv, tz) == 0 && !tz[0] && !tz[1]);
    CHECK(clock_gettime(CLOCK_REALTIME, &hi) == 0);
    CHECK(tv.tv_usec >= 0 && tv.tv_usec < 1000000);
    CHECK(tv.tv_sec >= second && tv.tv_sec <= hi.tv_sec);
    CHECK(tv.tv_sec != lo.tv_sec || tv.tv_usec >= lo.tv_nsec / 1000);
    CHECK(tv.tv_sec != hi.tv_sec || tv.tv_usec <= hi.tv_nsec / 1000);
    tz[0] = 42;
    FAIL(syscall(SYS_gettimeofday, BAD, tz), EFAULT);
    CHECK(tz[0] == 42);
    tv.tv_sec = -1;
    FAIL(syscall(SYS_gettimeofday, &tv, HIGH), EFAULT);
    CHECK(tv.tv_sec >= second);
    FAIL(syscall(SYS_gettimeofday, BAD, BAD), EFAULT);
    FAIL(syscall(SYS_gettimeofday, NULL, BAD), EFAULT);
    puts("t: realtime");
}

static long sx(long d, const char *p, long flags, long mask, void *buf)
{
    return syscall(SYS_statx, d, p, flags, mask, buf);
}

static int same(struct statx_timestamp a, struct timespec b)
{
    return a.tv_sec == b.tv_sec && a.tv_nsec == b.tv_nsec && !a.__pad;
}

static void compare(long d, const char *p, int flags, unsigned mask, unsigned expected)
{
    struct stat st;
    struct { struct statx x; long guard; } buf;
    struct statx *x = &buf.x;
    memset(x, 0xff, sizeof *x);
    buf.guard = 42;
    long r = sx(d, p, flags, mask, x);
    printf("t: statx %s %x %x %ld %x\n", p ? p : "NULL", flags, mask, r, x->stx_mask);
    CHECK(!r && x->stx_mask == expected && buf.guard == 42);
    if (r) return;
    if ((!p || !*p) && d >= 0)
        r = fstat(d, &st);
    else
        r = syscall(SYS_newfstatat, d, p, &st, flags & (AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH));
    CHECK(!r);
    if (r) return;
    CHECK(x->stx_mode == st.st_mode && x->stx_ino == st.st_ino);
    CHECK(x->stx_nlink == st.st_nlink && x->stx_uid == st.st_uid && x->stx_gid == st.st_gid);
    CHECK(x->stx_blksize == st.st_blksize && x->stx_blocks == (uint64_t)st.st_blocks);
    CHECK(x->stx_size == (uint64_t)st.st_size);
    CHECK(x->stx_dev_major == major(st.st_dev) && x->stx_dev_minor == minor(st.st_dev));
    CHECK(x->stx_rdev_major == major(st.st_rdev) && x->stx_rdev_minor == minor(st.st_rdev));
    CHECK(same(x->stx_atime, st.st_atim) && same(x->stx_mtime, st.st_mtim));
    CHECK(same(x->stx_ctime, st.st_ctim));
    if (!(expected & STATX_BTIME))
        CHECK(same(x->stx_btime, (struct timespec){0}));
    CHECK((x->stx_attributes & ~x->stx_attributes_mask) == 0);
    CHECK(x->stx_attributes_mask == (S_ISDIR(st.st_mode) || S_ISREG(st.st_mode) ||
                                     S_ISLNK(st.st_mode) || S_ISBLK(st.st_mode) ?
                                     0x203070 : 0x203000));
    CHECK(x->__pad1[0] != 0);  /* mount ID at offset 144 */
    for (int i = 1; i < 14; ++i) CHECK(!x->__pad1[i]);
}

int main(void)
{
    clocks();
    CHECK(chdir("/tmp") == 0);
    int d = open(".", O_DIRECTORY);
    int f = open("data", O_CREAT | O_RDWR, 0640);
    CHECK(d >= 0 && f >= 0 && write(f, "abc", 3) == 3);
    CHECK(symlink("data", "link") == 0);
    compare(-100L, "data", 0, STATX_BASIC_STATS, 0x17ff);
    compare(0xffffff9cL, "data", AT_NO_AUTOMOUNT, 0, 0x17ff);
    compare(d, "link", AT_STATX_FORCE_SYNC, STATX_ALL, 0x1fff);
    compare(d, "link", AT_SYMLINK_NOFOLLOW, STATX_BASIC_STATS, 0x17ff);
    compare(d, "data", AT_STATX_DONT_SYNC, 0x7fffffff, 0x4fff);
    compare(-1, "/etc/motd", 0, STATX_ALL, 0x1fff);
    compare(-1, "/dev/vda", 0, STATX_ALL, 0x1fff);
    compare(-100, "", AT_EMPTY_PATH, 1, 0x17ff);
    compare(d, "", AT_EMPTY_PATH, STATX_ALL, 0x1fff);
    compare(f, "", AT_EMPTY_PATH, STATX_ALL, 0x1fff);
    compare(f, NULL, AT_EMPTY_PATH, 0, 0x17ff);
    int pp[2];
    CHECK(pipe(pp) == 0);
    compare(pp[0], "", AT_EMPTY_PATH, STATX_ALL, 0x17ff);
    compare(socket(AF_UNIX, SOCK_STREAM, 0), "", AT_EMPTY_PATH, STATX_ALL, 0x17ff);
    compare(epoll_create1(0), "", AT_EMPTY_PATH, STATX_ALL, 0x17ff);
    compare(eventfd(0, 0), "", AT_EMPTY_PATH, STATX_ALL, 0x17ff);

    struct statx x;
    CHECK(sx(d, "data", 0, STATX_BTIME, &x) == 0);
    CHECK(x.stx_btime.tv_sec > 0 && x.stx_btime.tv_nsec < 1000000000);
    struct statx_timestamp birth = x.stx_btime;
    CHECK(write(f, "d", 1) == 1);
    CHECK(sx(f, "", AT_EMPTY_PATH, STATX_BTIME, &x) == 0);
    CHECK(!memcmp(&birth, &x.stx_btime, sizeof birth));
    CHECK(sx(d, "data", 1L << 32, 1L << 32, &x) == 0);
    FAIL(sx(d, "data", AT_STATX_SYNC_TYPE, 0, &x), EINVAL);
    FAIL(sx(d, "data", AT_RECURSIVE, 0, &x), EINVAL);
    FAIL(sx(d, "data", 0, 0x80000000, &x), EINVAL);
    FAIL(sx(d, BAD, AT_STATX_SYNC_TYPE, 0, BAD), EINVAL);
    FAIL(sx(d, BAD, 2, 0, BAD), EINVAL);
    FAIL(sx(d, BAD, 0, 0x80000000, BAD), EINVAL);
    FAIL(sx(d, "missing", 0, 0, HIGH), ENOENT);
    FAIL(sx(d, "", 0, 0, &x), ENOENT);
    FAIL(sx(-1, "data", 0, 0, &x), EBADF);
    FAIL(sx(-1, "", AT_EMPTY_PATH, 0, HIGH), EBADF);
    FAIL(sx(f, "data", 0, 0, &x), ENOTDIR);
    FAIL(sx(-1, BAD, 0, 0, &x), EFAULT);
    FAIL(sx(499, NULL, AT_EMPTY_PATH, 0, &x), EBADF);
    FAIL(sx(f, NULL, 0, 0, &x), EFAULT);
    FAIL(sx(-100, NULL, AT_EMPTY_PATH, 0, &x), EFAULT);
    FAIL(sx(f, BAD, AT_EMPTY_PATH, 0, &x), EFAULT);
    FAIL(sx(d, "data", 0, 0, BAD), EFAULT);
    FAIL(sx(d, "data", 0, 0, HIGH), EFAULT);
    puts("t: done");
    fflush(stdout);
    pause();
}
