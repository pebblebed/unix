/* Copyright 2026 Pebblebed Management Company, LLC. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#include "frame_words.h"

#define CHECK(x) do { if (!(x)) { printf("t: failed line %d errno %d\n", __LINE__, errno); _exit(1); } } while (0)
#define FAILS(x, e) CHECK((x) == -1 && errno == (e))
#define D "/mnt/a"

static void reap(pid_t pid)
{
    int status;
    CHECK(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && WEXITSTATUS(status) == 0);
}

static int at(const char *s)
{
    char buf[256];
    return getcwd(buf, sizeof buf) && !strcmp(buf, s);
}

static void directories(void)
{
    int outside = open("/", O_RDONLY | O_DIRECTORY);
    int dir = open(D, O_PATH | O_DIRECTORY);
    int file = openat(dir, "file", O_CREAT | O_RDWR, 0600);
    CHECK(outside >= 0 && dir >= 0 && file >= 0);
    FAILS(fchdir(-1), EBADF);
    FAILS(fchdir(file), ENOTDIR);
    CHECK(!fchdir(dir) && at(D));
    FAILS(chroot("file"), ENOTDIR);
    FAILS(chroot("absent"), ENOENT);
    CHECK(!mkdir("sub", 0755) && !symlink("/file", "sub/link"));
    CHECK(!chroot(".") && !chdir("/sub") && at("/sub"));
    CHECK(!access("link", F_OK) && !chdir("../../..") && at("/"));
    FAILS(access("/bin", F_OK), ENOENT);
    CHECK(!fchdir(outside) && !access("bin", F_OK) && !access("/file", F_OK));
    char buf[256];
    CHECK((syscall(SYS_getcwd, buf, sizeof buf) < 0 && errno == ENOENT) ||
          !strncmp(buf, "(unreachable)", 13));
    CHECK(!chroot(".") && !fchdir(dir) && at(D));
    close(file);
    close(dir);
    close(outside);
    puts("t: fchdir, chroot, absolute symlink, dotdot and outside fd");
}

static volatile sig_atomic_t caught;
static void handler(int sig) { caught = sig; }

static void rendezvous(int child_reads)
{
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        int fd = open("fifo", child_reads ? O_RDONLY : O_WRONLY);
        CHECK(fd >= 0);
        char b;
        if (child_reads)
            CHECK(read(fd, &b, 1) == 1 && b == 'r');
        else
            CHECK(write(fd, "w", 1) == 1);
        close(fd);
        _exit(0);
    }
    usleep(20000);
    int fd = open("fifo", child_reads ? O_WRONLY : O_RDONLY);
    CHECK(fd >= 0);
    char b;
    if (child_reads)
        CHECK(write(fd, "r", 1) == 1);
    else
        CHECK(read(fd, &b, 1) == 1 && b == 'w');
    close(fd);
    reap(pid);
}

/* The frames that are free, the slab's or a kernel test's, as one
 * sum at a quiet reading, or -1 on the reference kernel; and the
 * thread units, 0 there (frame_words.h has why each). */
static long frames(unsigned long *units)
{
    unsigned long w[FRAME_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    int ours = fd >= 0 && !frame_words_quiet(fd, w);
    if (fd >= 0)
        close(fd);
    *units = ours ? w[8] : 0;
    return ours ? frames_loose(w) : -1;
}

static void fifos(void)
{
    struct stat st;
    int d = open(".", O_DIRECTORY);
    umask(0027);
    CHECK(!mkfifo("fifo", 0666) && !stat("fifo", &st) && S_ISFIFO(st.st_mode));
    CHECK((st.st_mode & 0777) == 0640 && st.st_nlink == 1);
    FAILS(mkfifo("fifo", 0600), EEXIST);
    CHECK(!syscall(SYS_mknod, "one", S_IFIFO | 0600, 0));
    CHECK(!syscall(SYS_mknodat, d, "two", S_IFIFO | 0600, 0));
    CHECK(!unlink("one") && !unlink("two"));
    close(d);
    puts("t: fifo type, permissions, nlink, mknod and mknodat");
    rendezvous(1);
    rendezvous(0);
    puts("t: reader and writer rendezvous");
    struct sigaction sa = { .sa_handler = handler };
    CHECK(!sigaction(SIGUSR1, &sa, NULL) && !sigaction(SIGPIPE, &sa, NULL));
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        usleep(50000);
        kill(getppid(), SIGUSR1);
        _exit(0);
    }
    FAILS(open("fifo", O_RDONLY), EINTR);
    reap(pid);
    CHECK(caught == SIGUSR1);
    puts("t: interrupted open");
    FAILS(open("fifo", O_WRONLY | O_NONBLOCK), ENXIO);
    int r = open("fifo", O_RDONLY | O_NONBLOCK);
    char b;
    struct pollfd p = { .fd = r, .events = POLLIN };
    CHECK(r >= 0 && read(r, &b, 1) == 0 && poll(&p, 1, 0) == 0);
    int w = open("fifo", O_WRONLY | O_NONBLOCK);
    CHECK(w >= 0);
    int other = open("fifo", O_WRONLY | O_NONBLOCK);
    CHECK(other >= 0);
    FAILS(read(r, &b, 1), EAGAIN);
    int ep = epoll_create1(0);
    struct epoll_event e = { .events = EPOLLIN };
    CHECK(!epoll_ctl(ep, EPOLL_CTL_ADD, r, &e));
    CHECK(!rename("fifo", "moved") && !unlink("moved") && !fstat(r, &st) && !st.st_nlink);
    CHECK(write(w, "z", 1) == 1 && poll(&p, 1, 0) == 1 && p.revents == POLLIN);
    CHECK(epoll_wait(ep, &e, 1, 0) == 1 && e.events == EPOLLIN);
    CHECK(read(r, &b, 1) == 1 && b == 'z');
    close(w);
    FAILS(read(r, &b, 1), EAGAIN);
    close(other);
    CHECK(read(r, &b, 1) == 0 && poll(&p, 1, 0) == 1 && p.revents == POLLHUP);
    close(ep);
    close(r);
    CHECK(!mkfifo("fifo", 0600));
    r = open("fifo", O_RDWR);
    CHECK(r >= 0 && write(r, "x", 1) == 1 && read(r, &b, 1) == 1 && b == 'x');
    w = open("fifo", O_WRONLY);
    close(r);
    FAILS(write(w, "x", 1), EPIPE);
    CHECK(caught == SIGPIPE);
    close(w);
    puts("t: nonblock, poll, epoll, unlink, EOF, RDWR and SIGPIPE");
    r = open("fifo", O_RDONLY | O_NONBLOCK);
    CHECK(r >= 0 && read(r, &b, 1) == 0);
    close(r);
    /* The frames are the whole kernel's: a stretch in which the
     * kernel made a thread unit is taken again (frame_words.h). */
    long before, after;
    unsigned long units, units_after;
    for (int pass = 1;; pass++) {
        before = frames(&units);
        for (int i = 0; i < 64; ++i) {
            int fd = open("fifo", O_RDWR);
            CHECK(fd >= 0 && write(fd, "x", 1) == 1 && !close(fd));
        }
        after = frames(&units_after);
        if (units == units_after || pass == FRAME_TRIES)
            break;
        puts("d: frames taken again: a thread unit was born");
    }
    CHECK(units == units_after && after == before);
    CHECK(!unlink("fifo"));
    puts("t: frames free as before");
}

static long pivot(const char *next, const char *put)
{
    return syscall(SYS_pivot_root, next, put);
}

static void mounts(void)
{
    /* Linux's initial rootfs has no parent. Use a mounted root on
     * both systems, with a second tmpfs for the new root. */
    int outside = open("/", O_DIRECTORY);
    CHECK(!chroot(".") && !mkdir("new", 0755));
    CHECK(!mount("tmpfs", "new", "tmpfs", 0, NULL) && !mkdir("new/old", 0755));
    FAILS(pivot("file", "new/old"), ENOTDIR);
    FAILS(pivot("new/old", "new/old"), EINVAL);
    FAILS(pivot("new", "/"), EBUSY);
    int sync[2];
    CHECK(!pipe(sync));
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        char b;
        close(sync[1]);
        CHECK(read(sync[0], &b, 1) == 1 && at("/") && !access("/old/file", F_OK));
        close(sync[0]);
        _exit(0);
    }
    close(sync[0]);
    CHECK(!pivot("new", "new/old") && at("/"));
    CHECK(write(sync[1], "!", 1) == 1);
    close(sync[1]);
    reap(pid);
    CHECK(!access("/old/file", F_OK) && !mkdir("/written", 0755));
    CHECK(!chdir("/old/..") && at("/"));
    CHECK(!pivot("/old", "/old/new") && at("/") && !access("/new/written", F_OK));
    CHECK(!mkfifo("/new/held", 0600));
    int fd = open("/new/held", O_RDWR);
    CHECK(fd >= 0 && !unlink("/new/held"));
    FAILS(umount("/new"), EBUSY);
    close(fd);
    CHECK(!umount("/new"));
    CHECK(!fchdir(outside) && !chroot("."));
    close(outside);
    CHECK(!umount(D));
    puts("t: pivot, writable root, old mount, pivot back and unmount");
}

/* The Linux initramfs rootfs cannot be detached. This kernel also
 * supports moving its initial image, which has no parent mount. */
static void initial_root(void)
{
    unsigned long units;
    int kernel_frames = frames(&units) >= 0;
    CHECK(!mount("tmpfs", D, "tmpfs", 0, NULL) && !mkdir(D "/old", 0755));
    if (kernel_frames) {
        CHECK(!pivot(D, D "/old") && at("/") && !access("/old/bin", F_OK));
        int fd = open("/writable", O_CREAT | O_RDWR, 0600);
        CHECK(fd >= 0 && write(fd, "x", 1) == 1);
        close(fd);
        CHECK(!pivot("/old", "/old" D) && at("/") && !access(D "/writable", F_OK));
    } else {
        FAILS(pivot(D, D "/old"), EINVAL);
    }
    CHECK(!umount(D));
    puts("t: initial root mount policy and cleanup");
}

int main(void)
{
    setbuf(stdout, NULL);
    CHECK(!mount("tmpfs", D, "tmpfs", 0, NULL));
    directories();
    fifos();
    mounts();
    initial_root();
    puts("t: done");
    /* Stay alive as init: Linux panics when init exits and drops
     * what is still queued for the serial port. */
    pause();
    return 0;
}
