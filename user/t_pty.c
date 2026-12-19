/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Unix98 terminal pairs, as init on Linux and Punix. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <sys/epoll.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <sys/statfs.h>
#include <termios.h>
#include <unistd.h>
#include "frame_words.h"

#define CHECK(x) do { if (!(x)) printf("t: failed %d errno %d\n", __LINE__, errno); } while (0)
static const int flags = O_RDWR | O_NOCTTY | O_NONBLOCK;
static const char path[] = "/dev/pts/0";
static volatile sig_atomic_t interrupts, changes;

static void caught(int sig)
{
    if (sig == SIGINT)
        interrupts++;
    else
        changes++;
}

static int events(int fd)
{
    struct pollfd p = { .fd = fd, .events = POLLIN | POLLOUT };
    poll(&p, 1, 0);
    return p.revents;
}

static void receive(int fd, const char *bytes, int len)
{
    char buf[32];
    struct pollfd p = { .fd = fd, .events = POLLIN };
    CHECK(poll(&p, 1, 500) == 1);
    int n = -1;
    CHECK(!ioctl(fd, FIONREAD, &n) && n == len);
    CHECK(read(fd, buf, sizeof buf) == len && !memcmp(buf, bytes, len));
}

static int pair(int *slave, int fl)
{
    int m = open("/dev/ptmx", flags), zero = 0;
    CHECK(m >= 0 && !ioctl(m, TIOCSPTLCK, &zero));
    *slave = open(path, fl);
    CHECK(*slave >= 0);
    return m;
}

static void blocked(void)
{
    int s, m = pair(&s, flags & ~O_NONBLOCK);
    CHECK(!fcntl(m, F_SETFL, 0));
    pid_t pid = fork();
    if (!pid) {
        char b;
        close(s);
        read(m, &b, 1);
        _exit(1);
    }
    int status;
    CHECK(pid > 0);
    if (pid > 0) {
        usleep(30000);
        CHECK(!kill(pid, SIGKILL));
        CHECK(waitpid(pid, &status, 0) == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL);
    }
    pid = fork();
    if (!pid) {
        char b;
        close(m);
        int r = read(s, &b, 1);
        _exit(r != -1 || errno != EIO);
    }
    CHECK(pid > 0);
    usleep(30000);
    close(m);
    if (pid > 0)
        CHECK(waitpid(pid, &status, 0) == pid && status == 0);
    close(s);
    usleep(500000);
}

static void census(void)
{
    unsigned long a[FRAME_WORDS], b[FRAME_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    CHECK(fd >= 0);
    for (int i = 0; i < FRAME_TRIES; i++) {
        if (frame_words_quiet(fd, a))
            break;
        for (int j = 0; j < 64; j++) {
            int s, m = pair(&s, flags);
            close(m);
            close(s);
        }
        CHECK(!frame_words_quiet(fd, b));
        if (units_born(a, b))
            continue;
        printf("note: pty frames %ld slab %ld\n", frames_loose(b) - frames_loose(a),
               (long)b[2] - (long)a[2]);
        CHECK(frames_loose(a) == frames_loose(b));
        close(fd);
        return;
    }
    CHECK(frame_words(fd, a) < 0);
    close(fd);
}

int main(void)
{
    struct stat st;
    struct statfs fs;
    int n, lock = 0;
    char b;
    CHECK(!mount("devpts", "/dev/pts", "devpts", 0, ""));
    CHECK(!statfs("/dev/pts", &fs) && fs.f_type == 0x1cd1);
    CHECK(!stat("/dev/ptmx", &st) && st.st_mode == (S_IFCHR | 0666) && st.st_rdev == 0x502);
    CHECK(stat(path, &st) < 0 && errno == ENOENT);
    int m = open("/dev/ptmx", flags);
    CHECK(m >= 0 && events(m) == POLLOUT);
    CHECK(!ioctl(m, TIOCGPTN, &n) && !n);
    CHECK(!ioctl(m, TIOCGPGRP, &n) && !n);
    CHECK(ioctl(m, TIOCGSID, &n) < 0 && errno == ENOTTY);
    CHECK(!ioctl(m, TIOCGPTLCK, &n) && n == 1);
    CHECK(open(path, flags) < 0 && errno == EIO);
    CHECK(!ioctl(m, TIOCSPTLCK, &lock));
    CHECK(!ioctl(m, TIOCGPTLCK, &n) && !n);
    CHECK(!stat(path, &st) && st.st_mode == (S_IFCHR | 0600) && !st.st_size && st.st_rdev == 0x8800);
    DIR *d = opendir("/dev/pts");
    int seen = 0;
    if (d) {
        struct dirent *e;
        while ((e = readdir(d)))
            seen |= !strcmp(e->d_name, ".") ? 1 : !strcmp(e->d_name, "..") ? 2 :
                    !strcmp(e->d_name, "0") ? 4 : !strcmp(e->d_name, "ptmx") ? 8 : 0;
        closedir(d);
    }
    CHECK(seen == 15);
    CHECK(unlink(path) < 0 && errno == EPERM);
    CHECK(creat("/dev/pts/x", 0600) < 0 && errno == EACCES);
    puts("t: devpts");
    int s = open(path, flags);
    CHECK(s >= 0 && events(m) == POLLOUT && events(s) == POLLOUT);
    CHECK(read(m, &b, 1) < 0 && errno == EAGAIN);
    CHECK(read(s, &b, 1) < 0 && errno == EAGAIN);
    CHECK(lseek(m, 0, SEEK_SET) < 0 && errno == ESPIPE);
    CHECK(lseek(s, 0, SEEK_SET) < 0 && errno == ESPIPE);
    int ep = epoll_create1(0);
    struct epoll_event e = { .events = EPOLLIN };
    CHECK(!epoll_ctl(ep, EPOLL_CTL_ADD, m, &e));
    CHECK(!epoll_ctl(ep, EPOLL_CTL_ADD, s, &e));
    CHECK(write(m, "hello\n", 6) == 6);
    CHECK(epoll_wait(ep, &e, 1, 500) == 1 && e.events == EPOLLIN);
    receive(s, "hello\n", 6);
    CHECK(epoll_wait(ep, &e, 1, 500) == 1 && e.events == EPOLLIN);
    receive(m, "hello\r\n", 7);
    close(ep);
    CHECK(write(m, "x\177\004", 3) == 3);
    receive(s, "", 0);
    receive(m, "x\b \b", 4);
    puts("t: canonical");
    signal(SIGHUP, SIG_IGN);
    signal(SIGINT, caught);
    signal(SIGWINCH, caught);
    CHECK(setsid() == getpid());
    CHECK(!ioctl(s, TIOCSCTTY, 0));
    CHECK(!ioctl(s, TIOCGSID, &n) && n == getpid());
    CHECK(!ioctl(s, TIOCGPGRP, &n) && n == getpgrp());
    CHECK(!ioctl(s, TIOCSPGRP, &n));
    int t = open("/dev/tty", flags);
    CHECK(t >= 0 && write(t, "a\n", 2) == 2);
    receive(m, "a\r\n", 3);
    close(t);
    struct winsize w = { .ws_row = 42, .ws_col = 99 }, got;
    CHECK(!ioctl(m, TIOCSWINSZ, &w) && !ioctl(s, TIOCSWINSZ, &w));
    CHECK(!ioctl(s, TIOCGWINSZ, &got) && !memcmp(&got, &w, sizeof w));
    CHECK(changes == 1);
    CHECK(write(m, "\003", 1) == 1);
    usleep(20000);
    receive(m, "^C", 2);
    CHECK(interrupts == 1);
    CHECK(!ioctl(s, TIOCNOTTY, 0));
    CHECK(open("/dev/tty", flags) < 0 && errno == ENXIO);
    puts("t: job control");
    struct termios z;
    CHECK(!tcgetattr(s, &z));
    cfmakeraw(&z);
    CHECK(!tcsetattr(s, TCSANOW, &z));
    const char raw[] = "\0\003\n\377";
    CHECK(write(m, raw, 4) == 4);
    receive(s, raw, 4);
    CHECK(write(s, raw, 4) == 4);
    receive(m, raw, 4);
    char bulk[1024] = {0};
    int full = 0;
    for (int i = 0; i < 128; i++) {
        if (write(m, bulk, sizeof bulk) < 0) {
            full = errno == EAGAIN;
            break;
        }
    }
    CHECK(full);
    CHECK(!tcflush(s, TCIFLUSH));
    close(s);
    CHECK(events(m) == (POLLOUT | POLLHUP));
    CHECK(read(m, &b, 1) < 0 && errno == EIO);
    close(m);
    CHECK(!umount("/dev/pts"));
    CHECK(!mount("devpts", "/dev/pts", "devpts", 0, "mode=620"));
    m = pair(&s, flags & ~O_NOCTTY);
    CHECK(!stat(path, &st) && st.st_mode == (S_IFCHR | 0620));
    CHECK(!ioctl(s, TIOCGSID, &n) && n == getpid());
    close(m);
    CHECK(events(s) == (POLLIN | POLLOUT | POLLHUP | POLLERR));
    CHECK(read(s, &b, 1) == 0);
    CHECK(write(s, "x", 1) < 0 && errno == EIO);
    CHECK(stat(path, &st) < 0 && errno == ENOENT);
    CHECK(open("/dev/tty", flags) < 0 && errno == ENXIO);
    close(s);
    puts("t: hangup");
    blocked();
    census();
    CHECK(!setgid(123) && !setuid(456));
    m = pair(&s, flags);
    CHECK(!stat(path, &st) && st.st_uid == 456 && st.st_gid == 123);
    close(s);
    close(m);
    puts("t: done");
    fflush(stdout);
    pause();
}
