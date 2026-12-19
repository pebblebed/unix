/* Copyright 2026 Pebblebed Management Company, LLC. */
/* PEB-1230. Run as init on both kernels. A return from the operation,
 * even an error, loses. The parent keeps every peer open and idle
 * until after collection. See INVARIANTS.md for the wait catalog. */
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/file.h>
#include <sys/mount.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "../files/netsock.h"
#include "frame_words.h"

static int ours, quiet, extra;
static char buf[4096];
static const char *test = "setup";

static void fail(int line)
{
    printf("t: FAIL %s line %d errno %d\n", test, line, errno);
    if (getpid() != 1)
        _exit(1);
    for (;;)
        pause();
}
#define CHECK(x) do { if (!(x)) fail(__LINE__); } while (0)

static long ms(void)
{
    struct timespec t;
    CHECK(!clock_gettime(CLOCK_MONOTONIC, &t));
    return t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static pid_t start(const char *name)
{
    test = name;
    pid_t p = fork();
    CHECK(p >= 0);
    return p;
}

static void collect(pid_t p)
{
    int st;
    CHECK(p > 0 && waitpid(p, &st, WNOHANG) == 0);
    long then = ms();
    CHECK(!kill(p, SIGKILL));
    CHECK(waitpid(p, &st, 0) == p && WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL);
    CHECK(ms() - then < 1000);
    if (!quiet)
        printf("%s: %s SIGKILL\n", extra ? "note" : "t", test);
}

static void receive(int fd, void *data, size_t size)
{
    struct pollfd f = {fd, POLLIN, 0};
    CHECK(poll(&f, 1, 1000) == 1 && read(fd, data, size) == (long)size);
}

/* No user interface reports sleepq membership. Have the child run to
 * the call, then give it time to block before checking it still lives.
 * For daemon calls we can observe the request itself. */
#define BLOCK(name, call) do {                                      \
    int syncfd[2];                                                   \
    CHECK(!pipe(syncfd));                                            \
    pid_t victim = start(name);                                      \
    if (!victim) {                                                   \
        CHECK(write(syncfd[1], "!", 1) == 1);                        \
        (void)(call);                                                \
        fail(__LINE__);                                              \
    }                                                                \
    receive(syncfd[0], buf, 1);                                      \
    usleep(10000);                                                   \
    collect(victim);                                                 \
    close(syncfd[0]);                                                \
    close(syncfd[1]);                                                \
} while (0)

static void family(int vf)
{
    int pc[2];
    CHECK(!pipe(pc));
    pid_t p = start(vf ? "vfork" : "wait4");
    if (!p) {
        pid_t kid = vf ? vfork() : fork();
        if (!kid) {
            pid_t me = getpid();
            CHECK(write(pc[1], &me, sizeof me) == sizeof me);
            pause();
            _exit(2);
        }
        if (!vf)
            waitpid(kid, NULL, 0);
        fail(__LINE__);
    }
    pid_t kid;
    receive(pc[0], &kid, sizeof kid);
    usleep(10000);
    collect(p);
    test = "adopted child";
    collect(kid);
    close(pc[0]);
    close(pc[1]);
}

static void process_waits(void)
{
    int word = 0, st;
    struct timespec ts = {60, 0};
    struct epoll_event ev;
    sigset_t mask;
    sigemptyset(&mask);
    BLOCK("pause", pause());
    BLOCK("sigsuspend", sigsuspend(&mask));
    BLOCK("nanosleep", syscall(SYS_nanosleep, &ts, NULL));
    BLOCK("clock_nanosleep", syscall(SYS_clock_nanosleep, CLOCK_MONOTONIC, 0, &ts, NULL));
    BLOCK("futex", syscall(SYS_futex, &word, 0, 0, NULL, NULL, 0));
    BLOCK("timed private futex", syscall(SYS_futex, &word, 128, 0, &ts, NULL, 0));
    BLOCK("poll", syscall(SYS_poll, NULL, 0, -1));
    BLOCK("ppoll", syscall(SYS_ppoll, NULL, 0, NULL, NULL, 8));
    BLOCK("select", syscall(SYS_select, 0, NULL, NULL, NULL, NULL));
    BLOCK("pselect6", syscall(SYS_pselect6, 0, NULL, NULL, NULL, NULL, NULL));
    int ep = epoll_create1(0);
    CHECK(ep >= 0);
    BLOCK("epoll_wait", syscall(SYS_epoll_wait, ep, &ev, 1, -1));
    BLOCK("epoll_pwait", syscall(SYS_epoll_pwait, ep, &ev, 1, -1, NULL, 8));
    close(ep);
    BLOCK("tty", read(0, buf, 1));
    pid_t p = start("stopped");
    if (!p) {
        raise(SIGSTOP);
        fail(__LINE__);
    }
    CHECK(waitpid(p, &st, WUNTRACED) == p && WIFSTOPPED(st));
    collect(p);
    family(0);
    family(1);
}

static void fill(int fd)
{
    int flags = fcntl(fd, F_GETFL);
    CHECK(flags >= 0 && !fcntl(fd, F_SETFL, flags | O_NONBLOCK));
    while (write(fd, buf, 256) > 0) {}
    CHECK(errno == EAGAIN);
    while (write(fd, buf, 1) > 0) {}
    CHECK(errno == EAGAIN && !fcntl(fd, F_SETFL, flags));
}

#define FIFO "/tmp/kill.fifo"
#define LOCK "/tmp/kill.lock"
static void files(void)
{
    int f[2];
    CHECK(!pipe(f));
    BLOCK("pipe read", read(f[0], buf, 1));
    fill(f[1]);
    BLOCK("pipe write", write(f[1], buf, 1));
    /* Free one page. Punix has one page but sixteen record slots,
     * so occupy fifteen with empty records from faulted writes.
     * The good page fills the last slot. The next copy faults with
     * bytes already committed, entering pipe_write_fault. */
    char *pages = mmap(NULL, 8192, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(pages != MAP_FAILED && !munmap(pages + 4096, 4096));
    CHECK(read(f[0], buf, sizeof buf) == sizeof buf);
    if (ours)
        for (int i = 0; i < 15; i++)
            CHECK(write(f[1], pages + 4096, 4096) < 0 && errno == EFAULT);
    BLOCK("pipe write fault", write(f[1], pages, 8192));
    CHECK(!munmap(pages, 4096));
    close(f[0]);
    close(f[1]);
    CHECK(!mkfifo(FIFO, 0600));
    BLOCK("fifo open reader", open(FIFO, O_RDONLY));
    BLOCK("fifo open writer", open(FIFO, O_WRONLY));
    int fd = open(FIFO, O_RDWR);
    CHECK(fd >= 0);
    BLOCK("fifo read", read(fd, buf, 1));
    fill(fd);
    BLOCK("fifo write", write(fd, buf, 1));
    close(fd);
    CHECK(!unlink(FIFO));
    fd = eventfd(0, 0);
    CHECK(fd >= 0);
    eventfd_t count;
    BLOCK("eventfd read", eventfd_read(fd, &count));
    CHECK(!eventfd_write(fd, UINT64_MAX - 1));
    BLOCK("eventfd write", eventfd_write(fd, 1));
    close(fd);
    int a = open(LOCK, O_CREAT | O_RDWR, 0600), b = open(LOCK, O_RDWR);
    struct flock l = {.l_type = F_WRLCK};
    CHECK(a >= 0 && b >= 0 && !flock(a, LOCK_EX));
    BLOCK("flock", flock(b, LOCK_EX));
    CHECK(!fcntl(a, F_SETLK, &l));
    BLOCK("F_SETLKW", fcntl(b, F_SETLKW, &l));
    close(a);
    close(b);
}

static void local_listener(const char *accept_name, const char *connect_name)
{
    struct sockaddr_un un = {.sun_family = AF_UNIX, .sun_path = "\0kill"};
    socklen_t len = sizeof un.sun_family + 5;
    int l = socket(AF_UNIX, SOCK_STREAM, 0), a = socket(AF_UNIX, SOCK_STREAM, 0);
    int b = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(l >= 0 && a >= 0 && b >= 0 && !bind(l, (void *)&un, len) && !listen(l, 0));
    BLOCK(accept_name, accept(l, NULL, NULL));
    CHECK(!connect(a, (void *)&un, len));
    BLOCK(connect_name, connect(b, (void *)&un, len));
    close(b);
    close(a);
    close(l);
}

static void pair(int type, const char *rx, const char *tx)
{
    int s[2];
    CHECK(!socketpair(AF_UNIX, type, 0, s));
    BLOCK(rx, recv(s[0], buf, 1, 0));
    fill(s[0]);
    BLOCK(tx, send(s[0], buf, 1, 0));
    close(s[0]);
    close(s[1]);
}

/* A named destination takes a different wait path from socketpair. */
static void named_dgram(void)
{
    struct sockaddr_un un = {.sun_family = AF_UNIX, .sun_path = "\0dest"};
    socklen_t len = sizeof un.sun_family + 5;
    int a = socket(AF_UNIX, SOCK_DGRAM, 0), b = socket(AF_UNIX, SOCK_DGRAM, 0);
    CHECK(a >= 0 && b >= 0 && !bind(a, (void *)&un, len));
    CHECK(!connect(b, (void *)&un, len));
    fill(b);
    BLOCK("named dgram send", send(b, buf, 1, 0));
    close(b);
    close(a);
}

/* Linux's include/uapi/linux/fuse.h, the part used. */
struct in_header { uint32_t len, opcode; uint64_t unique, nodeid; uint32_t uid, gid, pid, pad; };
struct out_header { uint32_t len; int32_t error; uint64_t unique; };
struct attr {
    uint64_t ino, size, blocks, atime, mtime, ctime;
    uint32_t atimensec, mtimensec, ctimensec, mode, nlink, uid, gid, rdev, blksize, flags;
};
struct entry_out { uint64_t nodeid, generation, entry_valid, attr_valid; uint32_t evn, avn; struct attr attr; };
struct attr_out { uint64_t attr_valid; uint32_t avn, dummy; struct attr attr; };
struct open_out { uint64_t fh; uint32_t open_flags, pad; };
struct init_out {
    uint32_t major, minor, max_readahead, flags;
    uint16_t max_background, congestion_threshold;
    uint32_t max_write, time_gran;
    uint16_t max_pages, map_alignment;
    uint32_t flags2, unused[7];
};
enum { LOOKUP = 1, FORGET = 2, GETATTR = 3, OPEN = 14, READ = 15, WRITE = 16,
       RELEASE = 18, FLUSH = 25, INIT = 26, OPENDIR = 27, READDIR = 28 };

static _Alignas(8) char request[16384];

/* The two devices share their reply header layout. */
static void reply(int fd, uint64_t id, int code, const void *body, size_t len)
{
    struct {
        struct out_header h;
        char data[256];
    } msg = {{sizeof msg.h + len, code, id}, {0}};
    CHECK(len <= sizeof msg.data);
    if (len)
        memcpy(msg.data, body, len);
    CHECK(write(fd, &msg, msg.h.len) == msg.h.len);
}

/* Linux 6.12 waits for the answer even after SIGKILL once the
 * daemon has taken a request. There, poll for the target after the
 * last setup reply and leave it queued. On Punix actually take it,
 * report its opcode match, and keep reading without answering it. */
static void serve(int dev, unsigned target, int report)
{
    int armed = 0;
    for (;;) {
        if (armed) {
            struct pollfd f = {dev, POLLIN, 0};
            CHECK(poll(&f, 1, -1) == 1);
            CHECK(write(report, "!", 1) == 1);
            for (;;)
                pause();
        }
        struct in_header *h = (void *)request;
        CHECK(read(dev, request, sizeof request) >= (long)sizeof *h);
        if (!ours && ((target == LOOKUP && h->opcode == INIT) ||
                      (target == OPEN && h->opcode == LOOKUP) ||
                      (target == READDIR && h->opcode == OPENDIR) ||
                      ((target == READ || target == WRITE) && h->opcode == FLUSH)))
            armed = 1;
        /* Last SYS_exit must finish both close requests unaided.
         * A dying sender can withdraw RELEASE and queue it again
         * without a reply. Answering either can give ENOENT. */
        if (target == FLUSH && h->opcode == RELEASE)
            continue;
        if (h->opcode == target) {
            CHECK(write(report, "!", 1) == 1);
            continue;                   /* never answer this request */
        }
        struct attr attr = {.ino = 2, .mode = S_IFREG | 0666, .nlink = 1, .size = 4096};
        switch (h->opcode) {
        case INIT: {
            struct init_out o = {.major = 7, .minor = 31, .max_write = 4096, .time_gran = 1};
            reply(dev, h->unique, 0, &o, sizeof o);
            break;
        }
        case GETATTR: {
            struct attr_out a = {.attr = attr};
            if (h->nodeid == 1) {
                a.attr.ino = 1;
                a.attr.mode = S_IFDIR | 0755;
            }
            reply(dev, h->unique, 0, &a, sizeof a);
            break;
        }
        case LOOKUP: {
            struct entry_out e = {.nodeid = 2, .attr = attr};
            reply(dev, h->unique, 0, &e, sizeof e);
            break;
        }
        case OPEN:
        case OPENDIR: {
            struct open_out o = {.fh = 1, .open_flags = h->opcode == OPEN}; /* direct I/O */
            reply(dev, h->unique, 0, &o, sizeof o);
            break;
        }
        case FORGET:
            break;
        default:
            if (h->unique)
                reply(dev, h->unique, -ENOSYS, NULL, 0);
        }
    }
}

#define ROOT "/mnt/a"
#define PATH ROOT "/f"
static void fuse(const char *name, unsigned op)
{
    test = name;
    int pc[2], dev = open("/dev/fuse", O_RDWR);
    char opts[96];
    CHECK(dev >= 0 && !pipe(pc));
    snprintf(opts, sizeof opts, "fd=%d,rootmode=40000,user_id=0,group_id=0", dev);
    CHECK(!mount("kill", ROOT, "fuse", MS_NOSUID | MS_NODEV, opts));
    pid_t server = start(name);
    if (!server)
        serve(dev, op, pc[1]);
    close(dev);
    int fd = -1;
    if (op == READ || op == WRITE)
        fd = open(PATH, O_RDWR);
    if (op == READDIR)
        fd = open(ROOT, O_RDONLY | O_DIRECTORY);
    if (op == READ || op == WRITE || op == READDIR)
        CHECK(fd >= 0);
    if (!ours && (op == READ || op == WRITE))
        CHECK(!close(dup(fd)));         /* probe FLUSH before going silent */
    int lock = open(LOCK, O_RDWR);
    CHECK(lock >= 0);
    pid_t p = start(name);
    if (!p) {
        struct stat st;
        switch (op) {
        case FLUSH:
            CHECK(open(PATH, O_RDONLY) >= 0);
            syscall(SYS_exit, 7);
            break;
        case INIT:
        case LOOKUP: stat(PATH, &st); break;
        case GETATTR: stat(ROOT, &st); break;
        case OPEN: open(PATH, O_RDONLY); break;
        case READ:
            CHECK(!flock(lock, LOCK_EX));
            read(fd, buf, 1);
            break;
        case WRITE: write(fd, buf, sizeof buf); break;
        case READDIR: syscall(SYS_getdents64, fd, buf, sizeof buf); break;
        }
        fail(__LINE__);
    }
    close(lock);                        /* only the reader owns the lock */
    if (op == FLUSH) {
        /* No exit_group, so no group_exit bit. Once a zombie the
         * child cannot be kicked. Last close must finish unaided. */
        int st;
        long then = ms();
        CHECK(waitpid(p, &st, 0) == p && WIFEXITED(st) && WEXITSTATUS(st) == 7);
        CHECK(ms() - then < 1000);
        if (!quiet)
            puts("note: last SYS_exit collected despite silent FLUSH");
    } else {
        receive(pc[0], buf, 1);
        usleep(10000);
        if (op == READ) {
            int other = open(LOCK, O_RDWR);
            CHECK(other >= 0 && flock(other, LOCK_EX | LOCK_NB) < 0 && errno == EAGAIN);
            BLOCK("flock behind silent FUSE", flock(other, LOCK_EX));
            close(other);
            /* Punix drops pos_lock and waits on ffile.busy. */
            if (ours) {
                extra = 1;
                BLOCK("position behind silent FUSE", read(fd, buf, 1));
                extra = 0;
                struct pollfd f = {pc[0], POLLIN, 0};
                CHECK(!poll(&f, 1, 0)); /* no second READ got through */
            }
        }
        test = name;
        collect(p);
    }
    usleep(10000);
    test = "FUSE daemon";
    collect(server);
    if (fd >= 0)
        close(fd);
    CHECK(!umount(ROOT));
    close(pc[0]);
    close(pc[1]);
}

/* Act as netd ourselves. Complete only the setup, including the
 * readiness notification needed to reach ACCEPT, SEND or RECV.
 * Withhold the target reply, or the next readiness change. */
enum { WAIT_READY = 100, WAIT_TIMED, FULL, SLOTS = 64 }; /* FUSE_REQ_MAX */

/* On Punix init signals only after taking the first RECV. */
static void readers(int s, int ready)
{
    int syncfd[2];
    CHECK(!pipe(syncfd));
    pid_t first = start("net recv");
    if (!first) {
        CHECK(write(syncfd[1], "!", 1) == 1);
        recv(s, buf, 1, 0);
        fail(__LINE__);
    }
    receive(syncfd[0], buf, 1);
    if (ours)
        receive(ready, buf, 1);
    else
        usleep(10000);
    BLOCK("sk_reserve", recv(s, buf, 1, 0));
    test = "net recv";
    collect(first);
    close(syncfd[0]);
    close(syncfd[1]);
}

static void network(const char *name, unsigned target)
{
    test = name;
    int dev = open("/dev/netsock", O_RDWR);
    struct netsock_in_header *h = (void *)request;
    CHECK(dev >= 0 && read(dev, request, sizeof request) >= (long)sizeof *h && h->opcode == NETSOCK_INIT);
    struct netsock_notify_init init = {.major = NETSOCK_MAJOR_VERSION, .minor = NETSOCK_OPTIONS_MINOR};
    reply(dev, 0, NETSOCK_NOTIFY_INIT, &init, sizeof init);
    if (target == FULL)
        BLOCK("netsock daemon read", read(dev, request, sizeof request));
    int pc[2];
    CHECK(!pipe(pc));
    pid_t p = start(name);
    if (!p) {
        close(dev);
        if (target == FULL) {
            /* Queue SLOTS no-reply CLOSEs. The next one needs a
             * free slot before it can even publish its request. */
            int fds[SLOTS + 1];
            for (int i = 0; i <= SLOTS; i++)
                CHECK((fds[i] = socket(AF_INET, SOCK_STREAM, 0)) >= 0);
            for (int i = 0; i < SLOTS; i++)
                CHECK(!close(fds[i]));
            CHECK(write(pc[1], "!", 1) == 1);
            close(fds[SLOTS]);
            fail(__LINE__);
        }
        struct sockaddr_in addr = {.sin_family = AF_INET, .sin_port = htons(80),
                                   .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
        int s = socket(AF_INET, SOCK_STREAM, 0);
        CHECK(s >= 0);
        if (target == NETSOCK_ACCEPT) {
            CHECK(!listen(s, 1));
            accept(s, NULL, NULL);
        } else {
            CHECK(!connect(s, (void *)&addr, sizeof addr));
            if (target == WAIT_TIMED) {
                struct timeval tv = {60, 0};
                CHECK(!setsockopt(s, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv));
            }
            if (target == NETSOCK_RECV) {
                readers(s, pc[0]);
                _exit(0);
            }
            if (target == NETSOCK_SEND)
                send(s, buf, 1, 0);
            else
                recv(s, buf, 1, 0);
        }
        fail(__LINE__);
    }
    int sockets = 0;
    for (;;) {
        struct pollfd f = {dev, POLLIN, 0};
        CHECK(poll(&f, 1, 1000) == 1 && read(dev, request, sizeof request) >= (long)sizeof *h);
        if (h->opcode == target)
            break;
        switch (h->opcode) {
        case NETSOCK_SOCKET:
        case NETSOCK_SETSOCKOPT:
            break;
        case NETSOCK_LISTEN:
        case NETSOCK_CONNECT: {
            struct netsock_notify_ready ready = {.sock = h->sock, .seq = 1,
                .mask = target == NETSOCK_SEND ? POLLOUT : target == NETSOCK_ACCEPT || target == NETSOCK_RECV ? POLLIN : 0};
            reply(dev, 0, NETSOCK_NOTIFY_READY, &ready, sizeof ready);
            break;
        }
        case NETSOCK_GETSOCKOPT: {
            struct timeval tv = {60, 0};
            CHECK(target == WAIT_TIMED);
            reply(dev, h->unique, 0, &tv, sizeof tv);
            goto held;
        }
        default:
            fail(__LINE__);
        }
        reply(dev, h->unique, 0, NULL, 0);
        if (target == FULL && ++sockets == SLOTS + 1) {
            receive(pc[0], buf, 1);
            break;
        }
        if (target == WAIT_READY && h->opcode == NETSOCK_CONNECT)
            break;
    }
held:
    if (target == NETSOCK_RECV) {
        int st;
        CHECK(write(pc[1], "!", 1) == 1);
        CHECK(waitpid(p, &st, 0) == p && WIFEXITED(st) && !WEXITSTATUS(st));
    } else {
        usleep(10000);
        collect(p);
    }
    close(pc[0]);
    close(pc[1]);
    close(dev);
}

static void devices(void)
{
    if (ours) {
        int fd = open("/dev/net0", O_RDWR);
        CHECK(fd >= 0);
        BLOCK("frame read", read(fd, buf, sizeof buf));
        close(fd);
        extra = 1;
        network("full request table", FULL);
        extra = 0;
        network("net accept", NETSOCK_ACCEPT);
        network("net connect", NETSOCK_CONNECT);
        network("net recv", NETSOCK_RECV);
        network("net send", NETSOCK_SEND);
        network("net readiness", WAIT_READY);
        network("net timed readiness", WAIT_TIMED);
    } else {
        /* No netsock or frame device on Linux. Use a silent local
         * peer, a listener with no clients and a full backlog. */
        int s[2];
        CHECK(!socketpair(AF_UNIX, SOCK_DGRAM, 0, s));
        BLOCK("frame read", recv(s[0], buf, sizeof buf, 0));
        close(s[0]);
        close(s[1]);
        local_listener("net accept", "net connect");
        CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, s));
        readers(s[0], -1);
        fill(s[0]);
        BLOCK("net send", send(s[0], buf, 1, 0));
        close(s[0]);
        close(s[1]);
        CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, s));
        BLOCK("net readiness", recv(s[0], buf, 1, 0));
        struct timeval tv = {60, 0};
        CHECK(!setsockopt(s[0], SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv));
        BLOCK("net timed readiness", recv(s[0], buf, 1, 0));
        close(s[0]);
        close(s[1]);
    }
}

static void inventory(void)
{
    process_waits();
    files();
    local_listener("unix accept", "unix connect");
    pair(SOCK_STREAM, "stream read", "stream write");
    pair(SOCK_DGRAM, "dgram read", "dgram write");
    pair(SOCK_SEQPACKET, "seqpacket read", "seqpacket write");
    named_dgram();
    if (ours) {
        extra = 1;
        fuse("last SYS_exit", FLUSH);
        fuse("FUSE init", INIT);
        fuse("FUSE getattr", GETATTR);
        extra = 0;
    }
    fuse("FUSE stat", LOOKUP);
    fuse("FUSE open", OPEN);
    fuse("FUSE read", READ);
    fuse("FUSE write", WRITE);
    fuse("FUSE readdir", READDIR);
    devices();
    CHECK(!unlink(LOCK));
}

int main(void)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    int mem = open("/dev/null", O_RDONLY);
    unsigned long a[FRAME_WORDS], b[FRAME_WORDS];
    ours = !frame_words(mem, a);
    if (!ours) {
        int ko = open("/lib/fuse.ko", O_RDONLY);
        CHECK(ko >= 0 && !syscall(SYS_finit_module, ko, "", 0));
        close(ko);
    }
    inventory();
    quiet = 1;
    if (ours) {
        /* Let the reaper return the warm-up's units and those of
         * each discarded sample before starting another round. */
        for (int i = 0; ; i++) {
            CHECK(i < FRAME_TRIES);
            usleep(500000);
            CHECK(!frame_words_quiet(mem, a));
            inventory();
            CHECK(!frame_words_quiet(mem, b));
            if (!units_born(a, b))
                break;
        }
        CHECK(frames_loose(b) >= frames_loose(a));
    }
    puts("t: frames recovered");
    puts("t: done");
    fflush(stdout);
    for (;;)
        pause();
}
