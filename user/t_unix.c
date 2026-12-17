/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md) of local
 * sockets (PLAN.md, n2f; doc/sock-survey.md): socketpair(AF_UNIX) of
 * the three types, the pair's reads, writes, closes and shutdowns in
 * every order, what poll and epoll say of each state, and descriptors
 * passed by SCM_RIGHTS: across fork, across threads, never received,
 * into a control buffer too short, and as many as one message takes.
 * Hosted C against musl 1.2.5, run as init on the reference kernel
 * and on this one; no typed input. One "t: " line per fact, each
 * computed before it is printed, and nothing a kernel chooses (a
 * buffer's capacity, a descriptor's inode) is printed. sendmsg and
 * recvmsg are the system calls themselves: musl's wrappers copy the
 * control buffer through 1024 bytes of their own, which 253
 * descriptors pass and a bad pointer faults in. Two lines say
 * whether the kernel the program runs on (uname) answers as it
 * documents, where this kernel differs on purpose: an AF_UNIX socket
 * as SCM_RIGHTS payload, and MSG_PEEK. The frames line compares this
 * kernel's own count of the frames pipes and the slab hold, before
 * and after a pass (/dev/null's MEM_GETFRAMES);
 * the reference kernel has none and prints the same words. It ends
 * by sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MEM_GETFRAMES 0x89f8                         /* files/mem.h: this kernel's count */
#define MEM_FRAMES_WORDS 19

static int ours;                                     /* uname says Punix */
static volatile int sigpipes;

static void on_pipe(int s) { (void)s; sigpipes++; }

static const char *en(int e)
{
    static char other[8][24];
    static int k;
    switch (e) {
    case 0: return "0";
    case EAGAIN: return "EAGAIN";
    case EINVAL: return "EINVAL";
    case EBADF: return "EBADF";
    case EFAULT: return "EFAULT";
    case ENOSYS: return "ENOSYS";
    case EINTR: return "EINTR";
    case EPIPE: return "EPIPE";
    case ENOTSOCK: return "ENOTSOCK";
    case ENOTCONN: return "ENOTCONN";
    case ECONNRESET: return "ECONNRESET";
    case ECONNREFUSED: return "ECONNREFUSED";
    case EMSGSIZE: return "EMSGSIZE";
    case EOPNOTSUPP: return "EOPNOTSUPP";
    case EPROTONOSUPPORT: return "EPROTONOSUPPORT";
    case ESOCKTNOSUPPORT: return "ESOCKTNOSUPPORT";
    case EAFNOSUPPORT: return "EAFNOSUPPORT";
    case ENOPROTOOPT: return "ENOPROTOOPT";
    case ETOOMANYREFS: return "ETOOMANYREFS";
    case ESPIPE: return "ESPIPE";
    case ENOTTY: return "ENOTTY";
    case EMFILE: return "EMFILE";
    }
    k = (k + 1) % 8;
    snprintf(other[k], sizeof other[k], "errno %d", e);
    return other[k];
}

/* A call's answer as text: the count, or the error's name. A call's
 * answer is kept as the count or minus its errno (E, and the macros
 * after it), so a line may print the answers of calls made before
 * other calls. */
static const char *ans(long r)
{
    static char buf[8][24];
    static int k;
    if (r < 0)
        return en((int)-r);
    k = (k + 1) % 8;
    snprintf(buf[k], sizeof buf[k], "%ld", r);
    return buf[k];
}

static long E(long r) { return r < 0 ? -(long)errno : r; }
#define read(...) E(read(__VA_ARGS__))
#define write(...) E(write(__VA_ARGS__))
#define readv(...) E(readv(__VA_ARGS__))
#define writev(...) E(writev(__VA_ARGS__))
#define send(...) E(send(__VA_ARGS__))
#define recv(...) E(recv(__VA_ARGS__))
#define shutdown(...) E(shutdown(__VA_ARGS__))
#define socketpair(...) E(socketpair(__VA_ARGS__))
#define getsockopt(...) E(getsockopt(__VA_ARGS__))
#define setsockopt(...) E(setsockopt(__VA_ARGS__))
#define lseek(...) E(lseek(__VA_ARGS__))
#define fstat(...) E(fstat(__VA_ARGS__))

static void pause_ms(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, 0);
}

static const char *tname(int t)
{
    return t == SOCK_STREAM ? "stream" : t == SOCK_DGRAM ? "dgram" : "seqpacket";
}

static void pair(int type, int sv[2])
{
    sv[0] = sv[1] = -1;
    long r = socketpair(AF_UNIX, type, 0, sv);
    if (r != 0)
        printf("t: socketpair failed %s\n", ans(r));
}

/* What poll says of one descriptor, asked everything. */
static int pl(int fd)
{
    struct pollfd p = { fd, POLLIN | POLLOUT | POLLPRI | POLLRDHUP, 0 };
    if (poll(&p, 1, 0) < 0)
        return -1;
    return p.revents;
}

/* Text of n bytes read, for a line. */
static const char *txt(const char *b, long n)
{
    static char out[4][64];
    static int k;
    k = (k + 1) % 4;
    if (n < 0)
        return "-";
    if (n > 60)
        n = 60;
    memcpy(out[k], b, (size_t)n);
    out[k][n] = 0;
    return out[k];
}

/* --- descriptor passing ------------------------------------------- */

/* Send n bytes and nfd descriptors in one message. */
static long send_fds(int s, const void *b, size_t n, const int *fds, int nfd, int flags)
{
    static char cbuf[CMSG_SPACE(sizeof(int) * 256)];
    struct iovec iov = { (void *)b, n };
    struct msghdr m;
    memset(&m, 0, sizeof m);
    m.msg_iov = &iov;
    m.msg_iovlen = 1;
    if (nfd > 0) {
        m.msg_control = cbuf;
        m.msg_controllen = CMSG_SPACE(sizeof(int) * (size_t)nfd);
        struct cmsghdr *c = (struct cmsghdr *)cbuf;
        c->cmsg_level = SOL_SOCKET;
        c->cmsg_type = SCM_RIGHTS;
        c->cmsg_len = CMSG_LEN(sizeof(int) * (size_t)nfd);
        memcpy(CMSG_DATA(c), fds, sizeof(int) * (size_t)nfd);
    }
    return E(syscall(SYS_sendmsg, s, &m, flags));
}

/* Receive into b and into room for `room` descriptors (-1: no control
 * buffer at all); *got is the descriptors that came, *mflags the
 * message's flags. */
static long recv_fds(int s, void *b, size_t n, int *fds, int room, int *got, int *mflags, int flags)
{
    static char cbuf[CMSG_SPACE(sizeof(int) * 256)];
    struct iovec iov = { b, n };
    struct msghdr m;
    memset(&m, 0, sizeof m);
    m.msg_iov = &iov;
    m.msg_iovlen = 1;
    if (room >= 0) {
        m.msg_control = cbuf;
        m.msg_controllen = room == 0 ? 0 : CMSG_SPACE(sizeof(int) * (size_t)room);
    }
    *got = 0;
    *mflags = 0;
    long r = E(syscall(SYS_recvmsg, s, &m, flags));
    if (r < 0)
        return r;
    *mflags = m.msg_flags;
    struct cmsghdr *c = CMSG_FIRSTHDR(&m);           /* one control message at most is expected */
    if (c != NULL && c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_RIGHTS) {
        int k = (int)((c->cmsg_len - CMSG_LEN(0)) / sizeof(int));
        memcpy(fds, CMSG_DATA(c), sizeof(int) * (size_t)k);
        *got = k;
    }
    return r;
}

/* Does the pipe whose read end is r see end of file now (every write
 * end closed)? 1 yes, 0 no (it would block), -1 something else. */
static int eof_now(int r)
{
    char c;
    int fl = fcntl(r, F_GETFL);
    fcntl(r, F_SETFL, fl | O_NONBLOCK);
    long k = read(r, &c, 1);
    fcntl(r, F_SETFL, fl);
    if (k == 0)
        return 1;
    if (k == -EAGAIN)
        return 0;
    return -1;
}

/* --- this kernel's frames ------------------------------------------ */

/* The frames a pair holds are its pipes' rings (owner 9, files/
 * pipe_alloc.c) and its records in the slab (owner 2); the count of
 * free frames is not compared, since a thread's and a child's kernel
 * stacks leave page tables of the kernel's own behind them. The
 * rings' frames must be exactly back; the slab's may differ by the
 * one frame a size class takes or gives back at a boundary (seen
 * once in a full run of the gate, never in the program alone), so a
 * pass that leaked a frame's worth of records fails and less does
 * not show here. Both counts at a quiet moment: two reads 50 ms
 * apart that agree. */
#define OWNER_SLAB 2
#define OWNER_PIPE 9
static int frames_fd = -1;
struct held { unsigned long slab, pipe; };
static struct held frames_held(void)
{
    unsigned long a[MEM_FRAMES_WORDS], b[MEM_FRAMES_WORDS];
    struct held h = { 0, 0 };
    memset(a, 0, sizeof a);
    if (frames_fd < 0 || ioctl(frames_fd, MEM_GETFRAMES, a) != 0)
        return h;
    for (int i = 0; i < 40; i++) {
        pause_ms(50);
        memset(b, 0, sizeof b);
        ioctl(frames_fd, MEM_GETFRAMES, b);
        if (b[OWNER_SLAB] == a[OWNER_SLAB] && b[OWNER_PIPE] == a[OWNER_PIPE])
            break;
        memcpy(a, b, sizeof a);
    }
    h.slab = a[OWNER_SLAB];
    h.pipe = a[OWNER_PIPE];
    return h;
}

/* --- the making ---------------------------------------------------- */

static void t_make(void)
{
    int sv[2];
    for (int i = 0; i < 3; i++) {
        int type = i == 0 ? SOCK_STREAM : i == 1 ? SOCK_SEQPACKET : SOCK_DGRAM;
        int r = socketpair(AF_UNIX, type, 0, sv);
        int ty = -1, er = -1, dom = -1, pro = -1, acc = -1, snd = -1, rcv = -1;
        socklen_t l = sizeof ty;
        int g1 = getsockopt(sv[0], SOL_SOCKET, SO_TYPE, &ty, &l);
        l = sizeof er;
        int g2 = getsockopt(sv[0], SOL_SOCKET, SO_ERROR, &er, &l);
        l = sizeof dom;
        getsockopt(sv[0], SOL_SOCKET, SO_DOMAIN, &dom, &l);
        l = sizeof pro;
        getsockopt(sv[0], SOL_SOCKET, SO_PROTOCOL, &pro, &l);
        l = sizeof acc;
        getsockopt(sv[0], SOL_SOCKET, SO_ACCEPTCONN, &acc, &l);
        l = sizeof snd;
        getsockopt(sv[0], SOL_SOCKET, SO_SNDBUF, &snd, &l);
        l = sizeof rcv;
        getsockopt(sv[0], SOL_SOCKET, SO_RCVBUF, &rcv, &l);
        struct ucred uc = { -1, (uid_t)-1, (gid_t)-1 };
        l = sizeof uc;
        int g3 = getsockopt(sv[1], SOL_SOCKET, SO_PEERCRED, &uc, &l);
        struct stat st;
        memset(&st, 0, sizeof st);
        int fs = fstat(sv[0], &st);
        printf("t: make %s r=%d distinct=%d type=%s/%d err=%s/%d domain=%d proto=%d accept=%d\n", tname(type), r,
               sv[0] != sv[1] && sv[0] > 2 && sv[1] > 2, ans(g1), ty == type, ans(g2), er, dom, pro, acc);
        printf("t: make %s sndbuf=%d rcvbuf=%d peercred=%s pid=%d uid=%d gid=%d len=%d self=%d\n", tname(type), snd,
               rcv, ans(g3), (int)uc.pid, (int)uc.uid, (int)uc.gid, (int)l, uc.pid == getpid());
        printf("t: make %s fstat=%s sock=%d fl=%o fd=%d lseek=%s poll=%x/%x\n", tname(type), ans(fs),
               S_ISSOCK(st.st_mode), fcntl(sv[0], F_GETFL) & (O_ACCMODE | O_NONBLOCK), fcntl(sv[0], F_GETFD),
               ans(lseek(sv[0], 0, SEEK_CUR)), pl(sv[0]), pl(sv[1]));
        close(sv[0]);
        close(sv[1]);
    }
    int r = socketpair(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0, sv);
    printf("t: make flags r=%d nb=%d/%d cx=%d/%d\n", r, (fcntl(sv[0], F_GETFL) & O_NONBLOCK) != 0,
           (fcntl(sv[1], F_GETFL) & O_NONBLOCK) != 0, fcntl(sv[0], F_GETFD), fcntl(sv[1], F_GETFD));
    close(sv[0]);
    close(sv[1]);
    int next = dup(0);
    close(next);
    printf("t: make type 0: %s\n", ans(socketpair(AF_UNIX, 0, 0, sv)));
    printf("t: make type 77: %s\n", ans(socketpair(AF_UNIX, 77, 0, sv)));
    printf("t: make protocol 1: %s\n", ans(socketpair(AF_UNIX, SOCK_STREAM, 1, sv)));
    close(sv[0]);
    close(sv[1]);
    printf("t: make protocol 7: %s\n", ans(socketpair(AF_UNIX, SOCK_STREAM, 7, sv)));
    printf("t: make bad flag: %s\n", ans(socketpair(AF_UNIX, SOCK_STREAM | 0x40, 0, sv)));
    printf("t: make null: %s\n", ans(socketpair(AF_UNIX, SOCK_STREAM, 0, (int *)0)));
    printf("t: make bad pointer: %s\n", ans(socketpair(AF_UNIX, SOCK_STREAM, 0, (int *)8)));
    int after = dup(0);
    close(after);
    printf("t: make nothing left open by a failure: %d\n", next == after);
    int ty = 0;
    socklen_t l = sizeof ty;
    printf("t: getsockopt on a pipe: %s\n", ans(getsockopt(0, SOL_SOCKET, SO_TYPE, &ty, &l)));
    printf("t: shutdown on a tty: %s bad fd: %s\n", ans(shutdown(0, SHUT_WR)), ans(shutdown(99, SHUT_WR)));
    pair(SOCK_STREAM, sv);
    l = sizeof ty;
    printf("t: getsockopt level 99: %s", ans(getsockopt(sv[0], 99, SO_TYPE, &ty, &l)));
    l = sizeof ty;
    printf(" option 9999: %s", ans(getsockopt(sv[0], SOL_SOCKET, 9999, &ty, &l)));
    l = 2;
    ty = -1;
    int g = getsockopt(sv[0], SOL_SOCKET, SO_TYPE, &ty, &l);
    printf(" short: %s len=%d v=%d", ans(g), (int)l, ty & 0xffff);
    printf(" null: %s\n", ans(getsockopt(sv[0], SOL_SOCKET, SO_TYPE, 0, 0)));
    int one = 1;
    printf("t: setsockopt passcred: %s sndbuf: %s option 9999: %s\n",
           ans(setsockopt(sv[0], SOL_SOCKET, SO_PASSCRED, &one, sizeof one)),
           ans(setsockopt(sv[0], SOL_SOCKET, SO_SNDBUF, &one, sizeof one)),
           ans(setsockopt(sv[0], SOL_SOCKET, 9999, &one, sizeof one)));
    printf("t: shutdown how 3: %s\n", ans(shutdown(sv[0], 3)));
    close(sv[0]);
    close(sv[1]);
}

/* --- a stream pair -------------------------------------------------- */

static void *late_write(void *a)
{
    pause_ms(100);
    (void)!write(*(int *)a, "late", 4);
    return 0;
}

static void *late_close(void *a)
{
    pause_ms(100);
    close(*(int *)a);
    return 0;
}

static void *late_shut(void *a)
{
    pause_ms(100);
    shutdown(*(int *)a, SHUT_WR);
    return 0;
}

static void t_stream(void)
{
    int sv[2];
    char b[256];
    long r, r2;
    pair(SOCK_STREAM, sv);
    r = write(sv[0], "hello", 5);
    r2 = write(sv[0], "abc", 3);
    int p0 = pl(sv[0]), p1 = pl(sv[1]);
    long k = read(sv[1], b, sizeof b);
    printf("t: stream two writes %s %s poll=%x/%x one read %s \"%s\" poll=%x\n", ans(r), ans(r2), p0, p1, ans(k),
           txt(b, k), pl(sv[1]));
    r = write(sv[1], "0123456789", 10);
    k = read(sv[0], b, 4);
    printf("t: stream back %s read4 %s \"%s\"", ans(r), ans(k), txt(b, k));
    k = read(sv[0], b, sizeof b);
    printf(" rest %s \"%s\"\n", ans(k), txt(b, k));
    struct iovec wv[3] = { { "ab", 2 }, { "", 0 }, { "cde", 3 } };
    char x[2], y[8];
    struct iovec rv[2] = { { x, 2 }, { y, 8 } };
    r = writev(sv[0], wv, 3);
    k = readv(sv[1], rv, 2);
    printf("t: stream writev %s readv %s \"%s\"", ans(r), ans(k), txt(x, k > 2 ? 2 : k));
    printf("+\"%s\"\n", txt(y, k > 2 ? k - 2 : 0));
    printf("t: stream empty: recv dontwait %s", ans(recv(sv[1], b, sizeof b, MSG_DONTWAIT)));
    fcntl(sv[1], F_SETFL, O_NONBLOCK);
    printf(" nonblocking read %s", ans(read(sv[1], b, sizeof b)));
    fcntl(sv[1], F_SETFL, 0);
    printf(" send %s recv %s", ans(send(sv[0], "xy", 2, 0)), ans(recv(sv[1], b, sizeof b, 0)));
    printf(" read of 0: %s write of 0: %s\n", ans(read(sv[1], b, 0)), ans(write(sv[0], b, 0)));

    /* blocking reads woken by a write, by a close, by a shutdown */
    pthread_t th;
    pthread_create(&th, 0, late_write, &sv[0]);
    k = read(sv[1], b, sizeof b);
    pthread_join(th, 0);
    printf("t: stream blocked read woken by a write: %s \"%s\"\n", ans(k), txt(b, k));
    pthread_create(&th, 0, late_shut, &sv[0]);
    k = read(sv[1], b, sizeof b);
    pthread_join(th, 0);
    printf("t: stream blocked read woken by shutdown: %s poll=%x/%x\n", ans(k), pl(sv[0]), pl(sv[1]));
    close(sv[0]);
    close(sv[1]);
    pair(SOCK_STREAM, sv);
    pthread_create(&th, 0, late_close, &sv[0]);
    k = read(sv[1], b, sizeof b);
    pthread_join(th, 0);
    printf("t: stream blocked read woken by close: %s poll=%x\n", ans(k), pl(sv[1]));
    close(sv[1]);

    /* the peer closed: with nothing unread, with data unread by us,
     * with data unread by the peer */
    pair(SOCK_STREAM, sv);
    close(sv[1]);
    int pa = pl(sv[0]);
    k = read(sv[0], b, sizeof b);
    sigpipes = 0;
    r = write(sv[0], "x", 1);
    int e1 = sigpipes;
    r2 = send(sv[0], "x", 1, MSG_NOSIGNAL);
    printf("t: stream peer closed: poll=%x read %s write %s sigpipe=%d nosignal %s sigpipe=%d read %s\n", pa, ans(k),
           ans(r), e1, ans(r2), sigpipes - e1, ans(read(sv[0], b, sizeof b)));
    int er = -1;
    socklen_t l = sizeof er;
    getsockopt(sv[0], SOL_SOCKET, SO_ERROR, &er, &l);
    printf("t: stream peer closed: so_error=%d\n", er);
    close(sv[0]);

    pair(SOCK_STREAM, sv);
    (void)!write(sv[1], "last", 4);
    close(sv[1]);
    pa = pl(sv[0]);
    k = read(sv[0], b, 2);
    printf("t: stream data then close: poll=%x read %s \"%s\"", pa, ans(k), txt(b, k));
    k = read(sv[0], b, sizeof b);
    printf(" read %s \"%s\" read %s poll=%x\n", ans(k), txt(b, k), ans(read(sv[0], b, sizeof b)), pl(sv[0]));
    close(sv[0]);

    pair(SOCK_STREAM, sv);
    (void)!write(sv[0], "unread", 6);
    close(sv[1]);                                    /* it never read them */
    pa = pl(sv[0]);
    k = read(sv[0], b, sizeof b);
    printf("t: stream closed with ours unread: poll=%x read %s", pa, ans(k));
    printf(" read %s write %s poll=%x\n", ans(read(sv[0], b, sizeof b)), ans(send(sv[0], "x", 1, MSG_NOSIGNAL)),
           pl(sv[0]));
    close(sv[0]);

    /* shutdown, each way */
    pair(SOCK_STREAM, sv);
    (void)!write(sv[0], "pre", 3);
    r = shutdown(sv[0], SHUT_WR);
    int q0 = pl(sv[0]), q1 = pl(sv[1]);
    sigpipes = 0;
    r2 = write(sv[0], "x", 1);
    k = read(sv[1], b, sizeof b);
    printf("t: stream shut wr %s poll=%x/%x write %s sigpipe=%d peer read %s \"%s\" then %s", ans(r), q0, q1, ans(r2),
           sigpipes, ans(k), txt(b, k), ans(read(sv[1], b, sizeof b)));
    r = write(sv[1], "back", 4);
    k = read(sv[0], b, sizeof b);
    printf(" peer write %s read %s \"%s\" again %s\n", ans(r), ans(k), txt(b, k), ans(shutdown(sv[0], SHUT_WR)));
    close(sv[0]);
    close(sv[1]);

    pair(SOCK_STREAM, sv);
    r = shutdown(sv[0], SHUT_RD);
    q0 = pl(sv[0]);
    q1 = pl(sv[1]);
    k = read(sv[0], b, sizeof b);
    r2 = send(sv[1], "x", 1, MSG_NOSIGNAL);
    printf("t: stream shut rd %s poll=%x/%x read %s peer write %s", ans(r), q0, q1, ans(k), ans(r2));
    r = write(sv[0], "out", 3);
    k = read(sv[1], b, sizeof b);
    printf(" write %s peer read %s \"%s\"\n", ans(r), ans(k), txt(b, k));
    close(sv[0]);
    close(sv[1]);

    pair(SOCK_STREAM, sv);
    r = shutdown(sv[0], SHUT_RDWR);
    q0 = pl(sv[0]);
    q1 = pl(sv[1]);
    printf("t: stream shut rdwr %s poll=%x/%x read %s write %s peer read %s peer write %s\n", ans(r), q0, q1,
           ans(read(sv[0], b, sizeof b)), ans(send(sv[0], "x", 1, MSG_NOSIGNAL)), ans(read(sv[1], b, sizeof b)),
           ans(send(sv[1], "x", 1, MSG_NOSIGNAL)));
    close(sv[0]);
    close(sv[1]);

    /* full: a non-blocking writer meets EAGAIN, a read makes room */
    pair(SOCK_STREAM | SOCK_NONBLOCK, sv);
    static char blk[1024];
    long sent = 0, gotn = 0;
    memset(blk, 'f', sizeof blk);
    for (int i = 0; i < 100000; i++) {
        r = write(sv[0], blk, sizeof blk);
        if (r < 0)
            break;
        sent += r;
    }
    long ef = r;
    int pf = pl(sv[0]);
    for (;;) {
        k = read(sv[1], blk, sizeof blk);
        if (k <= 0)
            break;
        gotn += k;
    }
    printf("t: stream full: %s some=%d poll out=%d drained all=%d then %s poll=%x write %s\n", ans(ef), sent > 0,
           (pf & POLLOUT) != 0, gotn == sent, ans(k), pl(sv[0]), ans(write(sv[0], "x", 1)));
    close(sv[0]);
    close(sv[1]);
}

/* --- records: seqpacket and datagram -------------------------------- */

static void t_records(int type)
{
    int sv[2];
    char b[256];
    long r, r2, k, k2;
    const char *T = tname(type);
    pair(type, sv);
    r = write(sv[0], "hello", 5);
    r2 = write(sv[0], "abc", 3);
    int p1 = pl(sv[1]);
    k = read(sv[1], b, sizeof b);
    printf("t: %s two writes %s %s poll=%x read %s \"%s\"", T, ans(r), ans(r2), p1, ans(k), txt(b, k));
    k2 = read(sv[1], b, sizeof b);
    printf(" read %s \"%s\" poll=%x\n", ans(k2), txt(b, k2), pl(sv[1]));
    (void)!write(sv[0], "0123456789", 10);
    (void)!write(sv[0], "next", 4);
    int n, mf, fds[4];
    k = recv_fds(sv[1], b, 4, fds, 1, &n, &mf, 0);
    printf("t: %s short buffer: %s \"%s\" trunc=%d", T, ans(k), txt(b, k), (mf & MSG_TRUNC) != 0);
    k = read(sv[1], b, sizeof b);
    printf(" next %s \"%s\"\n", ans(k), txt(b, k));
    struct iovec wv[2] = { { "ab", 2 }, { "cde", 3 } };
    char x[2], y[8];
    struct iovec rv[2] = { { x, 2 }, { y, 8 } };
    r = writev(sv[0], wv, 2);
    k = readv(sv[1], rv, 2);
    printf("t: %s writev %s readv %s \"%s\"", T, ans(r), ans(k), txt(x, k > 2 ? 2 : k));
    printf("+\"%s\"", txt(y, k > 2 ? k - 2 : 0));
    printf(" empty: dontwait %s", ans(recv(sv[1], b, sizeof b, MSG_DONTWAIT)));
    r = send(sv[0], "", 0, 0);
    int pz = pl(sv[1]);
    k = recv(sv[1], b, sizeof b, MSG_DONTWAIT);
    printf(" send of 0: %s poll=%x recv %s then %s\n", ans(r), pz, ans(k), ans(recv(sv[1], b, sizeof b, MSG_DONTWAIT)));
    static char big[70000];
    memset(big, 'b', sizeof big);
    r = send(sv[0], big, 2000, 0);
    k = recv(sv[1], big, sizeof big, 0);
    printf("t: %s 2000 bytes: send %s recv %s\n", T, ans(r), ans(k));

    pthread_t th;
    pthread_create(&th, 0, late_write, &sv[0]);
    k = read(sv[1], b, sizeof b);
    pthread_join(th, 0);
    printf("t: %s blocked read woken by a write: %s \"%s\"\n", T, ans(k), txt(b, k));

    (void)!write(sv[1], "last", 4);
    close(sv[1]);
    int pa = pl(sv[0]);
    k = recv(sv[0], b, sizeof b, MSG_DONTWAIT);
    printf("t: %s data then close: poll=%x read %s \"%s\"", T, pa, ans(k), txt(b, k));
    k = recv(sv[0], b, sizeof b, MSG_DONTWAIT);
    sigpipes = 0;
    r = write(sv[0], "x", 1);
    int s1 = sigpipes;
    r2 = send(sv[0], "x", 1, MSG_NOSIGNAL);
    printf(" read %s poll=%x write %s sigpipe=%d again %s\n", ans(k), pl(sv[0]), ans(r), s1, ans(r2));
    close(sv[0]);

    pair(type, sv);
    r = shutdown(sv[0], SHUT_WR);
    int q0 = pl(sv[0]), q1 = pl(sv[1]);
    sigpipes = 0;
    r2 = write(sv[0], "x", 1);
    printf("t: %s shut wr %s poll=%x/%x write %s sigpipe=%d peer read %s", T, ans(r), q0, q1, ans(r2), sigpipes,
           ans(recv(sv[1], b, sizeof b, MSG_DONTWAIT)));
    r = write(sv[1], "back", 4);
    k = recv(sv[0], b, sizeof b, MSG_DONTWAIT);
    printf(" peer write %s read %s\n", ans(r), ans(k));
    close(sv[0]);
    close(sv[1]);

    pair(type | SOCK_NONBLOCK, sv);
    long cnt = 0, gotn = 0;
    for (int i = 0; i < 100000; i++) {
        r = write(sv[0], b, 100);
        if (r < 0)
            break;
        cnt++;
    }
    long ef = r;
    int pf = pl(sv[0]);
    for (;;) {
        k = read(sv[1], b, sizeof b);
        if (k < 0)
            break;
        gotn++;
    }
    printf("t: %s full: %s some=%d poll out=%d drained all=%d then %s poll=%x write %s\n", T, ans(ef), cnt > 0,
           (pf & POLLOUT) != 0, gotn == cnt, ans(k), pl(sv[0]), ans(write(sv[0], "x", 1)));
    close(sv[0]);
    close(sv[1]);
}

/* --- epoll ---------------------------------------------------------- */

static void t_epoll(void)
{
    int sv[2];
    char b[64];
    pair(SOCK_STREAM | SOCK_NONBLOCK, sv);
    int ep = epoll_create1(0);
    struct epoll_event ev = { EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET, { .u32 = 7 } }, out[4];
    int a = epoll_ctl(ep, EPOLL_CTL_ADD, sv[0], &ev);
    int n1 = epoll_wait(ep, out, 4, 0);
    unsigned e1 = n1 > 0 ? out[0].events : 0;
    int n2 = epoll_wait(ep, out, 4, 0);
    (void)!write(sv[1], "in", 2);
    int n3 = epoll_wait(ep, out, 4, 0);
    unsigned e3 = n3 > 0 ? out[0].events : 0;
    int n4 = epoll_wait(ep, out, 4, 0);
    (void)!read(sv[0], b, sizeof b);
    shutdown(sv[1], SHUT_WR);
    int n5 = epoll_wait(ep, out, 4, 0);
    unsigned e5 = n5 > 0 ? out[0].events : 0;
    close(sv[1]);
    int n6 = epoll_wait(ep, out, 4, 0);
    unsigned e6 = n6 > 0 ? out[0].events : 0;
    printf("t: epoll edge add %d first %d %x again %d data %d %x again %d peer shut %d %x peer closed %d %x\n", a, n1,
           e1, n2, n3, e3, n4, n5, e5, n6, e6);
    close(sv[0]);
    close(ep);

    pair(SOCK_DGRAM, sv);
    ep = epoll_create1(0);
    ev.events = EPOLLIN;
    epoll_ctl(ep, EPOLL_CTL_ADD, sv[0], &ev);
    n1 = epoll_wait(ep, out, 4, 0);
    pthread_t th;
    pthread_create(&th, 0, late_write, &sv[1]);
    n2 = epoll_wait(ep, out, 4, 5000);
    pthread_join(th, 0);
    printf("t: epoll level dgram idle %d woken %d %x\n", n1, n2, n2 > 0 ? out[0].events : 0);
    close(sv[0]);
    close(sv[1]);
    close(ep);
}

/* --- SCM_RIGHTS ------------------------------------------------------ */

static int rcv_sock;
static void *recv_thread(void *a)
{
    char b[16];
    int fds[4], n, mf;
    long k = recv_fds(rcv_sock, b, sizeof b, fds, 4, &n, &mf, 0);
    long w = n == 1 ? write(fds[0], "thr", 3) : -1;
    *(long *)a = k * 100 + n * 10 + (w == 3);
    if (n == 1)
        close(fds[0]);
    return 0;
}

static void t_rights(int type)
{
    int sv[2], pp[2], fds[8], n, mf;
    char b[64];
    long r, k;
    const char *T = tname(type);

    /* one descriptor, then used */
    pair(type, sv);
    (void)!pipe(pp);
    r = send_fds(sv[0], "fd", 2, &pp[1], 1, 0);
    k = recv_fds(sv[1], b, sizeof b, fds, 4, &n, &mf, 0);
    int newfd = n == 1 ? fds[0] : -1;
    long w = write(newfd, "via", 3);
    long g = read(pp[0], b + 8, 8);
    printf("t: %s rights send %s recv %s \"%s\" fds=%d flags=%x new=%d cloexec=%d write %s read %s \"%s\"\n", T, ans(r),
           ans(k), txt(b, k), n, mf, newfd > 2 && newfd != pp[1], fcntl(newfd, F_GETFD), ans(w), ans(g),
           txt(b + 8, g));
    close(pp[1]);
    int e0 = eof_now(pp[0]);
    close(newfd);
    printf("t: %s rights the passed copy holds the pipe open: eof before its close %d after %d\n", T, e0,
           eof_now(pp[0]));
    close(pp[0]);

    /* MSG_CMSG_CLOEXEC; two descriptors; the same one twice */
    (void)!pipe(pp);
    int two[2] = { pp[1], pp[1] };
    r = send_fds(sv[0], "2", 1, two, 2, 0);
    k = recv_fds(sv[1], b, sizeof b, fds, 4, &n, &mf, MSG_CMSG_CLOEXEC);
    printf("t: %s rights two: send %s recv %s fds=%d distinct=%d cloexec=%d/%d\n", T, ans(r), ans(k), n,
           n == 2 && fds[0] != fds[1], n == 2 ? fcntl(fds[0], F_GETFD) : -1, n == 2 ? fcntl(fds[1], F_GETFD) : -1);
    close(pp[1]);
    if (n == 2) {
        close(fds[0]);
        int e1 = eof_now(pp[0]);
        close(fds[1]);
        printf("t: %s rights two: eof after one close %d after both %d\n", T, e1, eof_now(pp[0]));
    }
    close(pp[0]);

    /* a control buffer too short: three sent, room for one */
    int p3[3][2], three[3];
    for (int i = 0; i < 3; i++) {
        (void)!pipe(p3[i]);
        three[i] = p3[i][1];
    }
    r = send_fds(sv[0], "3", 1, three, 3, 0);
    for (int i = 0; i < 3; i++)
        close(p3[i][1]);
    k = recv_fds(sv[1], b, sizeof b, fds, 1, &n, &mf, 0);
    int e3[3];
    for (int i = 0; i < 3; i++)
        e3[i] = eof_now(p3[i][0]);
    printf("t: %s rights short control: send %s recv %s fds=%d ctrunc=%d eof=%d%d%d", T, ans(r), ans(k), n,
           (mf & MSG_CTRUNC) != 0, e3[0], e3[1], e3[2]);
    for (int i = 0; i < n; i++)
        close(fds[i]);
    printf(" after close %d%d\n", eof_now(p3[0][0]), eof_now(p3[1][0]));
    for (int i = 0; i < 3; i++)
        close(p3[i][0]);

    /* no control buffer at all: a plain read, and a recvmsg with none */
    (void)!pipe(pp);
    r = send_fds(sv[0], "n", 1, &pp[1], 1, 0);
    close(pp[1]);
    int eb = eof_now(pp[0]);
    k = read(sv[1], b, sizeof b);
    printf("t: %s rights read with no control: send %s eof before %d read %s eof after %d", T, ans(r), eb, ans(k),
           eof_now(pp[0]));
    close(pp[0]);
    (void)!pipe(pp);
    r = send_fds(sv[0], "n", 1, &pp[1], 1, 0);
    close(pp[1]);
    k = recv_fds(sv[1], b, sizeof b, fds, 0, &n, &mf, 0);
    printf(" recvmsg: %s fds=%d ctrunc=%d eof %d\n", ans(k), n, (mf & MSG_CTRUNC) != 0, eof_now(pp[0]));
    close(pp[0]);

    /* errors: a descriptor not open, a control message cut short */
    int bad = 99;
    r = send_fds(sv[0], "b", 1, &bad, 1, 0);
    printf("t: %s rights of a closed descriptor: %s", T, ans(r));
    {
        char cb[CMSG_SPACE(sizeof(int))];
        struct iovec iov = { "c", 1 };
        struct msghdr m;
        memset(&m, 0, sizeof m);
        m.msg_iov = &iov;
        m.msg_iovlen = 1;
        m.msg_control = cb;
        m.msg_controllen = sizeof cb;
        struct cmsghdr *c = (struct cmsghdr *)cb;
        c->cmsg_level = SOL_SOCKET;
        c->cmsg_type = SCM_RIGHTS;
        c->cmsg_len = CMSG_LEN(sizeof(int)) + 64;      /* past the buffer */
        printf(" a header past its buffer: %s", ans(E(syscall(SYS_sendmsg, sv[0], &m, 0))));
        c->cmsg_len = CMSG_LEN(sizeof(int));
        c->cmsg_type = 99;
        printf(" an unknown type: %s", ans(E(syscall(SYS_sendmsg, sv[0], &m, 0))));
        c->cmsg_level = 99;
        c->cmsg_type = SCM_RIGHTS;
        printf(" another level: %s", ans(E(syscall(SYS_sendmsg, sv[0], &m, 0))));
        m.msg_control = (void *)8;
        printf(" a bad pointer: %s", ans(E(syscall(SYS_sendmsg, sv[0], &m, 0))));
    }
    k = recv(sv[1], b, sizeof b, MSG_DONTWAIT);
    long k2 = recv(sv[1], b, sizeof b, MSG_DONTWAIT);
    printf(" delivered: %s %s then %s\n", ans(k), ans(k2), ans(recv(sv[1], b, sizeof b, MSG_DONTWAIT)));

    /* never received, then the receiver closed, the sender still open */
    (void)!pipe(pp);
    r = send_fds(sv[0], "x", 1, &pp[1], 1, 0);
    close(pp[1]);
    int ea = eof_now(pp[0]);
    close(sv[1]);
    int ec = eof_now(pp[0]);
    close(sv[0]);
    printf("t: %s rights never received: send %s eof %d receiver closed %d both closed %d\n", T, ans(r), ea, ec,
           eof_now(pp[0]));
    close(pp[0]);

    /* never received, then the sender closed first */
    pair(type, sv);
    (void)!pipe(pp);
    r = send_fds(sv[0], "x", 1, &pp[1], 1, 0);
    close(pp[1]);
    close(sv[0]);
    ea = eof_now(pp[0]);
    k = recv_fds(sv[1], b, sizeof b, fds, 4, &n, &mf, MSG_DONTWAIT);
    printf("t: %s rights after the sender closed: eof %d recv %s fds=%d", T, ea, ans(k), n);
    if (n == 1)
        close(fds[0]);
    printf(" eof %d\n", eof_now(pp[0]));
    close(sv[1]);
    close(pp[0]);

    /* across threads */
    pair(type, sv);
    (void)!pipe(pp);
    pthread_t th;
    long res = 0;
    rcv_sock = sv[1];
    pthread_create(&th, 0, recv_thread, &res);
    pause_ms(100);
    r = send_fds(sv[0], "t", 1, &pp[1], 1, 0);
    pthread_join(th, 0);
    k = read(pp[0], b, sizeof b);
    printf("t: %s rights to a thread: send %s it got %ld read %s \"%s\"\n", T, ans(r), res, ans(k), txt(b, k));
    close(pp[0]);
    close(pp[1]);

    /* across fork: the child receives, writes through it, exits */
    (void)!pipe(pp);
    pid_t pid = fork();
    if (pid == 0) {
        close(pp[0]);
        close(pp[1]);
        close(sv[0]);
        k = recv_fds(sv[1], b, sizeof b, fds, 4, &n, &mf, 0);
        w = n == 1 ? write(fds[0], "child", 5) : -1;
        _exit(k == 1 && n == 1 && w == 5 ? 7 : 1);
    }
    r = send_fds(sv[0], "f", 1, &pp[1], 1, 0);
    close(pp[1]);
    int st = 0;
    waitpid(pid, &st, 0);
    k = read(pp[0], b, sizeof b);
    printf("t: %s rights to a child: send %s child %d read %s \"%s\" eof %d\n", T, ans(r),
           WIFEXITED(st) ? WEXITSTATUS(st) : -1, ans(k), txt(b, k), eof_now(pp[0]));
    close(pp[0]);
    close(sv[0]);
    close(sv[1]);
}

/* As many as a message takes, and one more. */
static void t_many(void)
{
    int sv[2], pp[2], n, mf;
    static int snd[256], got[256];
    char b[8];
    pair(SOCK_STREAM, sv);
    (void)!pipe(pp);
    for (int i = 0; i < 256; i++)
        snd[i] = pp[1];
    long r254 = send_fds(sv[0], "m", 1, snd, 254, 0);
    long r = send_fds(sv[0], "m", 1, snd, 253, 0);
    long k = recv_fds(sv[1], b, sizeof b, got, 256, &n, &mf, 0);
    int ok = n == 253;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i && j < 3; j++)
            if (got[i] == got[j] || got[i] <= 2)
                ok = 0;
    long w = n > 0 ? write(got[n - 1], "z", 1) : -1;
    printf("t: many 254: %s 253: send %s recv %s fds=%d flags=%x all new=%d last works=%d\n",
           ans(r254), ans(r), ans(k), n, mf, ok, w == 1);
    close(pp[1]);
    for (int i = 0; i < n; i++)
        close(got[i]);
    (void)!read(pp[0], b, 1);
    printf("t: many closed: eof %d\n", eof_now(pp[0]));
    close(pp[0]);
    close(sv[0]);
    close(sv[1]);
}

/* A stream's rights and its bytes: where the descriptors arrive. */
static void t_stream_rights(void)
{
    int sv[2], pa[2], pb[2], fds[8], n, mf;
    char b[64];
    pair(SOCK_STREAM, sv);
    (void)!pipe(pa);
    (void)!pipe(pb);
    (void)!write(sv[0], "plain", 5);
    send_fds(sv[0], "AA", 2, &pa[1], 1, 0);
    send_fds(sv[0], "BB", 2, &pb[1], 1, 0);
    (void)!write(sv[0], "tail", 4);
    long k = recv_fds(sv[1], b, 3, fds, 4, &n, &mf, 0);
    printf("t: stream rights order: 3 of plain: %s \"%s\" fds=%d;", ans(k), txt(b, k), n);
    k = recv_fds(sv[1], b, sizeof b, fds, 4, &n, &mf, 0);
    printf(" all: %s \"%s\" fds=%d;", ans(k), txt(b, k), n);
    for (int i = 0; i < n; i++)
        close(fds[i]);
    k = recv_fds(sv[1], b, 1, fds, 4, &n, &mf, 0);
    printf(" 1: %s \"%s\" fds=%d;", ans(k), txt(b, k), n);
    for (int i = 0; i < n; i++)
        close(fds[i]);
    k = recv_fds(sv[1], b, sizeof b, fds, 4, &n, &mf, 0);
    printf(" all: %s \"%s\" fds=%d;", ans(k), txt(b, k), n);
    for (int i = 0; i < n; i++)
        close(fds[i]);
    k = recv_fds(sv[1], b, sizeof b, fds, 4, &n, &mf, MSG_DONTWAIT);
    printf(" all: %s \"%s\" fds=%d\n", ans(k), txt(b, k), n);
    close(pa[1]);
    close(pb[1]);
    printf("t: stream rights order: eof %d %d\n", eof_now(pa[0]), eof_now(pb[0]));
    long z = send_fds(sv[0], "", 0, &pa[0], 1, 0);
    printf("t: stream rights with no byte: send %s recv %s\n", ans(z), ans(recv(sv[1], b, sizeof b, MSG_DONTWAIT)));
    close(pa[0]);
    close(pb[0]);
    close(sv[0]);
    close(sv[1]);
}

/* Where this kernel differs on purpose (syscall/ABI.md): a line says
 * whether the kernel answers as it documents. */
static void t_differs(void)
{
    int sv[2], other[2], fds[4], n, mf;
    char b[8];
    pair(SOCK_STREAM, sv);
    pair(SOCK_STREAM, other);
    long r = send_fds(sv[0], "s", 1, &other[0], 1, 0);
    int as = ours ? r == -ETOOMANYREFS : r == 1;
    long k = recv_fds(sv[1], b, sizeof b, fds, 4, &n, &mf, MSG_DONTWAIT);
    as = as && (ours ? k == -EAGAIN : (k == 1 && n == 1));
    if (!ours && n == 1)
        close(fds[0]);
    printf("t: a socket as SCM_RIGHTS payload is as documented: %d\n", as);
    (void)!write(sv[0], "pk", 2);
    k = recv(sv[1], b, sizeof b, MSG_PEEK);
    long k3 = recv(sv[1], b, sizeof b, MSG_DONTWAIT);
    printf("t: MSG_PEEK is as documented: %d\n", (ours ? k == -EOPNOTSUPP : k == 2) && k3 == 2);
    close(sv[0]);
    close(sv[1]);
    close(other[0]);
    close(other[1]);
}

static int queued(int fd)
{
    int n = -1;
    return ioctl(fd, FIONREAD, &n) < 0 ? -errno : n;
}

static void t_queued(int type)
{
    int fd = socket(AF_UNIX, type, 0);
    int fresh = queued(fd);
    close(fd);
    int sv[2];
    if (socketpair(AF_UNIX, type, 0, sv))
        return;
    char buf[16];
    int empty = queued(sv[1]);
    write(sv[0], "abc", 3);
    write(sv[0], "defgh", 5);
    int both = queued(sv[1]);
    read(sv[1], buf, 1);
    close(sv[0]);
    int closed = queued(sv[1]);
    read(sv[1], buf, sizeof buf);
    printf("t: FIONREAD unix %s fresh %d empty %d both %d closed %d drained %d\n",
           tname(type), fresh, empty, both, closed, queued(sv[1]));
    close(sv[1]);
}

static void all(void)
{
    t_queued(SOCK_STREAM);
    t_queued(SOCK_DGRAM);
    t_queued(SOCK_SEQPACKET);
    t_make();
    t_stream();
    t_records(SOCK_SEQPACKET);
    t_records(SOCK_DGRAM);
    t_epoll();
    t_rights(SOCK_STREAM);
    t_rights(SOCK_SEQPACKET);
    t_rights(SOCK_DGRAM);
    t_many();
    t_stream_rights();
    t_differs();
}

int main(void)
{
    struct utsname u;
    setvbuf(stdout, 0, _IOLBF, 0);
    uname(&u);
    ours = strcmp(u.sysname, "Linux") != 0;
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_pipe;
    sigaction(SIGPIPE, &sa, 0);
    frames_fd = open("/dev/null", O_RDONLY);
    /* Once through with the lines discarded, so every cache the first
     * use fills (slabs, the descriptor table's growth, a child's and
     * a thread's stacks) is full before the frames are counted. */
    {
        fflush(stdout);
        int keep = dup(1), nul = open("/dev/null", O_WRONLY);
        dup2(nul, 1);
        all();
        fflush(stdout);
        dup2(keep, 1);
        close(keep);
        close(nul);
    }
    struct held before = frames_held();
    all();
    struct held after = frames_held();
    int back = before.pipe == after.pipe && after.slab <= before.slab + 1;
    if (!back)
        printf("m: slab %lu, pipes %lu before; %lu, %lu after\n", before.slab, before.pipe, after.slab, after.pipe);
    printf("t: frames back: %d\n", back);
    printf("t: done\n");
    for (;;)
        pause();
}
