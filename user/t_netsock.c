/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of the kernel's socket layer with no network daemon
 * (PLAN.md, n2b; files/sock*; doc/netsock.md; test/boot/run.sh,
 * "init=/bin/t_netsock"). This program is init. It opens /dev/netsock
 * and plays the daemon from a script, a peer that never touches a
 * network; a forked child is the client and makes the calls busybox
 * wget makes (socket, a blocking connect, writev, read, fcntl, close)
 * and the ones beside them. Several rounds, each a new open:
 *
 *   good    the peer accepts a connect, takes a request, sends a page
 *           in pieces and closes; another connect is refused.
 *   bad     the daemon misbehaves: a reply with a wrong unique, short
 *           and long answers, counts out of range, notifications that
 *           are malformed, stale, or for sockets that do not exist.
 *           Each is an error to the daemon's write or EIO to the
 *           client; none stops the kernel.
 *   silent  the daemon answers nothing more and exits with a client
 *           asleep in read and another in connect.
 *   timed   no readiness after EINPROGRESS or after a short send.
 *           The client checks expiry and the partial count.
 *
 *   server  listener readiness, stale IN, accept, interrupts and shutdown.
 *   lost    disconnect with an ACCEPT request outstanding.
 *   old     a minor 1 daemon never sees either new opcode.
 *
 * The rounds run twice; the second time nothing is printed, and the
 * kernel's frames and init's descriptors are compared with their
 * counts before it. The reference kernel has no /dev/netsock.
 * With /bin/netd in the image (doc/netd.md), run a loopback TCP
 * differential test instead, against Linux and the real daemon. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <net/if.h>
#include <sys/utsname.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <netinet/in.h>
#include <time.h>
#include <unistd.h>
#include "../files/netsock.h"

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: this kernel's count */
#define MEM_FRAMES_WORDS 19

static int round_failed;
static int quiet;                       /* the second pass: no lines */

static void say(const char *fmt, ...)
{
    char line[1024];
    va_list ap;
    if (quiet)
        return;
    va_start(ap, fmt);
    int n = vsnprintf(line, sizeof line, fmt, ap);
    va_end(ap);
    if (n >= (int)sizeof line)
        n = sizeof line - 1;
    (void)!write(1, line, n);           /* one write a line: the client's and the daemon's do not mix */
}

static const char *er(long r) { return r < 0 ? strerror(errno) : "ok"; }
static void nap(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, 0);
}

/* --- The daemon --------------------------------------------------------- */

enum { GOOD, BAD, SILENT, TIMED, SERVER, LOST, OLD };
#define TICK 20                         /* ms: the daemon's clock */

struct dsock {
    uint64_t id, seq;
    int idx, open, conn;
    int connect_at, close_at, data_at;  /* ticks; 0 for none */
    char rx[256];
    int rxlen, rxoff, eof, stale_once;
    uint32_t mask;
    unsigned long sent, sum;
    int sends, recvs, bad;
    struct timeval sndtimeo;
};
static struct dsock ds[8];
static int nds, dfd, mode, now;
static int n_init, n_socket, n_close, n_connect, n_gso, n_send, n_recv, n_other;
static uint64_t held_unique;            /* SILENT: a CONNECT never answered */
static char wres[900];                  /* the answers to the daemon's bad writes, in order */

static void note(const char *what, long r)
{
    char one[64];
    snprintf(one, sizeof one, " %s %s;", what, r < 0 ? strerror(errno) : "taken");
    strncat(wres, one, sizeof wres - strlen(wres) - 1);
}

static long msg(uint64_t unique, int32_t error, const void *body, size_t n)
{
    struct netsock_out_header h = { .len = (uint32_t)(sizeof h + n), .error = error, .unique = unique };
    struct iovec v[2] = { { &h, sizeof h }, { (void *)body, n } };
    return writev(dfd, v, 2);
}

static long ready(struct dsock *s, uint32_t mask)
{
    struct netsock_notify_ready a = { .sock = s->id, .seq = ++s->seq, .mask = mask };
    s->mask = mask;
    return msg(0, NETSOCK_NOTIFY_READY, &a, sizeof a);
}

static long ready_raw(uint64_t id, uint64_t seq, uint32_t mask, size_t len)
{
    struct netsock_notify_ready a = { .sock = id, .seq = seq, .mask = mask };
    return msg(0, NETSOCK_NOTIFY_READY, &a, len);
}

static struct dsock *find(uint64_t id)
{
    for (int i = 0; i < nds; i++)
        if (ds[i].open && ds[i].id == id)
            return &ds[i];
    return 0;
}

static const char page[] = "HTTP/1.0 200 OK\r\nContent-Length: 24\r\n\r\nhello from the stand-in\n";

static struct sockaddr_in peer(void);

/* Backlog selects the script. 1 leaves the queue empty, 2 advertises
 * a stale IN then queues a connection on a tick, 3 queues at once. */
static void server_request(struct dsock *s, const struct netsock_in_header *h, const uint8_t *arg, size_t n)
{
    int err = EINVAL;
    if (h->opcode == NETSOCK_BIND && n == sizeof(struct netsock_bind_in)) {
        err = 0;
    } else if (h->opcode == NETSOCK_LISTEN && n == sizeof(struct netsock_listen_in)) {
        struct netsock_listen_in a;
        memcpy(&a, arg, n);
        s->eof = 0;
        s->stale_once = a.backlog == 2;
        ready(s, a.backlog >= 2 ? POLLIN : 0);
        err = 0;
    } else if (h->opcode == NETSOCK_ACCEPT && n == sizeof(struct netsock_accept_in)) {
        struct netsock_accept_in a;
        memcpy(&a, arg, n);
        if (mode == LOST) {
            held_unique = h->unique;
            return;
        }
        if (!s->eof && a.sock && !find(a.sock) && nds < 8) {
            ready(s, 0);
            if (s->stale_once) {
                s->stale_once = 0;
                s->data_at = now + 2;
                err = EAGAIN;
            } else {
                struct dsock *child = &ds[nds++];
                *child = (struct dsock){ .id = a.sock, .open = 1, .conn = 1, .seq = 1 };
                struct netsock_accept_out o = { .addrlen = 16, .mask = POLLOUT };
                struct sockaddr_in p = peer();
                memcpy(o.addr, &p, sizeof p);
                if (nds == 4)
                    ready(child, POLLIN | POLLOUT);    /* overtakes sequence one */
                msg(h->unique, 0, &o, sizeof o);
                return;
            }
        }
    } else if (h->opcode == NETSOCK_SHUTDOWN && n == sizeof(struct netsock_shutdown_in)) {
        struct netsock_shutdown_in a;
        memcpy(&a, arg, n);
        if (a.how != SHUT_WR) {
            s->eof = 1;
            ready(s, s->conn ? POLLIN | POLLOUT | 0x2000 : POLLOUT | POLLHUP);
        }
        err = 0;
    } else {
        n_other++;
    }
    msg(h->unique, -err, 0, 0);
}

static void on_request(const struct netsock_in_header *h, const uint8_t *arg, size_t alen)
{
    struct dsock *s = find(h->sock);
    switch (h->opcode) {
    case NETSOCK_INIT: {
        struct netsock_init_in a;
        memcpy(&a, arg, sizeof a);
        n_init++;
        if (mode == BAD) {              /* another major first, then the right one, then a second */
            struct netsock_notify_init w = { .major = 2 }, ok = { .major = 1 };
            note("init major 2", msg(0, NETSOCK_NOTIFY_INIT, &w, sizeof w));
            note("init", msg(0, NETSOCK_NOTIFY_INIT, &ok, sizeof ok));
            note("init again", msg(0, NETSOCK_NOTIFY_INIT, &ok, sizeof ok));
            note("notify code 9", msg(0, 9, &ok, sizeof ok));
        } else {
            struct netsock_notify_init ok = { .major = a.major, .minor = mode == TIMED ? NETSOCK_OPTIONS_MINOR :
                mode == OLD ? 1 : mode >= SERVER ? 2 : 0 };
            msg(0, NETSOCK_NOTIFY_INIT, &ok, sizeof ok);
            if (mode == OLD) {
                ok.minor = 2;
                if (msg(0, NETSOCK_NOTIFY_INIT, &ok, sizeof ok) != -1 || errno != EINVAL)
                    round_failed = 1;
            }
        }
        if (mode == GOOD)
            say("d: netsock INIT: len %u, version %u.%u, max_send %u, max_recv %u, sock %lu, unique %s\n",
                h->len, a.major, a.minor, a.max_send, a.max_recv, (unsigned long)h->sock,
                h->unique != 0 ? "set" : "0");
        return;
    }
    case NETSOCK_SOCKET:
        n_socket++;
        if (nds == 8) {
            msg(h->unique, -ENOBUFS, 0, 0);
            return;
        }
        s = &ds[nds];
        memset(s, 0, sizeof *s);
        s->id = h->sock; s->idx = nds++; s->open = 1;
        msg(h->unique, 0, 0, 0);
        return;
    case NETSOCK_CLOSE:
        n_close++;
        if (s != 0)
            s->open = 0;
        return;
    }
    if (s == 0) {
        n_other++;
        msg(h->unique, -EBADF, 0, 0);
        return;
    }
    if (mode >= SERVER) {
        server_request(s, h, arg, alen);
        return;
    }
    if (mode == TIMED) {
        /* The first socket never finishes connecting. The second
         * connects but runs out of room after exactly one byte. */
        if (h->opcode == NETSOCK_SETSOCKOPT && alen == sizeof(struct netsock_setsockopt_in)) {
            struct netsock_setsockopt_in a;
            memcpy(&a, arg, sizeof a);
            if (a.name != SO_SNDTIMEO || a.level != SOL_SOCKET || a.len != sizeof s->sndtimeo) {
                msg(h->unique, -EINVAL, NULL, 0);
                return;
            }
            memcpy(&s->sndtimeo, a.val, a.len);
            msg(h->unique, 0, NULL, 0);
        } else if (h->opcode == NETSOCK_GETSOCKOPT) {
            n_gso++;
            msg(h->unique, 0, &s->sndtimeo, sizeof s->sndtimeo);
        } else if (h->opcode == NETSOCK_CONNECT) {
            n_connect++;
            if (s->idx)
                ready(s, POLLOUT);
            msg(h->unique, s->idx ? 0 : -EINPROGRESS, NULL, 0);
        } else if (h->opcode == NETSOCK_SEND) {
            n_send++;
            struct netsock_send_out o = { .count = 1 };
            ready(s, 0);
            msg(h->unique, 0, &o, sizeof o);
        } else {
            msg(h->unique, -ENOSYS, NULL, 0);
        }
        return;
    }
    switch (h->opcode) {
    case NETSOCK_CONNECT:
        n_connect++;
        if (mode == SILENT && s->idx == 1) {        /* held for good */
            held_unique = h->unique;
            return;
        }
        if (mode == BAD && s->idx == 0) {
            note("unique + 1000448", msg(h->unique + 977 * 1024, 0, 0, 0));
            note("unique + 64", msg(h->unique + 64, 0, 0, 0));
            note("error -5000", msg(h->unique, -5000, 0, 0));
            note("len 99", ({ struct netsock_out_header b = { 99, 0, h->unique }; write(dfd, &b, sizeof b); }));
            note("eight bytes", write(dfd, h, 8));
        }
        if ((mode == BAD && s->idx == 1) || mode == SILENT) {   /* connected at once */
            s->conn = 1;
            ready(s, POLLOUT);
            msg(h->unique, 0, 0, 0);
            if (mode == BAD)
                note("the reply twice", msg(h->unique, 0, 0, 0));
            return;
        }
        s->connect_at = now + 2;
        s->conn = 1;
        msg(h->unique, -EINPROGRESS, 0, 0);
        return;
    case NETSOCK_GETSOCKOPT: {
        int32_t e = mode == GOOD && s->idx == 2 ? ECONNREFUSED : 0;
        n_gso++;
        if (mode == BAD)
            msg(h->unique, 0, &e, 2);               /* two bytes of the four */
        else
            msg(h->unique, 0, &e, sizeof e);
        return;
    }
    case NETSOCK_SEND: {
        struct netsock_send_out o = { 0, 0 };
        size_t k = alen - sizeof(struct netsock_send_in);
        n_send++;
        s->sends++;
        if (mode == BAD) {
            if (s->sends == 1) { o.count = 0; msg(h->unique, 0, &o, sizeof o); }
            else if (s->sends == 2) { o.count = (uint32_t)k + 1; msg(h->unique, 0, &o, sizeof o); }
            else if (s->sends == 3) msg(h->unique, 0, &o, 4);
            else { o.count = (uint32_t)k; note("an error with a body", msg(h->unique, -EIO, &o, sizeof o)); }
            return;
        }
        if (k > 1500 && s->sends == 2)
            k = 1000;                               /* a short count, once */
        if (s->sends == 4 && k > 1) {               /* no room now: EAGAIN, OUT cleared, then set */
            ready(s, s->mask & ~POLLOUT);
            msg(h->unique, -EAGAIN, 0, 0);
            s->data_at = now + 2;
            return;
        }
        for (size_t i = 0; i < k; i++)
            s->sum += arg[sizeof(struct netsock_send_in) + i];
        s->sent += k;
        o.count = (uint32_t)k;
        if (s->sends == 1) {                        /* the request: the page comes two ticks later */
            memcpy(s->rx, page, sizeof page - 1);
            s->rxlen = sizeof page - 1;
            s->data_at = now + 2;
        }
        msg(h->unique, 0, &o, sizeof o);
        return;
    }
    case NETSOCK_RECV: {
        struct netsock_recv_in a;
        memcpy(&a, arg, sizeof a);
        n_recv++;
        if (!s->conn) {
            msg(h->unique, -ENOTCONN, 0, 0);
            return;
        }
        s->recvs++;
        if (mode == BAD) {
            if (s->recvs == 1) {                    /* one byte more than asked */
                char big[4096];
                memset(big, 'x', sizeof big);
                note("a reply longer than asked", msg(h->unique, 0, big, a.max + 1));
            } else {
                msg(h->unique, 0, "abc", 3);
            }
            return;
        }
        if (s->rxoff == s->rxlen) {
            if (s->eof) {
                msg(h->unique, 0, 0, 0);
            } else {                                /* a stale IN: the reply first, the word after */
                msg(h->unique, -EAGAIN, 0, 0);
                if (s->mask & POLLIN)
                    ready(s, s->mask & ~POLLIN);
            }
            return;
        }
        size_t k = s->rxlen - s->rxoff;
        if (k > 20)
            k = 20;                                 /* the page in pieces */
        if (k > a.max)
            k = a.max;
        msg(h->unique, 0, s->rx + s->rxoff, k);
        s->rxoff += k;
        if (s->rxoff == s->rxlen && s->close_at == 0)
            s->close_at = now + 3;                  /* IN stays set: stale until the close */
        return;
    }
    case NETSOCK_SHUTDOWN:
        msg(h->unique, 0, 0, 0);
        return;
    default:
        n_other++;
        msg(h->unique, -ENOSYS, 0, 0);
    }
}

static void on_tick(void)
{
    for (int i = 0; i < nds; i++) {
        struct dsock *s = &ds[i];
        if (!s->open)
            continue;
        if (s->connect_at != 0 && now >= s->connect_at) {
            s->connect_at = 0;
            if (mode == GOOD && s->idx == 0)
                s->seq = 4;                         /* the next is 5 */
            if (mode == GOOD && s->idx == 2)
                ready(s, POLLIN | POLLOUT | POLLERR | POLLHUP);
            else
                ready(s, POLLOUT);
            if (mode == GOOD && s->idx == 0) {      /* a late one and a second copy: both ignored */
                note("stale", ready_raw(s->id, 3, POLLIN | POLLHUP, 24));
                note("the same again", ready_raw(s->id, s->seq, POLLIN | POLLERR, 24));
            }
        }
        if (s->data_at != 0 && now >= s->data_at) {
            s->data_at = 0;
            ready(s, mode == SERVER ? POLLIN : POLLIN | POLLOUT);
        }
        if (s->close_at != 0 && now >= s->close_at) {
            s->close_at = 0;
            s->eof = 1;
            ready(s, POLLIN | POLLOUT | 0x2000);
        }
    }
}

static void bad_notifications(void)
{
    struct dsock *s = &ds[1];
    note("for id 12345", ready_raw(12345, 1, POLLIN, 24));
    note("for id 5", ready_raw(5, 1, POLLIN, 24));
    note("for a closed socket", ready_raw(ds[0].id, 9, POLLIN, 24));
    note("mask 2", ready_raw(s->id, 50, 2, 24));
    note("seq 0", ready_raw(s->id, 0, POLLIN, 24));
    note("seq 2^47", ready_raw(s->id, 1ull << 47, POLLIN, 24));
    note("20 bytes", ready_raw(s->id, 50, POLLIN, 20));
    note("seq 40", ready_raw(s->id, 40, POLLIN | POLLOUT, 24));
    note("seq 39 after it", ready_raw(s->id, 39, 0, 24));
    s->seq = 40;
}

/* One round: the daemon until the client has exited (GOOD, BAD) or
 * for a fixed time (SILENT); the descriptor closed at the end. */
static void client(void);
static void round_(int m)
{
    static const char *const name[] = { "good", "bad", "silent", "timed", "server", "lost", "old" };
    uint8_t buf[8192];
    int st = 0, did_bad = 0, end_at = 0;
    mode = m; now = 0; nds = 0; wres[0] = 0; held_unique = 0;
    n_init = n_socket = n_close = n_connect = n_gso = n_send = n_recv = n_other = 0;
    dfd = open("/dev/netsock", O_RDWR);
    if (dfd < 0) {
        round_failed = 1;
        say("d: netsock open: %s\n", strerror(errno));
        return;
    }
    if (m == GOOD) {
        struct stat sb;
        int own = socket(AF_INET, SOCK_STREAM, 0), eo = errno;
        long small = read(dfd, buf, 8191);
        int es = errno;
        fstat(dfd, &sb);
        say("d: netsock open: ok, chr %d, rdev %u:%u; a small read: %ld %s; the daemon's own socket: %d %s\n",
            S_ISCHR(sb.st_mode), (unsigned)(sb.st_rdev >> 8), (unsigned)(sb.st_rdev & 0xff), small, strerror(es),
            own, strerror(eo));
    }
    pid_t c = fork();
    if (c == 0) {
        close(dfd);
        client();
        _exit(0);
    }
    for (;;) {
        struct pollfd p = { .fd = dfd, .events = POLLIN };
        if (poll(&p, 1, TICK) > 0) {
            long n = read(dfd, buf, sizeof buf);
            struct netsock_in_header h;
            if (n >= (long)sizeof h) {
                memcpy(&h, buf, sizeof h);
                on_request(&h, buf + sizeof h, n - sizeof h);
            }
        } else {
            now++;
            on_tick();
        }
        if (m == BAD && !did_bad && nds == 2 && ds[1].mask != 0 && !ds[0].open) {
            did_bad = 1;
            bad_notifications();
        }
        if (m == LOST && (held_unique || waitpid(c, &st, WNOHANG) == c))
            break;
        if (m == SILENT) {
            if (end_at == 0 && held_unique != 0)
                end_at = now + 10;                  /* both clients are asleep by then */
            if (end_at != 0 && now >= end_at)
                break;
        } else if (waitpid(c, &st, WNOHANG) == c) {
            break;
        }
    }
    if (m != SILENT && m != LOST) {                              /* the client's closes, queued before its exit */
        int idle = 0;
        while (idle < 3) {
            struct pollfd p = { .fd = dfd, .events = POLLIN };
            if (poll(&p, 1, TICK) > 0) {
                long n = read(dfd, buf, sizeof buf);
                struct netsock_in_header h;
                if (n >= (long)sizeof h) {
                    memcpy(&h, buf, sizeof h);
                    on_request(&h, buf + sizeof h, n - sizeof h);
                }
            } else {
                idle++;
            }
        }
    }
    close(dfd);
    if (m == SILENT || (m == LOST && held_unique))
        waitpid(c, &st, 0);
    say("d: netsock %s: INIT %d, SOCKET %d, CONNECT %d, GETSOCKOPT %d, SEND %d, RECV %d, CLOSE %d, other %d;"
        " client exit %d\n", name[m], n_init, n_socket, n_connect, n_gso, n_send, n_recv, n_close, n_other,
        WIFEXITED(st) ? WEXITSTATUS(st) : -1);
    if ((m >= TIMED && (!WIFEXITED(st) || WEXITSTATUS(st) != 0)) ||
        (m == SERVER && (n_close != nds || n_other || nds != 5)) ||
        (m == LOST && !held_unique) || (m == OLD && n_other))
        round_failed = 1;
    if (m == GOOD)
        say("d: netsock good: the peer got %lu bytes, sum %lu;%s\n", ds[0].sent, ds[0].sum, wres);
    if (m == BAD) {
        char *half = strstr(wres, " for id 12345");
        if (half != 0)
            *half = 0;
        say("d: netsock bad writes:%s\n", wres);
        say("d: netsock bad notifications: for id 12345%s\n", half != 0 ? half + 13 : " none");
    }
}

/* --- The client --------------------------------------------------------- */

static struct sockaddr_in peer(void)
{
    struct sockaddr_in a = { .sin_family = AF_INET, .sin_port = htons(8080) };
    a.sin_addr.s_addr = htonl(0x0a000202);          /* 10.0.2.2 */
    return a;
}

static int events(int fd)
{
    struct pollfd p = { .fd = fd, .events = POLLIN | POLLOUT | 0x2000 };
    poll(&p, 1, 0);
    return p.revents;
}

/* A socket once the daemon has answered INIT. */
static int sock_when_ready(void)
{
    for (int i = 0; i < 500; i++) {
        int s = socket(AF_INET, SOCK_STREAM, 0);
        if (s >= 0 || errno != EAFNOSUPPORT)
            return s;
        nap(10);
    }
    return -1;
}

static void client_good(void)
{
    struct sockaddr_in a = peer();
    struct stat sb;
    char buf[4096];
    int s = sock_when_ready();
    fstat(s, &sb);
    say("t: netsock socket: %s, S_IFSOCK %d, mode %o, events %#x\n", er(s), S_ISSOCK(sb.st_mode),
        (unsigned)sb.st_mode & 0777, events(s));
    int f6 = socket(AF_INET6, SOCK_STREAM, 0), e6 = errno;
    int fn = socket(AF_NETLINK, SOCK_RAW, 0), en = errno;
    /* AF_UNIX left this line with n2f.2: it is served in the kernel,
     * and user/t_unixname.c is its judge. */
    say("t: netsock families: AF_INET6 %d %s; AF_NETLINK %d %s\n", f6, strerror(e6), fn, strerror(en));
    int fd = socket(AF_INET, SOCK_DGRAM, 0), ed = errno;
    int fr = socket(AF_INET, SOCK_RAW, 1), err_ = errno;
    int fm = socket(AF_INET, SOCK_STREAM, 262), em = errno;
    int fb = socket(AF_INET, SOCK_STREAM | 0x10, 0), eb = errno;
    say("t: netsock types: SOCK_DGRAM %d %s; SOCK_RAW %d %s; IPPROTO_MPTCP %d %s; a flag unknown %d %s\n", fd,
        strerror(ed), fr, strerror(err_), fm, strerror(em), fb, strerror(eb));
    int c1 = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, IPPROTO_TCP);
    say("t: netsock SOCK_CLOEXEC|SOCK_NONBLOCK: %s, FD_CLOEXEC %d, O_NONBLOCK %d\n", er(c1),
        fcntl(c1, F_GETFD) & FD_CLOEXEC, (fcntl(c1, F_GETFL) & O_NONBLOCK) != 0);
    long r0 = read(s, buf, 10);
    int e0 = errno;
    long w0 = write(s, buf, 0);
    say("t: netsock read before connect: %ld %s; a write of nothing: %ld\n", r0, strerror(e0), w0);
    int bad = connect(s, (struct sockaddr *)&a, 8), e1 = errno;
    int badp = connect(s, (struct sockaddr *)8, sizeof a), e2 = errno;
    int notsock = connect(1, (struct sockaddr *)&a, sizeof a), e3 = errno;
    say("t: netsock connect refusals: short %d %s; a bad pointer %d %s; not a socket %d %s\n", bad, strerror(e1),
        badp, strerror(e2), notsock, strerror(e3));

    int r = connect(s, (struct sockaddr *)&a, sizeof a);
    say("t: netsock blocking connect: %d %s, events %#x\n", r, er(r), events(s));
    nap(100);
    say("t: netsock after a stale and a repeated notification: events %#x\n", events(s));
    static const char req[] = "GET /index.txt HTTP/1.0\r\nHost: 10.0.2.2\r\n\r\n";
    struct iovec v[2] = { { (void *)req, sizeof req - 1 }, { buf, 0 } };
    long w = writev(s, v, 2);
    say("t: netsock writev: %ld of %zu\n", w, sizeof req - 1);
    int fl = fcntl(s, F_GETFL);
    long total = 0, reads = 0, n;
    unsigned long sum = 0;
    while ((n = read(s, buf, sizeof buf)) > 0) {    /* blocking: the first sleeps for the page */
        for (long i = 0; i < n; i++)
            sum += (unsigned char)buf[i];
        total += n;
        reads++;
    }
    unsigned long want = 0;
    for (unsigned long i = 0; i < sizeof page - 1; i++)
        want += (unsigned char)page[i];
    say("t: netsock read to the end: %ld bytes in %s read, sum %s, then %ld %s; events %#x\n", total,
        reads > 1 ? "more than one" : "one", sum == want ? "right" : "wrong", n, er(n), events(s));
    fcntl(s, F_SETFL, fl | O_NONBLOCK);
    n = read(s, buf, sizeof buf);
    say("t: netsock O_NONBLOCK by fcntl: flags %#x to %#x, read at the end %ld\n", fl & O_ACCMODE,
        fcntl(s, F_GETFL) & (O_NONBLOCK | O_ACCMODE), n);
    fcntl(s, F_SETFL, fl);

    static char big[5000];
    unsigned long bsum = 0;
    for (unsigned long i = 0; i < sizeof big; i++) {
        big[i] = (char)(i * 7 + 1);
        bsum += (unsigned char)big[i];
    }
    w = write(s, big, sizeof big);
    say("t: netsock write of 5000 across a short count and an EAGAIN: %ld, sum sent %lu\n", w,
        bsum + ({ unsigned long q = 0; for (unsigned long i = 0; i < sizeof req - 1; i++) q += (unsigned char)req[i]; q; }));

    int d = dup(s);
    int ep = epoll_create1(0);
    struct epoll_event ev = { .events = EPOLLIN | EPOLLOUT, .data.u32 = 7 }, got = { 0 };
    int ea = epoll_ctl(ep, EPOLL_CTL_ADD, d, &ev);
    int en2 = epoll_wait(ep, &got, 1, 0);
    int io = ioctl(s, TIOCGWINSZ, buf), eio = errno;
    long ls = (long)lseek(s, 0, SEEK_CUR);
    int els = errno;
    say("t: netsock dup %s; epoll add %d, wait %d, events %#x, data %u; ioctl %d %s; lseek %ld %s\n", er(d), ea,
        en2, got.events & (EPOLLIN | EPOLLOUT), got.data.u32, io, strerror(eio), ls, strerror(els));
    close(ep);

    int s2 = socket(AF_INET, SOCK_STREAM, 0);
    r = connect(s2, (struct sockaddr *)&a, sizeof a);
    say("t: netsock a refused connect: %d %s, events %#x\n", r, er(r), events(s2));
    int s3 = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK, 0);
    r = connect(s3, (struct sockaddr *)&a, sizeof a);
    int e4 = errno;
    struct pollfd p = { .fd = s3, .events = POLLOUT };
    int pr = poll(&p, 1, 2000);
    say("t: netsock non-blocking connect: %d %s; poll %d, revents %#x\n", r, strerror(e4), pr, p.revents);
    int busy = open("/dev/netsock", O_RDWR);
    say("t: netsock a second open: %d %s\n", busy, er(busy));
    int k0 = close(s), k1 = close(s2), k2 = close(s3), k3 = close(c1);
    long ra = read(s, buf, 1);
    int era = errno;
    say("t: netsock close: %d %d %d %d, then read %ld %s\n", k0, k1, k2, k3, ra, strerror(era));
    close(d);
}

static void client_bad(void)
{
    struct sockaddr_in a = peer();
    char buf[64];
    int s = sock_when_ready();
    int r = connect(s, (struct sockaddr *)&a, sizeof a);
    say("t: netsock bad: connect with a short SO_ERROR: %d %s\n", r, er(r));
    close(s);
    int s2 = socket(AF_INET, SOCK_STREAM, 0);
    r = connect(s2, (struct sockaddr *)&a, sizeof a);
    nap(200);                                       /* the daemon's bad notifications */
    say("t: netsock bad: connect answered at once: %d, events %#x\n", r, events(s2));
    long r1 = read(s2, buf, 10), e1 = errno;
    long r2 = read(s2, buf, 10);
    say("t: netsock bad: read of a reply too long: %ld %s; the next: %ld %.3s\n", r1, strerror(e1), r2,
        r2 == 3 ? buf : "?");
    long w1 = write(s2, "x", 1), we1 = errno;
    long w2 = write(s2, "xy", 2), we2 = errno;
    long w3 = write(s2, "xyz", 3), we3 = errno;
    long w4 = write(s2, "xyzw", 4), we4 = errno;
    say("t: netsock bad: write with count 0: %ld %s; count over: %ld %s; a short reply: %ld %s; an error with a"
        " body: %ld %s\n", w1, strerror(we1), w2, strerror(we2), w3, strerror(we3), w4, strerror(we4));
    close(s2);
}

static void client_silent(void)
{
    struct sockaddr_in a = peer();
    char buf[16];
    int s = sock_when_ready();
    int r = connect(s, (struct sockaddr *)&a, sizeof a);
    pid_t k = fork();
    if (k == 0) {                                   /* asleep in read on the socket's word, then killed */
        (void)!read(s, buf, sizeof buf);
        _exit(9);
    }
    nap(100);
    kill(k, SIGKILL);
    int st = 0;
    waitpid(k, &st, 0);
    say("t: netsock silent: connect %d; a reader killed in its sleep: signal %d\n", r,
        WIFSIGNALED(st) ? WTERMSIG(st) : -1);
    pid_t c2 = fork();
    if (c2 == 0) {                                  /* asleep in connect on a request never answered */
        int s2 = socket(AF_INET, SOCK_STREAM, 0);
        int r2 = connect(s2, (struct sockaddr *)&a, sizeof a), e2 = errno;
        nap(50);
        int kc = close(s2);
        say("t: netsock silent: the connect the daemon held: %d %s; close %d\n", r2, strerror(e2), kc);
        _exit(0);
    }
    long n = read(s, buf, sizeof buf);              /* asleep until the daemon is gone */
    int e = errno;
    waitpid(c2, &st, 0);
    long w = write(s, "x", 1);
    int ew = errno;
    int ev = events(s);
    int s3 = socket(AF_INET, SOCK_STREAM, 0), e3 = errno;
    int ks = close(s);
    say("t: netsock silent: read when the daemon exits: %ld %s; write %ld %s; events %#x; socket %d %s; close"
        " %d\n", n, strerror(e), w, strerror(ew), ev, s3, strerror(e3), ks);
}

static void caught(int sig) { (void)sig; }

#define CHECK(expr) do { if (!(expr)) { say("t: netsock server failed line %d errno %d\n", __LINE__, errno); _exit(1); } } while (0)

static void client_server(void)
{
    int l = sock_when_ready();
    CHECK(l >= 0);
    if (mode == OLD) {
        CHECK(listen(l, 1) == -1 && errno == EOPNOTSUPP);
        CHECK(accept(l, NULL, NULL) == -1 && errno == EOPNOTSUPP);
        close(l);
        return;
    }
    if (mode == LOST) {
        CHECK(listen(l, 3) == 0);
        CHECK(accept(l, NULL, NULL) == -1 && errno == ENOTCONN);
        CHECK(events(l) & POLLHUP);
        close(l);
        return;
    }
    CHECK(accept(l, NULL, NULL) == -1 && errno == EINVAL);
    int d = socket(AF_INET, SOCK_DGRAM, 0);
    CHECK(listen(d, 2) == -1 && errno == EOPNOTSUPP);
    CHECK(accept(d, NULL, NULL) == -1 && errno == EOPNOTSUPP);
    close(d);
    struct sockaddr_in a = peer(), got;
    socklen_t len = sizeof got;
    CHECK(bind(l, (struct sockaddr *)&a, sizeof a) == 0);
    CHECK(listen(l, 1) == 0 && events(l) == 0);
    int ep = epoll_create1(0);
    struct epoll_event ev = { .events = EPOLLIN };
    CHECK(epoll_ctl(ep, EPOLL_CTL_ADD, l, &ev) == 0);
    CHECK(fcntl(l, F_SETFL, O_NONBLOCK) == 0);
    CHECK(accept(l, NULL, NULL) == -1 && errno == EAGAIN);
    CHECK(listen(l, 2) == 0);
    CHECK(accept(l, NULL, NULL) == -1 && errno == EAGAIN);
    CHECK(epoll_wait(ep, &ev, 1, 2000) == 1 && ev.events == EPOLLIN);
    CHECK(events(l) == POLLIN);
    fd_set set;
    FD_ZERO(&set);
    FD_SET(l, &set);
    struct timeval tv = {0};
    CHECK(select(l + 1, &set, NULL, NULL, &tv) == 1 && FD_ISSET(l, &set));
    int c = accept(l, (struct sockaddr *)&got, &len);
    CHECK(c >= 0 && len == sizeof a && !memcmp(&a, &got, len));
    CHECK(!(fcntl(c, F_GETFL) & O_NONBLOCK) && fcntl(c, F_GETFD) == 0);
    CHECK(events(c) == POLLOUT && events(l) == 0 && epoll_wait(ep, &ev, 1, 0) == 0);
    CHECK(shutdown(c, SHUT_RD) == 0 && (events(c) & POLLIN));
    CHECK(shutdown(c, SHUT_WR) == 0 && shutdown(c, SHUT_RDWR) == 0);
    close(c);
    CHECK(fcntl(l, F_SETFL, 0) == 0);
    struct sigaction sa = { .sa_handler = caught };
    CHECK(sigaction(SIGUSR1, &sa, NULL) == 0);
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        nap(100);
        kill(getppid(), SIGUSR1);
        _exit(0);
    }
    CHECK(accept(l, NULL, NULL) == -1 && errno == EINTR);
    waitpid(pid, NULL, 0);
    CHECK(listen(l, 2) == 0);
    int c2 = accept4(l, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC);
    CHECK(c2 == c && (fcntl(c2, F_GETFL) & O_NONBLOCK) && fcntl(c2, F_GETFD) == FD_CLOEXEC);
    CHECK(events(c2) == (POLLIN | POLLOUT));
    close(c2);
    CHECK(listen(l, 3) == 0 && shutdown(l, SHUT_WR) == 0 && events(l) == POLLIN);
    CHECK(accept(l, (struct sockaddr *)1, &len) == -1 && errno == EFAULT);
    CHECK(dup(l) == c);
    close(c);
    CHECK(shutdown(l, SHUT_RD) == 0 && events(l) == (POLLOUT | POLLHUP));
    CHECK(accept(l, NULL, NULL) == -1 && errno == EINVAL);
    CHECK(listen(l, 1) == 0 && shutdown(l, SHUT_RDWR) == 0);
    CHECK(accept(l, NULL, NULL) == -1 && errno == EINVAL);
    CHECK(listen(l, 3) == 0 && events(l) == POLLIN);
    close(ep);
    close(l);
    say("t: netsock server ok\n");
}

static void client(void)
{
    signal(SIGPIPE, SIG_IGN);
    if (mode == GOOD)
        client_good();
    else if (mode == BAD)
        client_bad();
    else if (mode == SILENT)
        client_silent();
    else if (mode >= SERVER)
        client_server();
    else {
        struct sockaddr_in a = peer();
        struct timeval tv = { 0, 50000 };
        int s = sock_when_ready();
        int ok = setsockopt(s, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv) == 0;
        int pending = ok && connect(s, (struct sockaddr *)&a, sizeof a) == -1 && errno == EINPROGRESS;
        close(s);
        s = socket(AF_INET, SOCK_STREAM, 0);
        ok = setsockopt(s, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv) == 0 &&
             connect(s, (struct sockaddr *)&a, sizeof a) == 0;
        int partial = ok && write(s, "xy", 2) == 1;
        int blocked = ok && send(s, "x", 1, 0) == -1 && errno == EAGAIN;
        int writer = ok && write(s, "x", 1) == -1 && errno == EAGAIN;
        close(s);
        say("t: netsock timeout: connect %d partial %d send %d write %d\n", pending, partial, blocked, writer);
        if (!(pending && partial && blocked && writer))
            _exit(1);
    }
}

/* --- The count ---------------------------------------------------------- */

static unsigned long words[MEM_FRAMES_WORDS];      /* frames_free's last census */

/* The frames that are free or the slab's (frame.h's owner 2), at a
 * settled moment. The slab gives a page back when its last object
 * goes, so how many pages the same objects lie on depends on the
 * order they were made in, and the timed round's waits vary it: on
 * one kernel the slab held 48 to 52 pages here over 16 boots, did
 * not move in 1.5 s of idleness, and came out of the second rounds
 * one page up or one down in 1 boot of 5, no other owner's count
 * moving. The slab's own pages are compared apart, within the
 * four frames user/t_fusebad.c allows. */
static unsigned long frames_free(int fd)
{
    unsigned long a[MEM_FRAMES_WORDS], b[MEM_FRAMES_WORDS];
    memset(a, 0, sizeof a);
    ioctl(fd, MEM_GETFRAMES, a);
    for (int i = 0; i < 40; i++) {                  /* two reads 50 ms apart that agree */
        nap(50);
        memset(b, 0, sizeof b);
        ioctl(fd, MEM_GETFRAMES, b);
        if (b[0] == a[0])
            break;
        memcpy(a, b, sizeof a);
    }
    memcpy(words, b, sizeof words);
    return b[0] + b[2];
}

/* As in t_udp, bring up Linux lo or start netd on loopback alone. */
static void loopback_server(void)
{
    struct utsname u;
    CHECK(uname(&u) == 0);
    if (!strcmp(u.sysname, "Punix")) {
        pid_t pid = fork();
        CHECK(pid >= 0);
        if (!pid) {
            int fd = open("/dev/null", O_RDWR);
            dup2(fd, 0);
            dup2(fd, 1);
            dup2(fd, 2);
            char *argv[] = { "netd", "-config", "/dev/null", "-dev", "none",
                             "-nebula", "none", "-serve", "0", NULL };
            char *envp[] = { "GOMAXPROCS=2", NULL };
            execve("/bin/netd", argv, envp);
            _exit(127);
        }
    } else {
        int d = socket(AF_INET, SOCK_DGRAM, 0);
        struct ifreq r = { .ifr_name = "lo" };
        CHECK(ioctl(d, SIOCGIFFLAGS, &r) == 0);
        r.ifr_flags |= IFF_UP | IFF_RUNNING;
        CHECK(ioctl(d, SIOCSIFFLAGS, &r) == 0);
        close(d);
    }
    int l = sock_when_ready();
    CHECK(l >= 0);
    struct sockaddr_in a = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
    socklen_t n = sizeof a;
    CHECK(bind(l, (struct sockaddr *)&a, n) == 0 && listen(l, 4) == 0);
    CHECK(getsockname(l, (struct sockaddr *)&a, &n) == 0 && a.sin_port);
    CHECK(fcntl(l, F_SETFL, O_NONBLOCK) == 0);
    CHECK(accept(l, NULL, NULL) < 0 && errno == EAGAIN);
    CHECK(shutdown(l, SHUT_WR) == 0 && events(l) == 0);
    say("t: empty listener and SHUT_WR ok\n");
    for (int how = SHUT_RD; how <= SHUT_RDWR; how++) {
        int c = socket(AF_INET, SOCK_STREAM, 0);
        CHECK(connect(c, (struct sockaddr *)&a, n) == 0);
        struct pollfd p = { .fd = l, .events = POLLIN };
        CHECK(poll(&p, 1, 2000) == 1 && p.revents == POLLIN);
        struct sockaddr_in peeraddr, local;
        int s = accept4(l, (struct sockaddr *)&peeraddr, &n, SOCK_CLOEXEC);
        CHECK(s >= 0 && n == sizeof local && fcntl(s, F_GETFD) == FD_CLOEXEC);
        CHECK(!(fcntl(s, F_GETFL) & O_NONBLOCK) && events(l) == 0);
        CHECK(getsockname(c, (struct sockaddr *)&local, &n) == 0);
        CHECK(peeraddr.sin_port == local.sin_port && peeraddr.sin_addr.s_addr == local.sin_addr.s_addr);
        char b;
        CHECK(write(c, "x", 1) == 1 && read(s, &b, 1) == 1 && b == 'x');
        CHECK(shutdown(s, how) == 0);
        say("t: accepted stream shutdown %d events %#x\n", how, events(s));
        if (how != SHUT_WR)
            CHECK(read(s, &b, 1) == 0);
        if (how == SHUT_RD)
            CHECK(write(s, "y", 1) == 1 && read(c, &b, 1) == 1 && b == 'y');
        else
            CHECK(read(c, &b, 1) == 0);
        close(s);
        close(c);
    }
    CHECK(shutdown(l, SHUT_RD) == 0 && events(l) == (POLLOUT | POLLHUP));
    CHECK(accept(l, NULL, NULL) == -1 && errno == EINVAL);
    close(l);
    say("t: done\n");
}

int main(void)
{
    struct stat st;
    if (stat("/bin/netd", &st) == 0) {
        loopback_server();
        for (;;)
            pause();
    }
    int nul = open("/dev/null", O_RDWR);
    round_(GOOD);
    round_(BAD);
    round_(SILENT);
    round_(TIMED);
    round_(SERVER);
    round_(LOST);
    round_(OLD);
    unsigned long before = frames_free(nul);
    unsigned long was[MEM_FRAMES_WORDS];
    memcpy(was, words, sizeof was);
    int low = dup(nul);
    close(low);
    quiet = 1;
    round_(GOOD);
    round_(BAD);
    round_(SILENT);
    round_(TIMED);
    round_(SERVER);
    round_(LOST);
    round_(OLD);
    quiet = 0;
    unsigned long after = frames_free(nul);
    int low2 = dup(nul);
    close(low2);
    long slab = (long)words[2] - (long)was[2];
    int same = after == before && slab <= 4 && slab >= -4;
    for (int i = 0; !same && i < MEM_FRAMES_WORDS; i++)             /* which count, when it fails */
        if (words[i] != was[i])
            say("d: netsock frames: word %d moved %ld\n", i, (long)words[i] - (long)was[i]);
    say("t: netsock the rounds again: frames free %s (%ld), the lowest descriptor %s\n",
        same ? "as before" : "differ", same ? 0 : after != before ? (long)(after - before) : slab,
        low2 == low ? "as before" : "moved");
    if (round_failed)
        say("t: netsock round check failed\n");
    else
        say("t: netsock done\n");
    for (;;)
        pause();
}
