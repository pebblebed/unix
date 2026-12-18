/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md) of local
 * sockets with abstract names and filesystem paths (n2f.3):
 * socket(AF_UNIX), bind to "\0name", listen with its backlog, accept
 * and accept4, connect to a name, for SOCK_STREAM and SOCK_SEQPACKET:
 * a server and a client, bytes both ways, end of file, a second
 * client queued, the backlog full, every refusal reached,
 * getsockname and getpeername on each end before and after, accept4's
 * flags, poll and epoll on the listener, the closes in every order,
 * autobind, SO_PEERCRED and SO_ACCEPTCONN. Hosted C against musl
 * 1.2.5, run as init on the reference kernel and on this one; no
 * typed input. One "t: " line per fact, each computed before it is
 * printed, and nothing a kernel chooses (an autobound name, a pid, a
 * descriptor's number) is printed. Filesystem cases use tmpfs and
 * check socket nodes, lifetime across rename and unlink, and named
 * datagrams. The frames line uses frame_words.h for the recovery
 * of the pipes and loose frames (/dev/null's MEM_GETFRAMES). The
 * reference kernel has none and prints the same words. It ends by
 * sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <sys/mount.h>
#include <dirent.h>
#include <time.h>
#include <unistd.h>
#include "frame_words.h"

static const char *en(int e)
{
    static char other[8][24];
    static int k;
    switch (e) {
    case EPERM: return "EPERM";
    case EBUSY: return "EBUSY";
    case ENOENT: return "ENOENT";
    case ENOTDIR: return "ENOTDIR";
    case ENXIO: return "ENXIO";
    case EROFS: return "EROFS";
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
    case EISCONN: return "EISCONN";
    case ECONNRESET: return "ECONNRESET";
    case ECONNREFUSED: return "ECONNREFUSED";
    case EADDRINUSE: return "EADDRINUSE";
    case EOPNOTSUPP: return "EOPNOTSUPP";
    case EPROTOTYPE: return "EPROTOTYPE";
    case EPROTONOSUPPORT: return "EPROTONOSUPPORT";
    case ESOCKTNOSUPPORT: return "ESOCKTNOSUPPORT";
    case EAFNOSUPPORT: return "EAFNOSUPPORT";
    case EDESTADDRREQ: return "EDESTADDRREQ";
    case EMFILE: return "EMFILE";
    }
    k = (k + 1) % 8;
    snprintf(other[k], sizeof other[k], "errno %d", e);
    return other[k];
}

/* A call's answer as text: the count, or the error's name; kept as
 * the count or minus its errno (E), so a line may print the answers
 * of calls made before other calls. */
static const char *ans(long r)
{
    static char buf[16][24];
    static int k;
    if (r < 0)
        return en((int)-r);
    k = (k + 1) % 16;
    snprintf(buf[k], sizeof buf[k], "%ld", r);
    return buf[k];
}

#define E(x) ({ long r_ = (long)(x); r_ < 0 ? -(long)errno : r_; })
/* 0 for a descriptor, the error's name otherwise. */
#define FD(x) ans((x) >= 0 ? 0 : (x))

static void ms(int n)
{
    struct timespec t = { n / 1000, (n % 1000) * 1000000L };
    nanosleep(&t, 0);
}

/* The abstract name "\0" name, and its length as an address. */
static socklen_t nm(struct sockaddr_un *a, const char *name)
{
    memset(a, 0, sizeof *a);
    a->sun_family = AF_UNIX;
    memcpy(a->sun_path + 1, name, strlen(name));
    return (socklen_t)(offsetof(struct sockaddr_un, sun_path) + 1 + strlen(name));
}

static long sk(int type) { return E(socket(AF_UNIX, type, 0)); }
static long bindn(int fd, const char *name)
{
    struct sockaddr_un a;
    socklen_t l = nm(&a, name);
    return E(bind(fd, (struct sockaddr *)&a, l));
}
static long connn(int fd, const char *name)
{
    struct sockaddr_un a;
    socklen_t l = nm(&a, name);
    return E(connect(fd, (struct sockaddr *)&a, l));
}
/* A listener of `type` at name, or minus the errno of the step that failed. */
static long lis(int type, const char *name, int backlog)
{
    long s = sk(type);
    if (s < 0)
        return s;
    long r = bindn((int)s, name);
    if (r == 0)
        r = E(listen((int)s, backlog));
    if (r < 0) {
        close((int)s);
        return r;
    }
    return s;
}
/* A client of `type` connected to name, or minus the errno. */
static long cli(int type, const char *name)
{
    long s = sk(type);
    if (s < 0)
        return s;
    long r = connn((int)s, name);
    if (r < 0) {
        close((int)s);
        return r;
    }
    return s;
}

/* What a name call answered: the error, or the length reported and
 * the name after its NUL ("-" for an unnamed socket's). */
static const char *nameof(int fd, int peer)
{
    static char buf[8][64];
    static int k;
    struct sockaddr_un a;
    socklen_t l = sizeof a;
    memset(&a, 0x55, sizeof a);
    long r = peer ? E(getpeername(fd, (struct sockaddr *)&a, &l)) : E(getsockname(fd, (struct sockaddr *)&a, &l));
    if (r < 0)
        return en((int)-r);
    k = (k + 1) % 8;
    if (l <= 2)
        snprintf(buf[k], sizeof buf[k], "%u fam %d -", (unsigned)l, a.sun_family);
    else
        snprintf(buf[k], sizeof buf[k], "%u fam %d nul %d %.*s", (unsigned)l, a.sun_family, a.sun_path[0] == 0,
                 (int)(l - 3), a.sun_path + 1);
    return buf[k];
}

static int pev(int fd, int want)
{
    struct pollfd p = { fd, (short)want, 0 };
    poll(&p, 1, 0);
    return p.revents;
}

static long optint(int fd, int opt)
{
    int v = -1;
    socklen_t l = sizeof v;
    long r = E(getsockopt(fd, SOL_SOCKET, opt, &v, &l));
    return r < 0 ? r : v;
}

/* --- the lines ------------------------------------------------------ */

static void t_socket(void)
{
    long a = sk(SOCK_STREAM), b = sk(SOCK_SEQPACKET), c = E(socket(AF_UNIX, SOCK_STREAM, 1));
    long d = E(socket(AF_UNIX, SOCK_STREAM, 2)), e = E(socket(AF_UNIX, 4, 0)), f = E(socket(AF_UNIX, 12, 0));
    printf("t: socket: stream %s seqpacket %s protocol 1 %s protocol 2 %s type 4 %s type 12 %s\n", FD(a), FD(b), FD(c),
           FD(d), FD(e), FD(f));
    long g = E(socket(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0));
    struct stat st;
    memset(&st, 0, sizeof st);
    fstat((int)a, &st);
    printf("t: socket flags: nonblock %d cloexec %d plain %d %d socket %d\n", (fcntl((int)g, F_GETFL) & O_NONBLOCK) != 0,
           (fcntl((int)g, F_GETFD) & FD_CLOEXEC) != 0, (fcntl((int)a, F_GETFL) & O_NONBLOCK) != 0,
           (fcntl((int)a, F_GETFD) & FD_CLOEXEC) != 0, S_ISSOCK(st.st_mode));
    char x = 'x';
    printf("t: fresh: sockname %s; peername %s; read %s write %s send %s recv %s\n", nameof((int)a, 0), nameof((int)a, 1),
           ans(E(read((int)a, &x, 1))), ans(E(write((int)a, &x, 1))), ans(E(send((int)a, &x, 1, MSG_NOSIGNAL))),
           ans(E(recv((int)a, &x, 1, MSG_DONTWAIT))));
    printf("t: fresh: listen %s accept %s shutdown %s poll %#x acceptconn %s type %s\n", ans(E(listen((int)a, 1))),
           ans(E(accept((int)a, 0, 0))), ans(E(shutdown((int)a, SHUT_RDWR))), pev((int)a, POLLIN | POLLOUT),
           ans(optint((int)a, SO_ACCEPTCONN)), ans(optint((int)a, SO_TYPE)));
    printf("t: fresh seqpacket: read %s send %s poll %#x\n", ans(E(recv((int)b, &x, 1, MSG_DONTWAIT))),
           ans(E(send((int)b, &x, 1, MSG_NOSIGNAL))), pev((int)b, POLLIN | POLLOUT));
    close((int)a);
    close((int)b);
    close((int)c);
    close((int)g);
}

static void t_bind(void)
{
    struct sockaddr_un a;
    socklen_t l = nm(&a, "tn-bind");
    int s = (int)sk(SOCK_STREAM), s2 = (int)sk(SOCK_STREAM), p[2];
    pipe(p);
    struct sockaddr_un in = a;
    in.sun_family = AF_INET;
    printf("t: bind refused: length 0 %s 1 %s 111 %s 200 %s negative %s; family 2 %s 0 %s; bad pointer %s null %s\n",
           ans(E(bind(s, (struct sockaddr *)&a, 0))), ans(E(bind(s, (struct sockaddr *)&a, 1))),
           ans(E(bind(s, (struct sockaddr *)&a, 111))), ans(E(bind(s, (struct sockaddr *)&a, 200))),
           ans(E(bind(s, (struct sockaddr *)&a, (socklen_t)-1))), ans(E(bind(s, (struct sockaddr *)&in, l))),
           ans(E(bind(s, (struct sockaddr *)&(struct sockaddr_un){ 0 }, l))), ans(E(bind(s, (struct sockaddr *)8, l))),
           ans(E(bind(s, 0, l))));
    printf("t: bind refused: a pipe %s no descriptor %s\n", ans(E(bind(p[0], (struct sockaddr *)&a, l))),
           ans(E(bind(-1, (struct sockaddr *)&a, l))));
    long r1 = E(bind(s, (struct sockaddr *)&a, l)), r2 = E(bind(s, (struct sockaddr *)&a, l));
    long r3 = bindn(s, "tn-other"), r4 = bindn(s2, "tn-bind"), r5 = bindn(s2, "tn-bind2");
    printf("t: bind: %s again %s another name %s; a second socket, the name %s, another %s\n", ans(r1), ans(r2), ans(r3),
           ans(r4), ans(r5));
    printf("t: bound: sockname %s; peername %s; the second %s\n", nameof(s, 0), nameof(s, 1), nameof(s2, 0));
    /* The name's room: a buffer of 4 gets 4 bytes and the whole length. */
    struct sockaddr_un o;
    memset(&o, 0x55, sizeof o);
    socklen_t ol = 4;
    long g = E(getsockname(s, (struct sockaddr *)&o, &ol));
    socklen_t neg = (socklen_t)-1, zero = 0;
    long g2 = E(getsockname(s, (struct sockaddr *)&o, &neg)), g3 = E(getsockname(s, (struct sockaddr *)&o, &zero));
    printf("t: sockname room 4: %s length %u family %d byte 2 %d byte 3 %d untouched %d; negative %s; 0 %s length %u\n",
           ans(g), (unsigned)ol, o.sun_family, o.sun_path[0], o.sun_path[1], o.sun_path[2] == 0x55, ans(g2), ans(g3),
           (unsigned)zero);
    socklen_t gl = sizeof o;
    printf("t: sockname refused: bad address %s bad length %s null length %s a pipe %s no descriptor %s\n",
           ans(E(getsockname(s, (struct sockaddr *)8, &gl))), ans(E(getsockname(s, (struct sockaddr *)&o, (socklen_t *)8))),
           ans(E(getsockname(s, (struct sockaddr *)&o, 0))), ans(E(getsockname(p[0], (struct sockaddr *)&o, &gl))),
           ans(E(getsockname(-1, (struct sockaddr *)&o, &gl))));
    /* A name is its bytes and its length: "\0ab" and "\0ab\0" differ. */
    int s3 = (int)sk(SOCK_STREAM), s4 = (int)sk(SOCK_STREAM), s5 = (int)sk(SOCK_STREAM);
    struct sockaddr_un q;
    socklen_t ql = nm(&q, "tn-len");
    long q1 = E(bind(s3, (struct sockaddr *)&q, ql)), q2 = E(bind(s4, (struct sockaddr *)&q, ql + 1));
    long q3 = E(bind(s5, (struct sockaddr *)&q, ql - 1));
    printf("t: bind lengths: the name %s, one NUL longer %s, one shorter %s; the longer's %s\n", ans(q1), ans(q2), ans(q3),
           nameof(s4, 0));
    /* The longest name: a whole sun_path. */
    int s6 = (int)sk(SOCK_STREAM), s7 = (int)sk(SOCK_STREAM);
    memset(q.sun_path + 1, 'L', sizeof q.sun_path - 1);
    long w1 = E(bind(s6, (struct sockaddr *)&q, sizeof q)), w2 = E(bind(s7, (struct sockaddr *)&q, sizeof q));
    socklen_t wl = sizeof o;
    memset(&o, 0, sizeof o);
    long w3 = E(getsockname(s6, (struct sockaddr *)&o, &wl));
    printf("t: bind 110 bytes: %s again %s; sockname %s length %u same %d\n", ans(w1), ans(w2), ans(w3), (unsigned)wl,
           memcmp(&o, &q, sizeof q) == 0);
    close(s);
    /* A closed socket's name is free again. */
    int s8 = (int)sk(SOCK_STREAM);
    printf("t: bind after the holder's close: %s\n", ans(bindn(s8, "tn-bind")));
    close(s2); close(s3); close(s4); close(s5); close(s6); close(s7); close(s8); close(p[0]); close(p[1]);
}

static void t_autobind(void)
{
    struct sockaddr_un a, o1, o2;
    memset(&a, 0, sizeof a);
    a.sun_family = AF_UNIX;
    int s = (int)sk(SOCK_STREAM), s2 = (int)sk(SOCK_STREAM);
    long r = E(bind(s, (struct sockaddr *)&a, 2)), r2 = E(bind(s2, (struct sockaddr *)&a, 2));
    long r3 = E(bind(s, (struct sockaddr *)&a, 2));
    socklen_t l1 = sizeof o1, l2 = sizeof o2;
    memset(&o1, 0x55, sizeof o1);
    memset(&o2, 0x55, sizeof o2);
    getsockname(s, (struct sockaddr *)&o1, &l1);
    getsockname(s2, (struct sockaddr *)&o2, &l2);
    int hex = 1;
    for (int i = 1; i < 6; i++) {
        char c = o1.sun_path[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')))
            hex = 0;
    }
    printf("t: autobind: %s a second socket %s again %s; length %u %u nul %d five hex digits %d different %d\n", ans(r),
           ans(r2), ans(r3), (unsigned)l1, (unsigned)l2, o1.sun_path[0] == 0, hex,
           memcmp(o1.sun_path, o2.sun_path, 6) != 0);
    /* An autobound name is a name: a client reaches its listener. */
    long li = E(listen(s, 1));
    int c = (int)sk(SOCK_STREAM);
    printf("t: unix connect bad fd %s\n", ans(E(syscall(SYS_connect, 0xffffffffUL, &o1, l1))));
    long cr = E(syscall(SYS_connect, (1UL << 32) | c, &o1, l1));
    printf("t: autobind: listen %s connect to it %s\n", ans(li), ans(cr));
    close(s); close(s2); close(c);
}

static void t_listen(void)
{
    int l = (int)sk(SOCK_STREAM), p[2];
    char x = 'x';
    pipe(p);
    long r0 = bindn(l, "tn-lis"), r1 = E(listen(l, 1)), r2 = E(listen(l, 5)), r3 = E(listen(l, -1)), r4 = E(listen(l, 0));
    printf("t: listen: bind %s listen %s again %s backlog -1 %s 0 %s; a pipe %s no descriptor %s\n", ans(r0), ans(r1),
           ans(r2), ans(r3), ans(r4), ans(E(listen(p[0], 1))), ans(E(listen(-1, 1))));
    fcntl(l, F_SETFL, O_NONBLOCK);
    struct sockaddr_un a;
    socklen_t al = sizeof a;
    printf("t: listener: acceptconn %s poll %#x accept %s accept4 %s read %s write %s recv %s send %s\n",
           ans(optint(l, SO_ACCEPTCONN)), pev(l, POLLIN | POLLOUT), ans(E(accept(l, 0, 0))),
           ans(E(accept4(l, (struct sockaddr *)&a, &al, 0))), ans(E(read(l, &x, 1))), ans(E(write(l, &x, 1))),
           ans(E(recv(l, &x, 1, 0))), ans(E(send(l, &x, 1, MSG_NOSIGNAL))));
    printf("t: listener: connect %s bind %s shutdown %s sockname %s; peername %s\n", ans(connn(l, "tn-lis")),
           ans(bindn(l, "tn-lis-b")), ans(E(shutdown(l, SHUT_RD))), nameof(l, 0), nameof(l, 1));
    printf("t: accept refused: a pipe %s no descriptor %s flags 1 %s flags 0x80 %s\n", ans(E(accept(p[0], 0, 0))),
           ans(E(accept(-1, 0, 0))), ans(E(accept4(l, 0, 0, 1))), ans(E(accept4(l, 0, 0, 0x80))));
    close(l); close(p[0]); close(p[1]);
}

static void t_connect(void)
{
    struct sockaddr_un a;
    int l = (int)lis(SOCK_STREAM, "tn-con", 4), b = (int)sk(SOCK_STREAM), c = (int)sk(SOCK_STREAM), p[2];
    pipe(p);
    bindn(b, "tn-con-bound");
    socklen_t al = nm(&a, "tn-con");
    struct sockaddr_un in = a;
    in.sun_family = AF_INET;
    printf("t: connect refused: no such name %s; bound, not listening %s; length 0 %s 1 %s 2 %s 111 %s 200 %s negative %s\n",
           ans(connn(c, "tn-con-nobody")), ans(connn(c, "tn-con-bound")), ans(E(connect(c, (struct sockaddr *)&a, 0))),
           ans(E(connect(c, (struct sockaddr *)&a, 1))), ans(E(connect(c, (struct sockaddr *)&a, 2))),
           ans(E(connect(c, (struct sockaddr *)&a, 111))), ans(E(connect(c, (struct sockaddr *)&a, 200))),
           ans(E(connect(c, (struct sockaddr *)&a, (socklen_t)-1))));
    printf("t: connect refused: family 2 %s bad pointer %s null %s a pipe %s no descriptor %s\n",
           ans(E(connect(c, (struct sockaddr *)&in, al))), ans(E(connect(c, (struct sockaddr *)8, al))),
           ans(E(connect(c, 0, al))), ans(E(connect(p[0], (struct sockaddr *)&a, al))),
           ans(E(connect(-1, (struct sockaddr *)&a, al))));
    int q = (int)sk(SOCK_SEQPACKET);
    printf("t: connect refused: a seqpacket socket to a stream listener %s\n", ans(connn(q, "tn-con")));
    long r1 = connn(c, "tn-con"), r2 = connn(c, "tn-con"), r3 = connn(c, "tn-con-nobody");
    printf("t: connect: %s again %s elsewhere %s; listen on it %s bind on it %s accept on it %s\n", ans(r1), ans(r2), ans(r3),
           ans(E(listen(c, 1))), ans(bindn(c, "tn-con-late")), ans(E(accept(c, 0, 0))));
    printf("t: connected, not accepted: sockname %s; peername %s; poll %#x; the listener's poll %#x\n", nameof(c, 0),
           nameof(c, 1), pev(c, POLLIN | POLLOUT), pev(l, POLLIN | POLLOUT));
    close(c); close(b); close(q); close(l); close(p[0]); close(p[1]);
}

static void t_echo(int type)
{
    const char *tn = type == SOCK_STREAM ? "stream" : "seqpacket";
    int l = (int)lis(type, "tn-echo", 2);
    int c = (int)cli(type, "tn-echo");
    char b[16];
    /* The client may write before the server accepts. */
    long w0 = E(write(c, "early", 5));
    struct sockaddr_un a;
    socklen_t al = sizeof a;
    memset(&a, 0x55, sizeof a);
    long s = E(accept(l, (struct sockaddr *)&a, &al));
    printf("t: %s echo: write before accept %s; accept %s address length %u family %d\n", tn, ans(w0), FD(s), (unsigned)al,
           a.sun_family);
    printf("t: %s echo: the accepted socket's sockname %s; peername %s; the client's %s; %s\n", tn, nameof((int)s, 0),
           nameof((int)s, 1), nameof(c, 0), nameof(c, 1));
    memset(b, 0, sizeof b);
    long r0 = E(read((int)s, b, sizeof b));
    long w1 = E(write((int)s, "pong!", 5)), r1 = E(read(c, b + 8, 8));
    printf("t: %s echo: the server reads %s \"%.5s\", writes %s, the client reads %s \"%.5s\"\n", tn, ans(r0), b, ans(w1),
           ans(r1), b + 8);
    struct ucred u1 = { -1, (uid_t)-1, (gid_t)-1 }, u2 = u1;
    socklen_t ul = sizeof u1;
    long p1 = E(getsockopt(c, SOL_SOCKET, SO_PEERCRED, &u1, &ul));
    ul = sizeof u2;
    long p2 = E(getsockopt((int)s, SOL_SOCKET, SO_PEERCRED, &u2, &ul));
    printf("t: %s echo: peercred %s %s pids ours %d %d uid %d gid %d; acceptconn %s %s; poll %#x %#x\n", tn, ans(p1), ans(p2),
           u1.pid == getpid(), u2.pid == getpid(), (int)u1.uid, (int)u1.gid, ans(optint(c, SO_ACCEPTCONN)),
           ans(optint((int)s, SO_ACCEPTCONN)), pev(c, POLLIN | POLLOUT), pev((int)s, POLLIN | POLLOUT));
    /* Two messages keep their bounds on a seqpacket pair and run
     * together on a stream. */
    write(c, "abc", 3);
    write(c, "de", 2);
    long m1 = E(read((int)s, b, sizeof b)), m2 = E(recv((int)s, b, sizeof b, MSG_DONTWAIT));
    printf("t: %s echo: two writes of 3 and 2 read as %s then %s\n", tn, ans(m1), ans(m2));
    /* Half a close, then the whole. */
    long sh = E(shutdown(c, SHUT_WR)), e1 = E(read((int)s, b, sizeof b)), w2 = E(write((int)s, "z", 1));
    long r2 = E(read(c, b, sizeof b));
    close(c);
    long e2 = E(read((int)s, b, sizeof b)), w3 = E(send((int)s, "z", 1, MSG_NOSIGNAL));
    printf("t: %s echo: shutdown %s the server reads %s writes %s the client reads %s; closed: reads %s sends %s poll %#x\n",
           tn, ans(sh), ans(e1), ans(w2), ans(r2), ans(e2), ans(w3), pev((int)s, POLLIN | POLLOUT));
    close((int)s);
    close(l);
}

static void t_bound_client(void)
{
    int l = (int)lis(SOCK_STREAM, "tn-srv", 2), c = (int)sk(SOCK_STREAM);
    long b = bindn(c, "tn-cli"), r = connn(c, "tn-srv");
    struct sockaddr_un a;
    socklen_t al = sizeof a;
    memset(&a, 0x55, sizeof a);
    long s = E(accept4(l, (struct sockaddr *)&a, &al, 0));
    printf("t: bound client: bind %s connect %s accept %s address length %u family %d nul %d \"%.6s\"\n", ans(b), ans(r),
           FD(s), (unsigned)al, a.sun_family, a.sun_path[0] == 0, a.sun_path + 1);
    printf("t: bound client: the accepted socket's peername %s; the client's sockname %s\n", nameof((int)s, 1), nameof(c, 0));
    /* The address's room, as getsockname's. */
    int c2 = (int)sk(SOCK_STREAM);
    bindn(c2, "tn-cli2");
    connn(c2, "tn-srv");
    al = 5;
    memset(&a, 0x55, sizeof a);
    long s2 = E(accept(l, (struct sockaddr *)&a, &al));
    printf("t: accept room 5: %s length %u family %d bytes %d %d %d untouched %d\n", FD(s2), (unsigned)al, a.sun_family,
           a.sun_path[0], a.sun_path[1], a.sun_path[2], a.sun_path[3] == 0x55);
    close(c); close(c2); close((int)s); close((int)s2); close(l);
}

static void t_accept4(void)
{
    int l = (int)lis(SOCK_STREAM, "tn-a4", 8);
    fcntl(l, F_SETFL, O_NONBLOCK);
    int c1 = (int)cli(SOCK_STREAM, "tn-a4"), c2 = (int)cli(SOCK_STREAM, "tn-a4");
    long a = E(accept4(l, 0, 0, SOCK_NONBLOCK | SOCK_CLOEXEC)), b = E(accept4(l, 0, 0, 0));
    printf("t: accept4: flags given: nonblock %d cloexec %d; none: %d %d (the listener is non-blocking)\n",
           (fcntl((int)a, F_GETFL) & O_NONBLOCK) != 0, (fcntl((int)a, F_GETFD) & FD_CLOEXEC) != 0,
           (fcntl((int)b, F_GETFL) & O_NONBLOCK) != 0, (fcntl((int)b, F_GETFD) & FD_CLOEXEC) != 0);
    /* An address that cannot be written loses the connection: the
     * next accept finds none. */
    int c3 = (int)cli(SOCK_STREAM, "tn-a4");
    socklen_t al = sizeof(struct sockaddr_un);
    long f1 = E(accept(l, (struct sockaddr *)8, &al)), f2 = E(accept(l, 0, 0));
    char x;
    long f3 = E(read(c3, &x, 1));
    printf("t: accept, bad address: %s then %s; the client reads %s\n", ans(f1), ans(f2), ans(f3));
    int c4 = (int)cli(SOCK_STREAM, "tn-a4");
    struct sockaddr_un o;
    long g1 = E(accept(l, (struct sockaddr *)&o, (socklen_t *)8)), g2 = E(accept(l, 0, 0));
    int c5 = (int)cli(SOCK_STREAM, "tn-a4");
    long h1 = E(accept(l, (struct sockaddr *)&o, 0)), h2 = E(accept(l, 0, 0));
    int c6 = (int)cli(SOCK_STREAM, "tn-a4");
    socklen_t neg = (socklen_t)-1;
    long i1 = E(accept(l, (struct sockaddr *)&o, &neg)), i2 = E(accept(l, 0, 0));
    printf("t: accept, bad length pointer: %s then %s; null length: %s then %s; negative length: %s then %s\n", ans(g1),
           ans(g2), ans(h1), ans(h2), ans(i1), ans(i2));
    /* A null address with a length is no address asked for. */
    int c7 = (int)cli(SOCK_STREAM, "tn-a4");
    al = 77;
    long j = E(accept(l, 0, &al));
    printf("t: accept, null address: %s length left %u\n", FD(j), (unsigned)al);
    close(c1); close(c2); close(c3); close(c4); close(c5); close(c6); close(c7);
    close((int)a); close((int)b); close((int)j);
    if (g2 >= 0) close((int)g2);
    if (h2 >= 0) close((int)h2);
    if (i2 >= 0) close((int)i2);
    close(l);
}

static void t_queue(void)
{
    int l = (int)lis(SOCK_STREAM, "tn-q", 8);
    int c[4];
    char b[4][4];
    memset(b, 0, sizeof b);
    for (int i = 0; i < 3; i++) {
        c[i] = (int)cli(SOCK_STREAM, "tn-q");
        char ch = (char)('1' + i);
        write(c[i], &ch, 1);
    }
    int s[4];
    for (int i = 0; i < 4; i++) {
        s[i] = (int)E(accept(l, 0, 0));
        read(s[i], b[i], 1);
        if (!i) {
            /* Reuse the first cell while two older clients wait. */
            c[3] = (int)cli(SOCK_STREAM, "tn-q");
            write(c[3], "4", 1);
        }
    }
    fcntl(l, F_SETFL, O_NONBLOCK);
    printf("t: queue: accepted across reuse %s%s%s%s; then %s; poll %#x\n", b[0], b[1], b[2], b[3],
           ans(E(accept(l, 0, 0))), pev(l, POLLIN));
    for (int i = 0; i < 4; i++) {
        close(c[i]);
        close(s[i]);
    }
    close(l);
}

/* How many connections wait at a listener of the given backlog before
 * a non-blocking connect is refused, and with what. */
static void backlog(int n, int *took, long *refusal)
{
    char name[24];
    snprintf(name, sizeof name, "tn-bl%d", n < 0 ? 99 : n);
    int l = (int)lis(SOCK_STREAM, name, n), c[12];
    *took = 0;
    *refusal = 0;
    for (int i = 0; i < 12; i++) {
        c[i] = (int)E(socket(AF_UNIX, SOCK_STREAM | SOCK_NONBLOCK, 0));
        long r = connn(c[i], name);
        if (r < 0) {
            *refusal = r;
            break;
        }
        (*took)++;
    }
    for (int i = 0; i < 12 && i <= *took; i++)
        close(c[i]);
    close(l);
}

static volatile int th_done;
static volatile long th_ans;
static const char *th_name;

static void *th_connect(void *arg)
{
    int c = (int)(intptr_t)arg;
    th_ans = connn(c, th_name);
    th_done = 1;
    return 0;
}

static void *th_connect_later(void *arg)
{
    ms(150);
    return th_connect(arg);
}

static void *th_accept(void *arg)
{
    th_ans = E(accept((int)(intptr_t)arg, 0, 0));
    th_done = 1;
    return 0;
}

static void wait_done(void)
{
    for (int i = 0; i < 400 && !th_done; i++)
        ms(10);
}

static void t_backlog(void)
{
    int t0, t1, t3;
    long r0, r1, r3;
    backlog(0, &t0, &r0);
    backlog(1, &t1, &r1);
    backlog(3, &t3, &r3);
    printf("t: backlog: 0 holds %d then %s; 1 holds %d then %s; 3 holds %d then %s\n", t0, ans(r0), t1, ans(r1), t3, ans(r3));
    /* A blocking connect at a full listener waits for an accept. */
    int l = (int)lis(SOCK_STREAM, "tn-full", 0);
    int c1 = (int)cli(SOCK_STREAM, "tn-full"), c2 = (int)sk(SOCK_STREAM);
    pthread_t t;
    th_done = 0;
    th_name = "tn-full";
    pthread_create(&t, 0, th_connect, (void *)(intptr_t)c2);
    ms(200);
    int waiting = !th_done;
    long s1 = E(accept(l, 0, 0));
    wait_done();
    pthread_join(t, 0);
    long s2 = E(accept(l, 0, 0));
    printf("t: backlog full, blocking connect: waits %d; after an accept: %s; both accepted %s %s\n", waiting, ans(th_ans),
           FD(s1), FD(s2));
    /* Raising the backlog lets a waiting connect in. */
    int c3 = (int)cli(SOCK_STREAM, "tn-full"), c4 = (int)sk(SOCK_STREAM);
    th_done = 0;
    pthread_create(&t, 0, th_connect, (void *)(intptr_t)c4);
    ms(200);
    waiting = !th_done;
    /* The listener's close refuses a connect waiting at it. */
    close(l);
    wait_done();
    pthread_join(t, 0);
    printf("t: backlog full, the listener closed: waits %d; then %s\n", waiting, ans(th_ans));
    close(c1); close(c2); close(c3); close(c4); close((int)s1); close((int)s2);
}

static void t_poll(void)
{
    int l = (int)lis(SOCK_STREAM, "tn-poll", 4), c = (int)sk(SOCK_STREAM);
    int ep = epoll_create1(0);
    struct epoll_event ev = { EPOLLIN, { .u64 = 7 } }, got[2];
    epoll_ctl(ep, EPOLL_CTL_ADD, l, &ev);
    int e0 = epoll_wait(ep, got, 2, 0);
    /* A connect while the listener's poll sleeps. */
    pthread_t t;
    th_done = 0;
    th_name = "tn-poll";
    pthread_create(&t, 0, th_connect_later, (void *)(intptr_t)c);
    struct pollfd p = { l, POLLIN, 0 };
    int waited = !th_done;
    long pr = E(poll(&p, 1, 4000));
    pthread_join(t, 0);
    memset(got, 0, sizeof got);
    int e1 = epoll_wait(ep, got, 2, 0);
    printf("t: listener poll: epoll before %d; poll slept %d woke %s events %#x; epoll %d events %#x data %d\n", e0, waited,
           ans(pr), p.revents, e1, got[0].events, (int)got[0].data.u64);
    long s = E(accept(l, 0, 0));
    int e2 = epoll_wait(ep, got, 2, 0);
    printf("t: listener poll: after the accept: poll %#x epoll %d\n", pev(l, POLLIN), e2);
    /* A blocking accept is woken by a connect. */
    int c2 = (int)sk(SOCK_STREAM);
    th_done = 0;
    pthread_create(&t, 0, th_accept, (void *)(intptr_t)l);
    ms(200);
    int asleep = !th_done;
    long cr = connn(c2, "tn-poll");
    wait_done();
    pthread_join(t, 0);
    printf("t: blocking accept: sleeps %d; connect %s; accept %s\n", asleep, ans(cr), FD(th_ans));
    close((int)th_ans);
    close(c); close(c2); close((int)s); close(ep); close(l);
}

static void t_close(void)
{
    char b[8];
    /* The client is gone before the accept: the connection is still
     * accepted, with what the client wrote, then end of file. */
    int l = (int)lis(SOCK_STREAM, "tn-cl", 4);
    int c = (int)cli(SOCK_STREAM, "tn-cl");
    write(c, "bye", 3);
    close(c);
    int c0 = (int)cli(SOCK_STREAM, "tn-cl");
    close(c0);
    long s = E(accept(l, 0, 0)), s0 = E(accept(l, 0, 0));
    long r1 = E(read((int)s, b, sizeof b)), r2 = E(read((int)s, b, sizeof b)), w = E(send((int)s, "x", 1, MSG_NOSIGNAL));
    printf("t: client closed before accept: accept %s reads %s then %s sends %s poll %#x; one that wrote nothing: %s reads %s\n",
           FD(s), ans(r1), ans(r2), ans(w), pev((int)s, POLLIN | POLLOUT), FD(s0), ans(E(read((int)s0, b, sizeof b))));
    close((int)s);
    close((int)s0);
    /* The listener is closed with a client waiting: the client is
     * reset; one already accepted lives on. */
    int c1 = (int)cli(SOCK_STREAM, "tn-cl");
    long a1 = E(accept(l, 0, 0));
    int c2 = (int)cli(SOCK_STREAM, "tn-cl");
    long w0 = E(write(c2, "lost", 4));
    int p0 = pev(c2, POLLIN | POLLOUT);
    close(l);
    int p1 = pev(c2, POLLIN | POLLOUT);
    long r3 = E(read(c2, b, sizeof b)), r4 = E(read(c2, b, sizeof b)), w1 = E(send(c2, "x", 1, MSG_NOSIGNAL));
    printf("t: listener closed, a client waiting: wrote %s poll %#x; after: poll %#x reads %s then %s sends %s\n", ans(w0),
           p0, p1, ans(r3), ans(r4), ans(w1));
    long w2 = E(write(c1, "on", 2)), r5 = E(read((int)a1, b, sizeof b));
    printf("t: listener closed, an accepted pair: writes %s reads %s; names %s; %s\n", ans(w2), ans(r5), nameof((int)a1, 0),
           nameof(c1, 1));
    /* The name is free at the listener's close, though sockets that
     * carry it live. */
    int c3 = (int)sk(SOCK_STREAM);
    long r6 = connn(c3, "tn-cl");
    long l2 = lis(SOCK_STREAM, "tn-cl", 1);
    long r7 = connn(c3, "tn-cl");
    printf("t: listener closed: connect %s; the name bound again %s; connect %s\n", ans(r6), FD(l2), ans(r7));
    close(c1); close(c2); close(c3); close((int)a1); close((int)l2);
    /* A duplicate of the listener keeps it open. */
    int l3 = (int)lis(SOCK_STREAM, "tn-dup", 1), d = dup(l3);
    close(l3);
    int c4 = (int)cli(SOCK_STREAM, "tn-dup");
    long a4 = E(accept(d, 0, 0));
    printf("t: listener duplicated and closed once: connect %s accept %s\n", FD(c4), FD(a4));
    close(c4); close((int)a4); close(d);
}

#define DIRNAME "/mnt/a"
#define SERVER DIRNAME "/server"
#define CLIENT DIRNAME "/client"
#define MOVED DIRNAME "/moved"

static long path_call(int fd, const char *path, int binding)
{
    struct sockaddr_un a = { .sun_family = AF_UNIX };
    strcpy(a.sun_path, path);
    return binding ? E(bind(fd, (struct sockaddr *)&a, sizeof a)) :
                     E(connect(fd, (struct sockaddr *)&a, sizeof a));
}

static int matches(struct sockaddr_un *a, socklen_t len, const char *path)
{
    return len == offsetof(struct sockaddr_un, sun_path) + strlen(path) + 1 &&
           a->sun_family == AF_UNIX && !strcmp(a->sun_path, path);
}

static int named(int fd, int peer, const char *path)
{
    struct sockaddr_un a;
    socklen_t len = sizeof a;
    int r = peer ? getpeername(fd, (struct sockaddr *)&a, &len) :
                   getsockname(fd, (struct sockaddr *)&a, &len);
    return !r && matches(&a, len, path);
}

static void paths(int type)
{
    int l = sk(type | SOCK_NONBLOCK), c = sk(type), d = sk(SOCK_DGRAM);
    long b = path_call(l, SERVER, 1), dupbind = path_call(c, SERVER, 1);
    long idle = path_call(c, SERVER, 0), mismatch = path_call(d, SERVER, 0);
    struct stat st;
    int node = !stat(SERVER, &st) && S_ISSOCK(st.st_mode);
    int linknode = !lstat(SERVER, &st) && S_ISSOCK(st.st_mode);
    long op = E(open(SERVER, O_RDONLY));
    if (op >= 0)
        close(op);
    int listed = 0;
    DIR *dir = opendir(DIRNAME);
    if (dir) {
        struct dirent *de;
        while ((de = readdir(dir)))
            if (!strcmp(de->d_name, "server"))
                listed = de->d_type == DT_SOCK;
        closedir(dir);
    }
    printf("t: path %d bind %s duplicate %s stat %d %d dir %d open %s idle %s mismatch %s\n",
           type, ans(b), ans(dupbind), node, linknode, listed, ans(op), ans(idle), ans(mismatch));
    long bad = path_call(c, SERVER "/x", 1), missing = path_call(c, DIRNAME "/absent/x", 1);
    long cb = path_call(c, CLIENT, 1), listenrc = E(listen(l, 1));
    long mv = E(rename(SERVER, MOVED)), gone = path_call(c, SERVER, 0);
    long conn = path_call(c, MOVED, 0);
    struct sockaddr_un a;
    socklen_t len = sizeof a;
    long s = E(accept(l, (struct sockaddr *)&a, &len));
    printf("t: parent %s %s client %s listen %s rename %s old %s connect %s accept %s names %d%d%d%d%d\n",
           ans(bad), ans(missing), ans(cb), ans(listenrc), ans(mv), ans(gone), ans(conn), FD(s),
           s >= 0 && matches(&a, len, CLIENT), named(c, 0, CLIENT), named(c, 1, SERVER),
           named(s, 0, SERVER), named(s, 1, CLIENT));
    long u = E(unlink(MOVED)), uc = E(unlink(CLIENT)), busy = E(umount(DIRNAME));
    long again = path_call(d, MOVED, 1);
    char ch = 0;
    long sent = E(send(c, "z", 1, 0)), got = E(recv(s, &ch, 1, MSG_DONTWAIT));
    printf("t: unlink %s %s unmount %s reuse %s data %s %s %d\n",
           ans(u), ans(uc), ans(busy), ans(again), ans(sent), ans(got), ch == 'z');
    close(l); close(c); close(s); close(d);
    int fresh = sk(type);
    long stale = path_call(fresh, MOVED, 0);
    long taken = path_call(fresh, MOVED, 1);
    printf("t: stale path connect %s bind %s\n", ans(stale), ans(taken));
    close(fresh);
    unlink(MOVED);
}

static void datagrams(void)
{
    int d = sk(SOCK_DGRAM), c = sk(SOCK_DGRAM), stream = sk(SOCK_STREAM);
    struct sockaddr_un a = { .sun_family = AF_UNIX, .sun_path = SERVER };
    long b = path_call(d, SERVER, 1), mismatch = path_call(stream, SERVER, 0);
    long cb = 0, conn = 0;
    for (int i = 0; i < 3; i++) {
        if (i == 1)
            cb = path_call(c, CLIENT, 1);
        if (i == 2)
            conn = path_call(c, SERVER, 0);
        long tx = i == 2 ? E(send(c, "a", 1, 0)) :
                           E(sendto(c, "a", 1, 0, (struct sockaddr *)&a, sizeof a));
        struct sockaddr_un from;
        socklen_t len = sizeof from;
        char ch = 0;
        long rx = E(recvfrom(d, &ch, 1, MSG_DONTWAIT, (struct sockaddr *)&from, &len));
        printf("t: datagram %d sent %s received %s byte %d from %u correct %d\n",
               i, ans(tx), ans(rx), ch == 'a', len, i ? matches(&from, len, CLIENT) : len == 0);
    }
    printf("t: datagram binds %s %s mismatch %s connect %s peer %d\n",
           ans(b), ans(cb), ans(mismatch), ans(conn), named(c, 1, SERVER));
    close(d);
    long stale = path_call(stream, SERVER, 0), dead = E(send(c, "b", 1, 0));
    long to = E(sendto(c, "c", 1, 0, (struct sockaddr *)&a, sizeof a));
    printf("t: stale connect %s send %s sendto %s\n", ans(stale), ans(dead), ans(to));
    close(c); close(stream);
    unlink(SERVER); unlink(CLIENT);

    /* A connected sender follows its old peer across unlink. */
    d = sk(SOCK_DGRAM);
    c = sk(SOCK_DGRAM);
    int other = sk(SOCK_DGRAM);
    b = path_call(d, SERVER, 1);
    conn = path_call(c, SERVER, 0);
    long gone = E(unlink(SERVER)), replacement = path_call(other, SERVER, 1);
    long sent = E(send(c, "x", 1, 0));
    char ch;
    long old = E(recv(d, &ch, 1, MSG_DONTWAIT));
    close(d);
    long refused = E(send(c, "y", 1, 0));
    long empty = E(recv(other, &ch, 1, MSG_DONTWAIT));
    printf("t: datagram reuse %s %s %s %s sent %s original %s closed %s new %s\n",
           ans(b), ans(conn), ans(gone), ans(replacement), ans(sent), ans(old), ans(refused), ans(empty));
    close(c); close(other); unlink(SERVER);
}

static void filesystem(void)
{
    long m = E(mount("tmpfs", DIRNAME, "tmpfs", 0, NULL));
    paths(SOCK_STREAM);
    paths(SOCK_SEQPACKET);
    datagrams();
    long u = E(umount(DIRNAME));
    long ro = E(mount("tmpfs", DIRNAME, "tmpfs", MS_RDONLY, NULL));
    int d = sk(SOCK_DGRAM);
    long b = path_call(d, SERVER, 1);
    close(d);
    printf("t: tmpfs mount %s unmount %s ro %s bind %s unmount %s\n",
           ans(m), ans(u), ans(ro), ans(b), ans(E(umount(DIRNAME))));
    d = sk(SOCK_DGRAM);
    int c = sk(SOCK_DGRAM);
    long ab = bindn(d, "tn-dgram"), ac = connn(c, "tn-dgram");
    long tx = E(send(c, "x", 1, 0));
    char ch;
    long rx = E(recv(d, &ch, 1, MSG_DONTWAIT));
    printf("t: abstract datagram %s %s %s %s\n", ans(ab), ans(ac), ans(tx), ans(rx));
    close(c); close(d);
}

static long unspec(int fd, socklen_t len)
{
    struct sockaddr_un a = { .sun_family = AF_UNSPEC };
    return E(connect(fd, (struct sockaddr *)&a, len));
}

static void disconnects(void)
{
    const socklen_t family = sizeof(sa_family_t), full = sizeof(struct sockaddr_un);
    int c = sk(SOCK_DGRAM), d = sk(SOCK_DGRAM), s = sk(SOCK_STREAM);
    long idle = unspec(c, family), again = unspec(c, full);
    long shortaddr = unspec(c, 1), st = unspec(s, family), sf = unspec(s, full);
    printf("t: unspec idle dgram %s %s short %s stream %s %s\n",
           ans(idle), ans(again), ans(shortaddr), ans(st), ans(sf));
    close(s);
    long b = bindn(d, "tn-unspec");
    char ch;
    for (int i = 0; i < 2; i++) {
        long conn = connn(c, "tn-unspec"), off = unspec(c, i ? full : family);
        long tx = E(send(c, "a", 1, 0)), rx = E(recv(d, &ch, 1, MSG_DONTWAIT));
        printf("t: unspec %d bind %s connect %s disconnect %s peer %s send %s recv %s\n",
               i, ans(b), ans(conn), ans(off), nameof(c, 1), ans(tx), ans(rx));
    }
    close(d);

    int p[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, p)) {
        puts("t: stream pair failed");
        close(c);
        return;
    }
    st = unspec(p[0], family);
    sf = unspec(p[0], full);
    printf("t: unspec stream pair %s %s peer %s\n", ans(st), ans(sf), nameof(p[0], 1));
    close(p[0]); close(p[1]);

    if (socketpair(AF_UNIX, SOCK_DGRAM, 0, p)) {
        puts("t: datagram pair failed");
        close(c);
        return;
    }
    struct sockaddr_un a;
    socklen_t len = nm(&a, "tn-pair");
    b = bindn(p[0], "tn-pair");
    long tx = E(sendto(c, "x", 1, 0, (struct sockaddr *)&a, len));
    long conn = connn(c, "tn-pair"), rx = E(recv(p[0], &ch, 1, MSG_DONTWAIT));
    long ok = E(sendto(p[1], "y", 1, 0, (struct sockaddr *)&a, len));
    long got = E(recv(p[0], &ch, 1, MSG_DONTWAIT));
    printf("t: dgram pair bind %s third sendto %s connect %s recv %s partner %s %s\n",
           ans(b), ans(tx), ans(conn), ans(rx), ans(ok), ans(got));
    long off = unspec(p[0], family);
    tx = E(send(p[0], "x", 1, 0));
    long reverse = E(send(p[1], "r", 1, 0));
    rx = E(recv(p[0], &ch, 1, MSG_DONTWAIT));
    printf("t: unspec pair %s peer %s send %s reverse %s %s peer %s\n",
           ans(off), nameof(p[0], 1), ans(tx), ans(reverse), ans(rx), nameof(p[1], 1));
    conn = connn(c, "tn-pair");
    b = bindn(c, "tn-third");
    long back = connn(p[0], "tn-third");
    long old = E(send(p[1], "o", 1, 0));
    tx = E(send(p[0], "n", 1, 0));
    rx = E(recv(c, &ch, 1, MSG_DONTWAIT));
    printf("t: pair reconnect %s bind %s back %s peer %s old %s new %s %s\n",
           ans(conn), ans(b), ans(back), nameof(p[0], 1), ans(old), ans(tx), ans(rx));
    off = unspec(p[0], full);
    tx = E(send(p[0], "x", 1, 0));
    printf("t: unspec pair full %s send %s peer %s\n", ans(off), ans(tx), nameof(p[0], 1));
    close(p[0]); close(p[1]); close(c);
}

static void queued_disconnects(void)
{
    const int events = POLLIN | POLLOUT, nb = MSG_DONTWAIT;
    const socklen_t len = sizeof(struct sockaddr);
    char b[8];
    int p[2];
    for (int i = 0; i < 3; i++) {
        if (socketpair(AF_UNIX, SOCK_DGRAM, 0, p)) {
            puts("t: queued pair failed");
            return;
        }
        if (i != 1)
            send(p[1], "u", 1, 0);
        long off = unspec(p[0], len);
        long rx = E(recv(p[0], b, sizeof b, nb));
        int ev = pev(p[1], events);
        long first = i == 2 ? E(recv(p[1], b, sizeof b, nb)) : optint(p[1], SO_ERROR);
        long again = i == 2 ? E(recv(p[1], b, sizeof b, nb)) : optint(p[1], SO_ERROR);
        int cleared = pev(p[1], events);
        long tx = E(send(p[1], "v", 1, nb));
        printf("t: pair %s unspec %s queued recv %s peer poll %#x %s %s again %s poll %#x send %s\n",
               i == 1 ? "empty" : "queued", ans(off), ans(rx), ev, i == 2 ? "recv" : "soerr",
               ans(first), ans(again), cleared, ans(tx));
        close(p[0]); close(p[1]);
    }

    int a = sk(SOCK_DGRAM), c = sk(SOCK_DGRAM), e = sk(SOCK_DGRAM);
    bindn(a, "tn-qa"); bindn(c, "tn-qc"); bindn(e, "tn-qe");
    connn(c, "tn-qa");
    for (int i = 0; i < 3; i++) {
        if (i == 2)
            unspec(a, len);
        long con = connn(a, "tn-qc");
        long tx = E(send(c, "m", 1, nb));
        long change = i == 0 ? unspec(a, len) : connn(a, i == 1 ? "tn-qe" : "tn-qc");
        long rx = E(recv(a, b, sizeof b, nb));
        int ev = pev(c, events);
        long err = optint(c, SO_ERROR);
        printf("t: named %s connect %s send %s change %s queued recv %s peer poll %#x soerr %s\n",
               i == 0 ? "unspec" : i == 1 ? "reconnect" : "same peer",
               ans(con), ans(tx), ans(change), ans(rx), ev, ans(err));
    }
    close(a); close(c); close(e);

    int f = sk(SOCK_DGRAM), g = sk(SOCK_DGRAM);
    bindn(f, "tn-qf");
    connn(g, "tn-qf");
    send(g, "m", 1, nb);
    long off = unspec(f, len);
    long rx = E(recv(f, b, sizeof b, nb));
    printf("t: idle unspec %s queued recv %s\n", ans(off), ans(rx));
    /* The destination doesn't point back. Drain without a reset. */
    bindn(g, "tn-qg");
    unspec(g, len);
    connn(f, "tn-qg");
    struct sockaddr_un addr;
    socklen_t n = nm(&addr, "tn-qf");
    long tx = E(sendto(g, "m", 1, nb, (struct sockaddr *)&addr, n));
    off = unspec(f, len);
    rx = E(recv(f, b, sizeof b, nb));
    printf("t: one-way send %s unspec %s recv %s soerr %s\n",
           ans(tx), ans(off), ans(rx), ans(optint(g, SO_ERROR)));
    close(f); close(g);

    if (socketpair(AF_UNIX, SOCK_DGRAM, 0, p)) {
        puts("t: closed pair failed");
        return;
    }
    close(p[1]);
    int ev = pev(p[0], events);
    long first = E(send(p[0], "x", 1, nb));
    long second = E(send(p[0], "x", 1, nb));
    printf("t: closed poll %#x send %s send %s poll %#x\n",
           ev, ans(first), ans(second), pev(p[0], events));
    close(p[0]);
}

/* Both queued messages own the pipe writer. EOF must arrive before
 * either socket closes. all() also runs inside the frame census. */
static void disconnect_rights(void)
{
    int p[2], f[2];
    if (socketpair(AF_UNIX, SOCK_DGRAM, 0, p)) {
        puts("t: rights pair failed");
        return;
    }
    if (pipe(f)) {
        puts("t: rights pipe failed");
        close(p[0]); close(p[1]);
        return;
    }
    fcntl(f[0], F_SETFL, O_NONBLOCK);
    char b = 'x';
    struct iovec iov = { &b, 1 };
    union { struct cmsghdr align; char buf[CMSG_SPACE(sizeof(int))]; } ctl = {0};
    struct msghdr msg = { .msg_iov = &iov, .msg_iovlen = 1,
                          .msg_control = ctl.buf, .msg_controllen = sizeof ctl.buf };
    struct cmsghdr *h = CMSG_FIRSTHDR(&msg);
    h->cmsg_level = SOL_SOCKET;
    h->cmsg_type = SCM_RIGHTS;
    h->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(h), &f[1], sizeof(int));
    long first = E(sendmsg(p[1], &msg, 0));
    long second = E(sendmsg(p[1], &msg, 0));
    close(f[1]);
    long before = E(read(f[0], &b, 1));
    long off = unspec(p[0], sizeof(struct sockaddr));
    long after = E(read(f[0], &b, 1));
    long rx = E(recv(p[0], &b, 1, MSG_DONTWAIT));
    printf("t: rights send %s %s read %s unspec %s read %s recv %s\n",
           ans(first), ans(second), ans(before), ans(off), ans(after), ans(rx));
    close(f[0]); close(p[0]); close(p[1]);
}

static void all(void)
{
    t_socket();
    t_bind();
    t_autobind();
    t_listen();
    t_connect();
    t_echo(SOCK_STREAM);
    t_echo(SOCK_SEQPACKET);
    t_bound_client();
    t_accept4();
    t_queue();
    t_backlog();
    t_poll();
    t_close();
    filesystem();
    disconnects();
    queued_disconnects();
    disconnect_rights();
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    signal(SIGPIPE, SIG_IGN);
    int frames_fd = open("/dev/null", O_RDONLY);
    /* Once through with the lines discarded, so every cache the first
     * use fills (slabs, the descriptor table's growth, a thread's
     * stacks) is full before the frames are counted. */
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
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    int back = 0;
    for (int i = 0; i < FRAME_TRIES; i++) {
        int keep = -1;
        if (i) {
            keep = dup(1);
            int nul = open("/dev/null", O_WRONLY);
            dup2(nul, 1);
            close(nul);
        }
        usleep(500000); /* Let the reaper catch up after the threaded cases. */
        int census = !frame_words_quiet(frames_fd, before);
        all();
        if (i) {
            dup2(keep, 1);
            close(keep);
        }
        if (!census) {
            back = 1;
            break;
        }
        if (!frame_words_quiet(frames_fd, after) && !units_born(before, after)) {
            /* Word 9 is FRAME_OWNER_PIPE in frame.h. */
            back = before[9] == after[9] && frames_loose(after) >= frames_loose(before);
            break;
        }
    }
    printf("t: frames back: %d\n", back);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
