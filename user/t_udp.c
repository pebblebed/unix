/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md) of TCP
 * options, nonblocking connect, stream peek and timeout, datagram
 * sockets and socket names (PLAN.md, n2c; doc/sock-survey.md): UDP on
 * the loopback, bind, sendto, recvfrom, connect, send and recv on a
 * datagram socket, sendmsg and recvmsg with msg_name, getsockname and
 * getpeername before and after bind and connect, INADDR_ANY with a fixed
 * port and with port 0 (PEB-1113), the options
 * SO_REUSEADDR, SO_BROADCAST and SO_BINDTODEVICE, MSG_NOSIGNAL,
 * MSG_DONTWAIT, MSG_PEEK and MSG_TRUNC, and
 * every refusal the calls can be brought to: a short or long address,
 * a bad pointer for one, a family not served, an address in use or
 * not local, no destination, a datagram too long. Hosted C against
 * musl 1.2.5, run as init on the reference kernel and on this one; no
 * typed input. One "t: " line per fact, computed before it is
 * printed; nothing a kernel chooses (an ephemeral port's number) is
 * printed, only whether it is the one another call reported.
 *
 * The network. The reference kernel's loopback is brought up here
 * (SIOCSIFFLAGS on "lo", as `ip link set lo up`), which it needs as
 * init; nothing else is configured. This kernel's sockets are the
 * network daemon's (doc/netsock.md): where uname says Punix the
 * program starts /bin/netd first, with no frame device and no Nebula
 * (-dev none -nebula none: the outer stack's loopback alone; doc/
 * netd.md), its output to /dev/null, and waits until socket(2) is
 * served. Neither step prints a line. It ends by sleeping, so neither
 * kernel has an init exit to react to. */
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <net/if.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/time.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/utsname.h>
#include <time.h>
#include <unistd.h>
#include "frame_words.h"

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
    case EDOM: return "EDOM";
    case EBADF: return "EBADF";
    case EFAULT: return "EFAULT";
    case ENOSYS: return "ENOSYS";
    case EPIPE: return "EPIPE";
    case ENODEV: return "ENODEV";
    case ENOTSOCK: return "ENOTSOCK";
    case ENOTCONN: return "ENOTCONN";
    case EISCONN: return "EISCONN";
    case ECONNREFUSED: return "ECONNREFUSED";
    case EMSGSIZE: return "EMSGSIZE";
    case EDESTADDRREQ: return "EDESTADDRREQ";
    case EADDRINUSE: return "EADDRINUSE";
    case EADDRNOTAVAIL: return "EADDRNOTAVAIL";
    case EOPNOTSUPP: return "EOPNOTSUPP";
    case EPROTONOSUPPORT: return "EPROTONOSUPPORT";
    case ESOCKTNOSUPPORT: return "ESOCKTNOSUPPORT";
    case EAFNOSUPPORT: return "EAFNOSUPPORT";
    case ENOPROTOOPT: return "ENOPROTOOPT";
    case ENETUNREACH: return "ENETUNREACH";
    }
    k = (k + 1) % 8;
    snprintf(other[k], sizeof other[k], "errno %d", e);
    return other[k];
}

/* A call's answer as text: the count, or the error's name. */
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

/* The calls as the system's, never musl's wrappers' own checks. */
#define SC(...) E(syscall(__VA_ARGS__))
static long sk(int type, int proto) { return SC(SYS_socket, AF_INET, type, proto); }
static long bind_(int s, const void *a, long len) { return SC(SYS_bind, s, a, len); }
static long connect_(int s, const void *a, long len) { return SC(SYS_connect, s, a, len); }
static long sendto_(int s, const void *b, long n, int fl, const void *a, long len)
{
    return SC(SYS_sendto, s, b, n, fl, a, len);
}
static long recvfrom_(int s, void *b, long n, int fl, void *a, void *len)
{
    return SC(SYS_recvfrom, s, b, n, fl, a, len);
}
static long gsn(int s, void *a, void *len) { return SC(SYS_getsockname, s, a, len); }
static long gpn(int s, void *a, void *len) { return SC(SYS_getpeername, s, a, len); }
static long sso(int s, int lvl, int opt, int v) { return SC(SYS_setsockopt, s, lvl, opt, &v, sizeof v); }
static long gso(int s, int lvl, int opt)
{
    int v = -1;
    socklen_t l = sizeof v;
    long r = SC(SYS_getsockopt, s, lvl, opt, &v, &l);
    return r < 0 ? r : l != sizeof v ? -1000 : v;
}

static void pause_ms(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, 0);
}

static struct sockaddr_in in4(const char *a, int port)
{
    struct sockaddr_in s;
    memset(&s, 0, sizeof s);
    s.sin_family = AF_INET;
    s.sin_port = htons((uint16_t)port);
    inet_pton(AF_INET, a, &s.sin_addr);
    return s;
}

/* An address as a line has it: the family, the address, the port
 * given as "0", "P" (any other: an ephemeral one) or its number
 * where the program chose it (901 to 909, below every ephemeral
 * range: both kernels run it as root), and the length. */
static const char *nm(const struct sockaddr_in *a, long len)
{
    static char out[4][64];
    static int k;
    char ip[INET_ADDRSTRLEN];
    char port[16];
    k = (k + 1) % 4;
    int p = ntohs(a->sin_port);
    if (p == 0)
        snprintf(port, sizeof port, "0");
    else if (p > 900 && p < 910)
        snprintf(port, sizeof port, "%d", p);
    else
        snprintf(port, sizeof port, "P");
    inet_ntop(AF_INET, &a->sin_addr, ip, sizeof ip);
    snprintf(out[k], sizeof out[k], "family %d %s:%s len %ld", a->sin_family, ip, port, len);
    return out[k];
}

/* getsockname or getpeername of s, as a line has it. */
static const char *name_of(int s, int peer)
{
    static char out[4][96];
    static int k;
    struct sockaddr_in a;
    socklen_t l = sizeof a;
    memset(&a, 0xa5, sizeof a);
    long r = peer ? gpn(s, &a, &l) : gsn(s, &a, &l);
    k = (k + 1) % 4;
    if (r < 0)
        snprintf(out[k], sizeof out[k], "%s", ans(r));
    else
        snprintf(out[k], sizeof out[k], "%s", nm(&a, l));
    return out[k];
}

static int port_of(int s)
{
    struct sockaddr_in a;
    socklen_t l = sizeof a;
    memset(&a, 0, sizeof a);
    if (gsn(s, &a, &l) < 0)
        return -1;
    return ntohs(a.sin_port);
}

/* What poll says of one descriptor, asked for in and out. */
static int pl(int fd, int ms)
{
    struct pollfd p = { fd, POLLIN | POLLOUT, 0 };
    if (poll(&p, 1, ms) < 0)
        return -1;
    return p.revents;
}

/* Wait until fd has a datagram to read (2 s at most). */
static void await(int fd)
{
    struct pollfd p = { fd, POLLIN, 0 };
    (void)poll(&p, 1, 2000);
}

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

/* --- the network -------------------------------------------------- */

static void lo_up(void)
{
    int s = socket(AF_INET, SOCK_DGRAM, 0);
    struct ifreq r;
    memset(&r, 0, sizeof r);
    strcpy(r.ifr_name, "lo");
    if (s >= 0 && ioctl(s, SIOCGIFFLAGS, &r) == 0) {
        r.ifr_flags |= IFF_UP | IFF_RUNNING;
        (void)ioctl(s, SIOCSIFFLAGS, &r);
    }
    if (s >= 0)
        close(s);
}

/* This kernel: netd on the loopback alone, until socket(2) is served
 * (60 s at most; netd's start is a Go program's). */
static void start_netd(void)
{
    pid_t p = fork();
    if (p == 0) {
        int fd = open("/dev/null", O_RDWR);
        dup2(fd, 0);
        dup2(fd, 1);
        dup2(fd, 2);
        char *argv[] = { "netd", "-config", "/dev/null", "-dev", "none", "-nebula", "none", "-serve", "0", "-loop-echo", "19090", 0 };
        char *envp[] = { "GOMAXPROCS=2", 0 };
        execve("/bin/netd", argv, envp);
        _exit(127);
    }
    for (int i = 0; i < 600; i++) {
        long s = sk(SOCK_DGRAM, 0);
        if (s >= 0) {
            close((int)s);
            return;
        }
        pause_ms(100);
    }
    printf("t: netd did not serve sockets\n");
}

/* --- the lines ---------------------------------------------------- */

#define P0 901                                      /* the ports the program binds */
#define P1 902
#define P2 903
#define P9 909                                      /* bound by nobody */

static void creation(void)
{
    long a = sk(SOCK_DGRAM, 0), b = sk(SOCK_DGRAM, IPPROTO_UDP);
    long c = sk(SOCK_DGRAM, IPPROTO_TCP), d = sk(SOCK_STREAM, IPPROTO_UDP);
    long e = sk(SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    printf("t: socket dgram 0 %s, udp %s, dgram tcp %s, stream udp %s, nonblock cloexec %s\n",
           a >= 0 ? "ok" : ans(a), b >= 0 ? "ok" : ans(b), ans(c), ans(d), e >= 0 ? "ok" : ans(e));
    if (e >= 0)
        printf("t: its flags: nonblock %d cloexec %d\n", (fcntl((int)e, F_GETFL) & O_NONBLOCK) != 0,
               (fcntl((int)e, F_GETFD) & FD_CLOEXEC) != 0);
    printf("t: fresh: name %s, peer %s, poll %#x\n", name_of((int)a, 0), name_of((int)a, 1), pl((int)a, 0));
    printf("t: fresh: so_type %ld, so_error %ld, so_reuseaddr %ld, so_broadcast %ld\n",
           gso((int)a, SOL_SOCKET, SO_TYPE), gso((int)a, SOL_SOCKET, SO_ERROR),
           gso((int)a, SOL_SOCKET, SO_REUSEADDR), gso((int)a, SOL_SOCKET, SO_BROADCAST));
    close((int)a);
    close((int)b);
    close((int)e);
}

static void binds(void)
{
    int s = (int)sk(SOCK_DGRAM, 0), t = (int)sk(SOCK_DGRAM, 0), u = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in a = in4("127.0.0.1", 0), b = in4("127.0.0.1", P0);
    struct sockaddr_in six = a;
    six.sin_family = AF_INET6;
    struct sockaddr_in far = in4("10.9.9.9", P0);
    printf("t: bind short %s, family 10 %s, bad pointer %s, null %s, not local %s\n",
           ans(bind_(s, &a, 8)), ans(bind_(s, &six, sizeof six)), ans(bind_(s, (void *)16, sizeof a)),
           ans(bind_(s, NULL, sizeof a)), ans(bind_(s, &far, sizeof far)));
    printf("t: still unbound: %s\n", name_of(s, 0));
    long r1 = bind_(s, &a, sizeof a);
    printf("t: bind 127.0.0.1:0 %s, name %s, again %s\n", ans(r1), name_of(s, 0), ans(bind_(s, &b, sizeof b)));
    long r2 = bind_(t, &b, sizeof b), r3 = bind_(u, &b, sizeof b);
    printf("t: bind 127.0.0.1:%d %s, a second socket there %s\n", P0, ans(r2), ans(r3));
    printf("t: bound: name %s, peer %s\n", name_of(t, 0), name_of(t, 1));
    struct { struct sockaddr_in a; char more[16]; } longer = { b, { 0 } };
    long r4 = bind_(u, &longer, sizeof longer);
    printf("t: a longer address on the bound port %s, too long %s\n", ans(r4), ans(bind_(u, &longer, 4096)));
    close(s);
    close(t);
    close(u);
    /* SO_REUSEADDR on both sockets lets them share a port. */
    s = (int)sk(SOCK_DGRAM, 0);
    t = (int)sk(SOCK_DGRAM, 0);
    long o1 = sso(s, SOL_SOCKET, SO_REUSEADDR, 1), o2 = sso(t, SOL_SOCKET, SO_REUSEADDR, 1);
    struct sockaddr_in c = in4("127.0.0.1", P1);
    long r5 = bind_(s, &c, sizeof c), r6 = bind_(t, &c, sizeof c);
    printf("t: so_reuseaddr %s %s, read back %ld, both bind %s %s\n", ans(o1), ans(o2),
           gso(s, SOL_SOCKET, SO_REUSEADDR), ans(r5), ans(r6));
    close(s);
    close(t);
    s = (int)sk(SOCK_DGRAM, 0);
    long initial = gso(s, IPPROTO_IP, IP_RECVERR);
    long on = sso(s, IPPROTO_IP, IP_RECVERR, 1);
    long enabled = gso(s, IPPROTO_IP, IP_RECVERR);
    long off = sso(s, IPPROTO_IP, IP_RECVERR, 0);
    printf("t: IP_RECVERR default %ld, on %s %ld, off %s %ld\n", initial, ans(on), enabled,
           ans(off), gso(s, IPPROTO_IP, IP_RECVERR));
    long o3 = sso(s, SOL_SOCKET, SO_BROADCAST, 1);
    long b1 = gso(s, SOL_SOCKET, SO_BROADCAST);
    long o4 = sso(s, SOL_SOCKET, SO_BROADCAST, 0);
    printf("t: so_broadcast %s, read back %ld, off %s, read back %ld\n", ans(o3), b1, ans(o4),
           gso(s, SOL_SOCKET, SO_BROADCAST));
    long o5 = SC(SYS_setsockopt, s, SOL_SOCKET, SO_BINDTODEVICE, "nosuchdev0", 11);
    long o6 = SC(SYS_setsockopt, s, SOL_SOCKET, SO_REUSEADDR, (void *)16, 4);
    int one = 1;
    long o7 = SC(SYS_setsockopt, s, SOL_SOCKET, SO_REUSEADDR, &one, 2);
    printf("t: so_bindtodevice nosuchdev0 %s, so_reuseaddr bad pointer %s, short %s\n", ans(o5), ans(o6), ans(o7));
    close(s);
}

/* Bind the receiver to lo before bind and the sender afterwards.
 * Both retain their ports when the device binding is cleared. */
static void devices(void)
{
    int s = (int)sk(SOCK_DGRAM, 0), t = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in a = in4("127.0.0.1", 0), any = in4("0.0.0.0", 0);
    long d = SC(SYS_setsockopt, s, SOL_SOCKET, SO_BINDTODEVICE, "lo", 3);
    long b = bind_(s, &any, sizeof any);
    long c = bind_(t, &a, sizeof a);
    long e = SC(SYS_setsockopt, t, SOL_SOCKET, SO_BINDTODEVICE, "lo", 3);
    printf("t: device lo %s then bind any %s, bind loopback %s then device lo %s\n",
           ans(d), ans(b), ans(c), ans(e));
    int sp = port_of(s), tp = port_of(t);
    a.sin_port = htons((uint16_t)sp);
    for (int i = 0; i < 2; i++) {
        if (i) {
            d = SC(SYS_setsockopt, s, SOL_SOCKET, SO_BINDTODEVICE, "", 1);
            e = SC(SYS_setsockopt, t, SOL_SOCKET, SO_BINDTODEVICE, "", 0);
            printf("t: clear devices %s %s, ports kept %d\n", ans(d), ans(e),
                   sp == port_of(s) && tp == port_of(t));
        }
        long w = sendto_(t, "via lo", 6, 0, &a, sizeof a);
        await(s);
        char buf[16];
        long r = recvfrom_(s, buf, sizeof buf, MSG_DONTWAIT, NULL, NULL);
        printf("t: device %s send %s recv %s '%s'\n", i ? "any" : "lo", ans(w), ans(r), txt(buf, r));
    }

    /* With no overlay, any:0 has only a port until a device is named. */
    int u = (int)sk(SOCK_DGRAM, 0);
    b = bind_(u, &any, sizeof any);
    int up = port_of(u);
    d = SC(SYS_setsockopt, u, SOL_SOCKET, SO_BINDTODEVICE, "lo", 3);
    a.sin_port = htons((uint16_t)up);
    long w = sendto_(t, "late", 4, 0, &a, sizeof a);
    await(u);
    char buf[16];
    long r = recvfrom_(u, buf, sizeof buf, MSG_DONTWAIT, NULL, NULL);
    printf("t: bind any %s then device lo %s, port kept %d send %s recv %s '%s'\n",
           ans(b), ans(d), up == port_of(u), ans(w), ans(r), txt(buf, r));
    close(u);
    close(s);
    close(t);
}

/* No Nebula here. A wildcard UDP bind receives on loopback and
 * keeps its wildcard name. */
static void wildcard(void)
{
    int s = (int)sk(SOCK_DGRAM, 0), t = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in any = in4("0.0.0.0", P0), local = in4("127.0.0.1", P0);
    long b = bind_(s, &any, sizeof any);
    long dup = bind_(t, &any, sizeof any);
    long clash = bind_(t, &local, sizeof local);
    printf("t: any:%d bind %s, name %s, second wildcard %s, loopback %s\n",
           P0, ans(b), name_of(s, 0), ans(dup), ans(clash));
    long w = sendto_(t, "local", 5, 0, &local, sizeof local);
    await(s);
    char buf[16];
    long r = recvfrom_(s, buf, sizeof buf, MSG_DONTWAIT, NULL, NULL);
    printf("t: loopback to wildcard send %s, recv %s \"%s\", name %s\n",
           ans(w), ans(r), txt(buf, r), name_of(s, 0));
    close(s);
    close(t);

    s = (int)sk(SOCK_DGRAM, 0);
    t = (int)sk(SOCK_DGRAM, 0);
    long o1 = sso(s, SOL_SOCKET, SO_REUSEADDR, 1), o2 = sso(t, SOL_SOCKET, SO_REUSEADDR, 1);
    long b1 = bind_(s, &any, sizeof any), b2 = bind_(t, &any, sizeof any);
    printf("t: wildcard so_reuseaddr %s %s, both bind %s %s\n", ans(o1), ans(o2), ans(b1), ans(b2));
    close(s);
    close(t);
}

/* An ephemeral bind: INADDR_ANY port 0 draws a port at the bind, as
 * Linux does (PEB-1113): getsockname right after it says the drawn
 * port, two sockets differ, and the drawn port is the socket's source
 * port. Only comparisons are printed, never a port's number. */
static void ephemeral(void)
{
    int s = (int)sk(SOCK_DGRAM, 0), t = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in any;
    memset(&any, 0, sizeof any);
    any.sin_family = AF_INET;
    long b1 = bind_(s, &any, sizeof any), b2 = bind_(t, &any, sizeof any);
    int ps = port_of(s), pt = port_of(t);
    printf("t: any:0 %s %s, names %s %s, port drawn %d %d, the two differ %d\n", ans(b1), ans(b2),
           name_of(s, 0), name_of(t, 0), ps != 0, pt != 0, ps != pt);
    /* The drawn port is the source port, and a datagram sent to it
     * arrives: the client binds port 0, reports the port, sends, and
     * the server's view and the reply agree with it. */
    int srv = (int)sk(SOCK_DGRAM, 0), c = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in sa = in4("127.0.0.1", P2);
    long rs = bind_(srv, &sa, sizeof sa);
    long rc = bind_(c, &any, sizeof any);
    int cp = port_of(c);
    printf("t: ephemeral echo: server %s, client %s, name %s\n", ans(rs), ans(rc), name_of(c, 0));
    long w = sendto_(c, "who am i", 8, 0, &sa, sizeof sa);
    await(srv);
    char buf[256];
    struct sockaddr_in from;
    socklen_t fl = sizeof from;
    memset(&from, 0, sizeof from);
    long r = recvfrom_(srv, buf, sizeof buf, 0, &from, &fl);
    printf("t: send %s; the server read %s \"%s\" from %s, the port it saw is the one reported %d\n", ans(w), ans(r),
           txt(buf, r), nm(&from, fl), ntohs(from.sin_port) == cp);
    long w2 = sendto_(srv, "hello back", 10, 0, &from, fl);
    await(c);
    fl = sizeof from;
    memset(&from, 0, sizeof from);
    long r2 = recvfrom_(c, buf, sizeof buf, 0, &from, &fl);
    printf("t: reply %s; the client got back %s \"%s\" from %s\n", ans(w2), ans(r2), txt(buf, r2), nm(&from, fl));
    struct sockaddr_in ca = in4("127.0.0.1", cp);
    long w3 = sendto_(srv, "to the drawn port", 17, 0, &ca, sizeof ca);
    await(c);
    fl = sizeof from;
    long r3 = recvfrom_(c, buf, sizeof buf, 0, &from, &fl);
    printf("t: to the reported port: send %s, recv %s \"%s\", from the server %d\n", ans(w3), ans(r3), txt(buf, r3),
           ntohs(from.sin_port) == P2);
    close(s);
    close(t);
    close(c);
    close(srv);
}

static void echo(void)
{
    int srv = (int)sk(SOCK_DGRAM, 0), cli = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in sa = in4("127.0.0.1", P2), ca = in4("127.0.0.1", 0);
    bind_(srv, &sa, sizeof sa);
    bind_(cli, &ca, sizeof ca);
    int cport = port_of(cli);
    printf("t: echo: server %s, client %s\n", name_of(srv, 0), name_of(cli, 0));
    long w = sendto_(cli, "ping one", 8, 0, &sa, sizeof sa);
    await(srv);
    int pv = pl(srv, 0);
    char buf[256];
    struct sockaddr_in from;
    socklen_t fl = sizeof from;
    memset(&from, 0, sizeof from);
    long r = recvfrom_(srv, buf, sizeof buf, 0, &from, &fl);
    printf("t: sendto %s, poll %#x, recvfrom %s \"%s\" from %s, the client's port %d\n", ans(w), pv, ans(r),
           txt(buf, r), nm(&from, fl), ntohs(from.sin_port) == cport);
    long w2 = sendto_(srv, "pong one", 8, 0, &from, fl);
    await(cli);
    fl = sizeof from;
    memset(&from, 0, sizeof from);
    long r2 = recvfrom_(cli, buf, sizeof buf, 0, &from, &fl);
    printf("t: back: sendto %s, recvfrom %s \"%s\" from %s\n", ans(w2), ans(r2), txt(buf, r2), nm(&from, fl));
    /* Datagrams keep their bounds: two sent, two read, a short buffer
     * cuts one and loses its rest. */
    sendto_(cli, "first", 5, 0, &sa, sizeof sa);
    sendto_(cli, "second datagram", 15, 0, &sa, sizeof sa);
    pause_ms(100);
    long r3 = recvfrom_(srv, buf, 3, 0, NULL, NULL);
    long r4 = recvfrom_(srv, buf + 8, sizeof buf - 8, 0, NULL, NULL);
    printf("t: bounds: a short read %s \"%s\", the next %s \"%s\"\n", ans(r3), txt(buf, r3), ans(r4), txt(buf + 8, r4));
    /* An empty datagram. */
    long w5 = sendto_(cli, "", 0, 0, &sa, sizeof sa);
    await(srv);
    fl = sizeof from;
    long r5 = recvfrom_(srv, buf, sizeof buf, 0, &from, &fl);
    printf("t: empty: sendto %s, recvfrom %s from %s\n", ans(w5), ans(r5), nm(&from, fl));
    /* The source address's length and pointer, after the datagram. */
    sendto_(cli, "len four", 8, 0, &sa, sizeof sa);
    sendto_(cli, "len null", 8, 0, &sa, sizeof sa);
    sendto_(cli, "len neg", 7, 0, &sa, sizeof sa);
    sendto_(cli, "len bad", 7, 0, &sa, sizeof sa);
    sendto_(cli, "addr bad", 8, 0, &sa, sizeof sa);
    pause_ms(100);
    struct sockaddr_in four;
    memset(&four, 0, sizeof four);
    fl = 4;
    long r6 = recvfrom_(srv, buf, sizeof buf, 0, &four, &fl);
    printf("t: addrlen 4: %s \"%s\", len %d, family %d, port %d, address untouched %d\n", ans(r6), txt(buf, r6),
           (int)fl, four.sin_family, ntohs(four.sin_port) == cport, four.sin_addr.s_addr == 0);
    long r7 = recvfrom_(srv, buf, sizeof buf, 0, &from, NULL);
    int neg = -1;
    long r8 = recvfrom_(srv, buf, sizeof buf, 0, &from, &neg);
    long r9 = recvfrom_(srv, buf, sizeof buf, 0, &from, (void *)16);
    fl = sizeof from;
    long r10 = recvfrom_(srv, buf, sizeof buf, 0, (void *)16, &fl);
    long r11 = recvfrom_(srv, buf, sizeof buf, MSG_DONTWAIT, &from, &fl);
    printf("t: addrlen null %s, negative %s, bad %s; address bad %s; then empty %s\n", ans(r7), ans(r8), ans(r9),
           ans(r10), ans(r11));
    /* The destination's refusals. */
    struct sockaddr_in six = sa, un = sa;
    six.sin_family = AF_INET6;
    un.sin_family = AF_UNSPEC;
    printf("t: sendto short %s, family 10 %s, unspec %s, bad pointer %s, too long %s, no address %s\n",
           ans(sendto_(cli, "x", 1, 0, &sa, 8)), ans(sendto_(cli, "x", 1, 0, &six, sizeof six)),
           ans(sendto_(cli, "x", 1, 0, &un, sizeof un)), ans(sendto_(cli, "x", 1, 0, (void *)16, sizeof sa)),
           ans(sendto_(cli, "x", 1, 0, &sa, 4096)), ans(sendto_(cli, "x", 1, 0, NULL, 0)));
    printf("t: send unconnected %s, write unconnected %s\n", ans(SC(SYS_sendto, cli, "x", 1, 0, 0, 0)),
           ans(E(write(cli, "x", 1))));
    static char big[65536];
    printf("t: emsgsize: 65508 %s, 65536 %s\n", ans(sendto_(cli, big, 65508, 0, &sa, sizeof sa)),
           ans(sendto_(cli, big, 65536, 0, &sa, sizeof sa)));
    await(srv);                                      /* the AF_UNSPEC one went: the one to come */
    long dw = recvfrom_(srv, buf, sizeof buf, MSG_DONTWAIT, NULL, NULL);
    long dw2 = recvfrom_(srv, buf, sizeof buf, MSG_DONTWAIT, NULL, NULL);
    printf("t: of them came %s, then %s\n", ans(dw), ans(dw2));
    close(srv);
    close(cli);
}

static void connected(void)
{
    int srv = (int)sk(SOCK_DGRAM, 0), cli = (int)sk(SOCK_DGRAM, 0), other = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in sa = in4("127.0.0.1", P2);
    bind_(srv, &sa, sizeof sa);
    struct sockaddr_in six = sa;
    six.sin_family = AF_INET6;
    printf("t: connect short %s, family 10 %s, bad pointer %s, null %s\n", ans(connect_(cli, &sa, 8)),
           ans(connect_(cli, &six, sizeof six)), ans(connect_(cli, (void *)16, sizeof sa)),
           ans(connect_(cli, NULL, sizeof sa)));
    printf("t: udp connect bad fd %s\n", ans(SC(SYS_connect, 0xffffffffUL, &sa, sizeof sa)));
    long c = SC(SYS_connect, (1UL << 32) | cli, &sa, sizeof sa);
    int cport = port_of(cli);
    printf("t: connect %s, name %s, peer %s\n", ans(c), name_of(cli, 0), name_of(cli, 1));
    long w = SC(SYS_sendto, cli, "via send", 8, 0, 0, 0);
    long w2 = E(write(cli, "via write", 9));
    await(srv);
    char buf[256];
    struct sockaddr_in from;
    socklen_t fl = sizeof from;
    long r = recvfrom_(srv, buf, sizeof buf, 0, &from, &fl);
    long r2 = recvfrom_(srv, buf + 100, sizeof buf - 100, 0, NULL, NULL);
    printf("t: send %s, write %s; the server read %s \"%s\" from the client %d, %s \"%s\"\n", ans(w), ans(w2),
           ans(r), txt(buf, r), ntohs(from.sin_port) == cport, ans(r2), txt(buf + 100, r2));
    /* A connected socket takes datagrams from its peer alone. */
    struct sockaddr_in ca = in4("127.0.0.1", cport);
    long w3 = sendto_(other, "stranger", 8, 0, &ca, sizeof ca);
    pause_ms(100);
    long w4 = sendto_(srv, "from peer", 9, 0, &ca, sizeof ca);
    await(cli);
    long r3 = SC(SYS_recvfrom, cli, buf, sizeof buf, 0, 0, 0);
    long r4 = SC(SYS_recvfrom, cli, buf + 100, sizeof buf - 100, MSG_DONTWAIT, 0, 0);
    printf("t: a stranger's %s, the peer's %s; recv %s \"%s\", then %s\n", ans(w3), ans(w4), ans(r3), txt(buf, r3),
           ans(r4));
    /* sendto with an address on a connected socket goes there. */
    struct sockaddr_in oa = in4("127.0.0.1", 0);
    bind_(other, &oa, sizeof oa);
    oa.sin_port = htons((uint16_t)port_of(other));
    long w6 = sendto_(cli, "elsewhere", 9, 0, &oa, sizeof oa);
    await(other);
    long r6 = recvfrom_(other, buf, sizeof buf, MSG_DONTWAIT, &from, &fl);
    printf("t: sendto elsewhere while connected %s, there %s \"%s\"\n", ans(w6), ans(r6), txt(buf, r6));
    /* MSG_NOSIGNAL, and SIGPIPE's count, on a datagram send. */
    signal(SIGPIPE, on_pipe);
    long w7 = SC(SYS_sendto, cli, "nosig", 5, MSG_NOSIGNAL, 0, 0);
    long w8 = SC(SYS_sendto, cli, "dontwait", 8, MSG_DONTWAIT, 0, 0);
    await(srv);
    long r7 = recvfrom_(srv, buf, sizeof buf, 0, NULL, NULL);
    long r8 = recvfrom_(srv, buf + 100, sizeof buf - 100, 0, NULL, NULL);
    printf("t: msg_nosignal %s, msg_dontwait %s, read %s %s, sigpipes %d\n", ans(w7), ans(w8), ans(r7), ans(r8),
           sigpipes);
    /* connect again elsewhere, then AF_UNSPEC: the peer forgotten. */
    struct sockaddr_in nb = in4("127.0.0.1", P9);
    long c2 = connect_(cli, &nb, sizeof nb);
    printf("t: connect again %s, peer %s, name %s\n", ans(c2), name_of(cli, 1), name_of(cli, 0));
    struct sockaddr_in un;
    memset(&un, 0, sizeof un);
    un.sin_family = AF_UNSPEC;
    long c3 = connect_(cli, &un, sizeof un);
    printf("t: connect unspec %s, peer %s, send %s\n", ans(c3), name_of(cli, 1),
           ans(SC(SYS_sendto, cli, "x", 1, 0, 0, 0)));
    close(srv);
    close(cli);
    close(other);
}

/* sendmsg and recvmsg with msg_name, one iovec, as the system calls. */
static long smsg(int s, const char *b, size_t n, const void *name, socklen_t nl, int fl)
{
    struct iovec iov = { (void *)b, n };
    struct msghdr m;
    memset(&m, 0, sizeof m);
    m.msg_name = (void *)name;
    m.msg_namelen = nl;
    m.msg_iov = &iov;
    m.msg_iovlen = 1;
    return SC(SYS_sendmsg, s, &m, fl);
}

static long rmsg(int s, char *b, size_t n, void *name, socklen_t *nl, int *mflags)
{
    struct iovec iov = { b, n };
    struct msghdr m;
    memset(&m, 0, sizeof m);
    m.msg_name = name;
    m.msg_namelen = *nl;
    m.msg_iov = &iov;
    m.msg_iovlen = 1;
    long r = SC(SYS_recvmsg, s, &m, 0);
    *nl = m.msg_namelen;
    *mflags = m.msg_flags;
    return r;
}

static int queued(int fd)
{
    int n = -1;
    return ioctl(fd, FIONREAD, &n) < 0 ? -errno : n;
}

static void peek(void)
{
    int srv = (int)sk(SOCK_DGRAM | SOCK_NONBLOCK, 0), cli = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in sa = in4("127.0.0.1", P2), src = {0}, from = {0};
    socklen_t sl = sizeof src, fl = sizeof from;
    bind_(srv, &sa, sizeof sa);
    char buf[16] = {0}, full[16] = {0};
    printf("t: FIONREAD udp fresh %d bound %d\n", queued(cli), queued(srv));
    sendto_(cli, "abc", 3, 0, &sa, sizeof sa);
    sendto_(cli, "defgh", 5, 0, &sa, sizeof sa);
    await(srv);
    int first = queued(srv);
    recv(srv, buf, 1, 0);
    await(srv);
    int second = queued(srv);
    recv(srv, buf, sizeof buf, 0);
    printf("t: FIONREAD udp first %d second %d drained %d\n", first, second, queued(srv));
    memset(buf, 0, sizeof buf);
    printf("t: peek empty %s\n", ans(recvfrom_(srv, buf, sizeof buf, MSG_PEEK, NULL, NULL)));
    sendto_(cli, "abcdef", 6, 0, &sa, sizeof sa);
    await(srv);
    long z = recvfrom_(srv, NULL, 0, MSG_PEEK | MSG_TRUNC, &src, &sl);
    long t = recvfrom_(srv, buf, 2, MSG_PEEK | MSG_TRUNC, NULL, NULL);
    printf("t: peek trunc zero %s from %s, two %s [%s], poll %#x\n", ans(z), nm(&src, sl), ans(t), buf, pl(srv, 0));
    long fault = recvfrom_(srv, buf, 2, MSG_PEEK | MSG_TRUNC, (void *)16, &fl);
    printf("t: peek trunc bad source %s\n", ans(fault));
    long p = recvfrom_(srv, buf, 3, MSG_PEEK, NULL, NULL);
    printf("t: peek short bytes [%s]\n", buf);
    long q = recvfrom_(srv, buf, sizeof buf, MSG_PEEK, &src, &sl);
    long r = recvfrom_(srv, full, sizeof full, 0, &from, &fl);
    printf("t: peek short %s, full %s [%s], recv %s [%s], same source %d\n", ans(p), ans(q), buf, ans(r),
           full, sl == fl && src.sin_addr.s_addr == from.sin_addr.s_addr && src.sin_port == from.sin_port &&
           ntohs(from.sin_port) == port_of(cli));

    sendto_(cli, "abcdef", 6, 0, &sa, sizeof sa);
    await(srv);
    memset(buf, 0, sizeof buf);
    struct iovec v[] = {{buf, 1}, {buf + 1, 2}};
    struct msghdr m = {.msg_name = &from, .msg_namelen = sizeof from, .msg_iov = v};
    z = SC(SYS_recvmsg, srv, &m, MSG_PEEK | MSG_TRUNC);
    printf("t: recvmsg peek zero %s flags %#x from %s\n", ans(z), m.msg_flags, nm(&from, m.msg_namelen));
    m.msg_iovlen = 2;
    p = SC(SYS_recvmsg, srv, &m, MSG_PEEK);
    printf("t: recvmsg peek %s [%s] flags %#x\n", ans(p), buf, m.msg_flags);
    memset(buf, 0, sizeof buf);
    p = SC(SYS_recvmsg, srv, &m, MSG_PEEK | MSG_TRUNC);
    printf("t: recvmsg peek trunc %s [%s] flags %#x\n", ans(p), buf, m.msg_flags);
    memset(buf, 0, sizeof buf);
    r = SC(SYS_recvmsg, srv, &m, MSG_TRUNC);
    printf("t: recvmsg trunc %s [%s] flags %#x\n", ans(r), buf, m.msg_flags);

    sendto_(cli, "abcdef", 6, 0, &sa, sizeof sa);
    await(srv);
    memset(buf, 0, sizeof buf);
    t = recvfrom_(srv, buf, 2, MSG_TRUNC, NULL, NULL);
    sendto_(cli, "abcd", 4, 0, &sa, sizeof sa);
    await(srv);
    z = recvfrom_(srv, NULL, 0, MSG_TRUNC, NULL, NULL);
    printf("t: recvfrom trunc %s [%s], zero %s, after %s\n", ans(t), buf, ans(z),
           ans(recvfrom_(srv, NULL, 0, MSG_PEEK, NULL, NULL)));
    close(cli);
    close(srv);
}

static void messages(void)
{
    int srv = (int)sk(SOCK_DGRAM, 0), cli = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in sa = in4("127.0.0.1", P2), ca = in4("127.0.0.1", 0);
    bind_(srv, &sa, sizeof sa);
    bind_(cli, &ca, sizeof ca);
    int cport = port_of(cli);
    long w = smsg(cli, "by sendmsg", 10, &sa, sizeof sa, 0);
    await(srv);
    char buf[256];
    struct sockaddr_in from;
    memset(&from, 0, sizeof from);
    socklen_t nl = sizeof from;
    int mf = -1;
    long r = rmsg(srv, buf, sizeof buf, &from, &nl, &mf);
    printf("t: sendmsg %s, recvmsg %s \"%s\" from %s, the client's port %d, flags %#x\n", ans(w), ans(r),
           txt(buf, r), nm(&from, nl), ntohs(from.sin_port) == cport, mf);
    smsg(cli, "a datagram cut short", 20, &sa, sizeof sa, 0);
    smsg(cli, "no name", 7, &sa, sizeof sa, 0);
    smsg(cli, "short name", 10, &sa, sizeof sa, 0);
    pause_ms(100);
    nl = sizeof from;
    long r2 = rmsg(srv, buf, 5, &from, &nl, &mf);
    printf("t: recvmsg into 5: %s \"%s\", flags %#x\n", ans(r2), txt(buf, r2), mf);
    nl = 99;
    long r3 = rmsg(srv, buf, sizeof buf, NULL, &nl, &mf);
    printf("t: recvmsg no name: %s \"%s\", namelen %d\n", ans(r3), txt(buf, r3), (int)nl);
    memset(&from, 0, sizeof from);
    nl = 2;
    long r4 = rmsg(srv, buf, sizeof buf, &from, &nl, &mf);
    printf("t: recvmsg namelen 2: %s \"%s\", namelen %d, family %d, port untouched %d\n", ans(r4), txt(buf, r4),
           (int)nl, from.sin_family, from.sin_port == 0);
    struct sockaddr_in six = sa;
    six.sin_family = AF_INET6;
    printf("t: sendmsg short name %s, family 10 %s, bad name %s, no name %s\n", ans(smsg(cli, "x", 1, &sa, 8, 0)),
           ans(smsg(cli, "x", 1, &six, sizeof six, 0)), ans(smsg(cli, "x", 1, (void *)16, sizeof sa, 0)),
           ans(smsg(cli, "x", 1, NULL, 0, 0)));
    close(srv);
    close(cli);
}

/* A datagram crosses the wire, page and iovec boundaries intact. */
static void large(void)
{
    static unsigned char data[65508], got[65508];
    int srv = (int)sk(SOCK_DGRAM | SOCK_NONBLOCK, 0), cli = (int)sk(SOCK_DGRAM, 0);
    struct sockaddr_in sa = in4("127.0.0.1", P2);
    bind_(srv, &sa, sizeof sa);
    for (size_t i = 0; i < sizeof data; i++)
        data[i] = (unsigned char)(i * 31 + i / 251);
    const int sizes[] = { 2024, 2025, 4096, 4097, 16384, 65507 };
    for (size_t i = 0; i < sizeof sizes / sizeof sizes[0]; i++) {
        int n = sizes[i];
        long w = sendto_(cli, data, n, 0, &sa, sizeof sa);
        if (w == n)
            await(srv);
        struct sockaddr_in from = { 0 };
        socklen_t fl = sizeof from;
        memset(got, 0, sizeof got);
        long r = recvfrom_(srv, got, sizeof got, 0, &from, &fl);
        uint32_t sum = 0;
        for (long j = 0; j < r; j++)
            sum = sum * 33 + got[j];
        printf("t: udp %d: sendto %s, recvfrom %s, source %d, equal %d, sum %u\n",
               n, ans(w), ans(r), fl == sizeof from && ntohs(from.sin_port) == port_of(cli),
               r == n && memcmp(data, got, n) == 0, sum);
    }
    connect_(cli, &sa, sizeof sa);
    struct iovec out[] = { { data, 4093 }, { data + 4093, 61414 } };
    struct iovec in[] = { { got, 111 }, { got + 111, 65396 } };
    struct msghdr tx = { .msg_iov = out, .msg_iovlen = 2 };
    struct msghdr rx = { .msg_iov = in, .msg_iovlen = 2 };
    const char *ops[] = { "write/read", "writev/readv", "sendmsg/recvmsg" };
    for (int i = 0; i < 3; i++) {
        memset(got, 0, sizeof got);
        long w = i == 0 ? E(write(cli, data, 65507)) :
                 i == 1 ? E(writev(cli, out, 2)) : SC(SYS_sendmsg, cli, &tx, 0);
        if (w == 65507)
            await(srv);
        long r = i == 0 ? E(read(srv, got, sizeof got)) :
                 i == 1 ? E(readv(srv, in, 2)) : SC(SYS_recvmsg, srv, &rx, 0);
        printf("t: udp %s: %s, %s, equal %d, flags %#x\n", ops[i], ans(w), ans(r),
               r == 65507 && memcmp(data, got, 65507) == 0, rx.msg_flags);
    }
    long w = E(write(cli, data, 16384));
    if (w == 16384)
        await(srv);
    int flags;
    socklen_t fl = 0;
    memset(got, 0, 100);
    long r = rmsg(srv, (char *)got, 100, NULL, &fl, &flags);
    long next = E(read(srv, got + 100, 1));
    printf("t: udp cut: %s, %s, equal %d, flags %#x, next %s\n", ans(w), ans(r),
           r == 100 && memcmp(data, got, 100) == 0, flags, ans(next));
    /* MSG_PEEK and MSG_TRUNC across a 65507-byte datagram (zero room,
     * truncated > 2048 B, multi-iovec recvmsg, then full drain). */
    long wp = E(write(cli, data, 65507));
    if (wp == 65507)
        await(srv);
    struct sockaddr_in pfrom = { 0 };
    socklen_t pfl = sizeof pfrom;
    long p0 = recvfrom_(srv, NULL, 0, MSG_PEEK | MSG_TRUNC, &pfrom, &pfl);
    memset(got, 0, sizeof got);
    long p1 = recvfrom_(srv, got, 5000, MSG_PEEK | MSG_TRUNC, NULL, NULL);
    int p1_ok = memcmp(data, got, 5000) == 0 && got[5000] == 0;
    struct iovec pin[] = { { got, 2000 }, { got + 2000, 3000 } };
    struct msghdr pm = { .msg_iov = pin, .msg_iovlen = 2 };
    memset(got, 0, sizeof got);
    long p2 = SC(SYS_recvmsg, srv, &pm, MSG_PEEK | MSG_TRUNC);
    int p2_ok = memcmp(data, got, 5000) == 0 && got[5000] == 0;
    memset(got, 0, sizeof got);
    long p3 = recvfrom_(srv, got, sizeof got, 0, NULL, NULL);
    long p4 = E(read(srv, got, 1));
    printf("t: udp large peek: send %s, zero %s src %d, cut %s ok %d, msg %s ok %d mf %#x, full %s eq %d, next %s\n",
           ans(wp), ans(p0), pfl == sizeof pfrom && ntohs(pfrom.sin_port) == port_of(cli),
           ans(p1), p1_ok, ans(p2), p2_ok, pm.msg_flags,
           ans(p3), p3 == 65507 && memcmp(data, got, 65507) == 0, ans(p4));
    /* A good first page and a fault on the second must send nothing. */
    char *base = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED || munmap(base + 4096, 4096) != 0) {
        printf("t: udp late fault setup failed\n");
    } else {
        memset(base, 1, 4096);
        struct iovec fault[] = { { base, 4096 }, { base + 4096, 4096 } };
        long bad = SC(SYS_write, cli, base, 8192);
        long badv = SC(SYS_writev, cli, fault, 2);
        printf("t: udp late fault: write %s, writev %s, next %s\n",
               ans(bad), ans(badv), ans(E(read(srv, got, 1))));
        munmap(base, 4096);
    }
    out[1].iov_len++;
    long w1 = E(write(cli, data, sizeof data));
    long w2 = E(writev(cli, out, 2));
    long w3 = SC(SYS_sendmsg, cli, &tx, 0);
    printf("t: udp 65508: write %s, writev %s, sendmsg %s, next %s\n",
           ans(w1), ans(w2), ans(w3), ans(E(read(srv, got, 1))));
    close(srv);
    close(cli);
}

static void tcp_options(void)
{
    int s = (int)sk(SOCK_STREAM, 0);
    static const struct { int level, opt, value; } cases[] = {
        { IPPROTO_TCP, TCP_NODELAY, 1 }, { SOL_SOCKET, SO_KEEPALIVE, 1 },
        { IPPROTO_TCP, TCP_KEEPIDLE, 32767 }, { IPPROTO_TCP, TCP_KEEPINTVL, 32767 },
        { IPPROTO_TCP, TCP_KEEPCNT, 127 }, { SOL_SOCKET, SO_REUSEPORT, 1 },
        { SOL_SOCKET, SO_SNDBUF, 8192 }, { SOL_SOCKET, SO_RCVBUF, 16384 },
        { SOL_SOCKET, SO_SNDBUF, 1 }, { SOL_SOCKET, SO_RCVBUF, 1 },
        { SOL_SOCKET, SO_SNDBUF, 1 << 24 }, { SOL_SOCKET, SO_RCVBUF, 1 << 24 },
    };
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
        int level = cases[i].level, opt = cases[i].opt, v = cases[i].value;
        long r = sso(s, level, opt, v);
        printf("t: tcp option %d/%d set %d %s, get %ld\n", level, opt, v, ans(r), gso(s, level, opt));
        if (level == IPPROTO_TCP && opt != TCP_NODELAY) {
            long low = sso(s, level, opt, 0);
            long high = sso(s, level, opt, v + 1);
            printf("t: tcp keep %d low %s high %s unchanged %ld\n", opt, ans(low), ans(high), gso(s, level, opt));
        }
    }
    struct linger l = { 1, 3 }, got = { 0 };
    socklen_t n = sizeof got;
    long a = E(setsockopt(s, SOL_SOCKET, SO_LINGER, &l, sizeof l));
    long b = E(getsockopt(s, SOL_SOCKET, SO_LINGER, &got, &n));
    printf("t: tcp linger %s %s len %u on %d sec %d short %s\n", ans(a), ans(b), n, got.l_onoff,
           got.l_linger, ans(sso(s, SOL_SOCKET, SO_LINGER, 1)));
    for (int opt = SO_RCVTIMEO; opt <= SO_SNDTIMEO; opt++) {
        struct timeval tv = { 1, 100000 }, out = { 0 };
        n = sizeof out;
        a = E(setsockopt(s, SOL_SOCKET, opt, &tv, sizeof tv));
        b = E(getsockopt(s, SOL_SOCKET, opt, &out, &n));
        tv.tv_usec = 1000000;
        long bad = E(setsockopt(s, SOL_SOCKET, opt, &tv, sizeof tv));
        printf("t: tcp timeout %d %s %s len %u sec %ld usec %ld bad %s short %s\n",
               opt, ans(a), ans(b), n, (long)out.tv_sec, (long)out.tv_usec, ans(bad), ans(sso(s, SOL_SOCKET, opt, 1)));
    }
    close(s);
    s = (int)sk(SOCK_DGRAM, 0);
    struct timeval timeout = { 0, 100000 };
    long set = E(setsockopt(s, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof timeout));
    char buf;
    long timed = E(recv(s, &buf, 1, 0));
    printf("t: udp timeout set %s recv %s\n", ans(set), ans(timed));
    close(s);
}

static int tcp_dial(int port)
{
    int s = (int)sk(SOCK_STREAM | SOCK_NONBLOCK, 0);
    struct sockaddr_in addr = in4("127.0.0.1", port);
    long c = connect_(s, &addr, sizeof addr);
    struct pollfd p = { .fd = s, .events = POLLOUT };
    long r = E(poll(&p, 1, 5000));
    long err = gso(s, SOL_SOCKET, SO_ERROR);
    printf("t: tcp port %d in progress %d poll %ld out %d error %ld cleared %ld\n",
           port, c == -EINPROGRESS, r, !!(p.revents & POLLOUT), err, gso(s, SOL_SOCKET, SO_ERROR));
    return s;
}

/* Linux accepts locally. On Punix netd's one-shot loopback echo
 * supplies the peer. */
static void tcp_peek(void)
{
    close(tcp_dial(P9));
    int listener = -1, peer = -1;
    if (!ours) {
        struct sockaddr_in addr = in4("127.0.0.1", 19090);
        listener = (int)sk(SOCK_STREAM, 0);
        bind_(listener, &addr, sizeof addr);
        listen(listener, 1);
    }
    int s = tcp_dial(19090);
    if (!ours)
        peer = accept(listener, NULL, NULL);
    fcntl(s, F_SETFL, 0);
    struct timeval tv = { 0, 100000 };
    long set = E(setsockopt(s, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv));
    char a[6] = { 0 }, b[6] = { 0 }, c[6] = { 0 };
    long empty = E(recv(s, a, 5, MSG_PEEK | MSG_DONTWAIT));
    struct timespec start, end;
    clock_gettime(CLOCK_MONOTONIC, &start);
    long timeout = E(read(s, a, 5));
    clock_gettime(CLOCK_MONOTONIC, &end);
    long elapsed = (end.tv_sec - start.tv_sec) * 1000000000L + end.tv_nsec - start.tv_nsec;
    long timed_recv = E(recv(s, a, 5, 0));
    printf("t: tcp empty peek %s timeout set %s read %s waited %d recv %s\n",
           ans(empty), ans(set), ans(timeout), elapsed >= 90000000L, ans(timed_recv));
    tv.tv_sec = 3;
    setsockopt(s, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
    long sent = E(write(s, "hello", 5));
    if (!ours) {
        char data[5];
        if (read(peer, data, 5) == 5)
            write(peer, data, 5);
    }
    long first = E(recv(s, a, 5, MSG_PEEK));
    struct iovec iov[] = { { b, 2 }, { b + 2, 3 } };
    struct msghdr msg = { .msg_iov = iov, .msg_iovlen = 2 };
    long second = E(recvmsg(s, &msg, MSG_PEEK));
    long consumed = E(read(s, c, 5));
    empty = E(recv(s, a, 5, MSG_PEEK | MSG_DONTWAIT));
    printf("t: tcp sent %ld peek %ld %s recvmsg %ld %s read %ld %s empty %s\n",
           sent, first, a, second, b, consumed, c, ans(empty));
    shutdown(s, SHUT_WR);
    if (!ours) {
        close(peer);
        close(listener);
    }
    long eof = E(recv(s, a, 5, MSG_PEEK));
    long again = E(recv(s, b, 5, MSG_PEEK | MSG_DONTWAIT));
    printf("t: tcp eof peek %s again %s read %s\n", ans(eof), ans(again), ans(E(read(s, c, 5))));
    close(s);
}

static volatile sig_atomic_t usr1_count;
static void usr1_handler(int sig) { (void)sig; usr1_count++; }

struct large_ctx {
    int fd;
    const unsigned char *data;
    size_t len;
    pthread_t reader;
    volatile int done;
};

static void *large_sender(void *arg)
{
    struct large_ctx *c = arg;
    size_t off = 0;
    while (off < c->len) {
        long w = send(c->fd, c->data + off, c->len - off, MSG_NOSIGNAL);
        if (w <= 0)
            break;
        off += (size_t)w;
    }
    close(c->fd);
    return NULL;
}

static void *large_signaler(void *arg)
{
    struct large_ctx *c = arg;
    while (!c->done) {
        pthread_kill(c->reader, SIGUSR1);
        struct timespec ts = { 0, 1000000 };
        nanosleep(&ts, NULL);
    }
    return NULL;
}

/* One send, no FIN to make poll readable and no later payload
 * to hide a lost prefix. Cross both chunk and iovec boundaries. */
static void tcp_faults(int l, struct sockaddr_in *a, unsigned char *data, unsigned char *buf)
{
    unsigned char *page = mmap(NULL, 8192, PROT_READ | PROT_WRITE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (page == MAP_FAILED || munmap(page + 4096, 4096)) {
        printf("t: tcp fault mapping failed\n");
        return;
    }
    enum { RECV, RECVFROM, READ, READV, RECVMSG, PEEK, PEEKMSG, NOPS };
    const char *names[] = { "recv", "recvfrom", "read", "readv", "recvmsg", "peek", "peekmsg" };
    int sizes[] = { 0, 100, 300 };
    for (int op = 0; op < NOPS; op++) {
        for (int i = 0; i < 3; i++) {
            int n = sizes[i];
            int c = socket(AF_INET, SOCK_STREAM, 0);
            int s = connect(c, (struct sockaddr *)a, sizeof *a) ? -1 : accept(l, NULL, NULL);
            struct timeval tv = { 1, 0 };
            setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
            int ok = send(s, data, 1024, MSG_NOSIGNAL) == 1024;
            unsigned char *bad = page + 4096 - n;
            struct iovec v[] = { { bad, n }, { page + 4096, 1024 - n } };
            struct msghdr msg = { .msg_iov = v, .msg_iovlen = 2 };
            struct sockaddr_in peer;
            socklen_t len = sizeof peer;
            long r = E(op == RECVFROM ? recvfrom(c, bad, 1024, 0, (struct sockaddr *)&peer, &len) :
                       op == READ ? read(c, bad, 1024) :
                       op == READV ? readv(c, v, 2) :
                       op == RECVMSG || op == PEEKMSG ? recvmsg(c, &msg, op == PEEKMSG ? MSG_PEEK : 0) :
                       recv(c, bad, 1024, op == PEEK ? MSG_PEEK : 0));
            struct pollfd p = { c, POLLIN, 0 };
            int ready = poll(&p, 1, 0) == 1 && (p.revents & POLLIN);
            memset(buf, 0, 1024);
            long got = E(recv(c, buf, 1024, MSG_DONTWAIT));
            ok &= got == 1024 && !memcmp(data, buf, 1024);
            printf("t: tcp fault %s %d %s ready %d got %ld intact %d\n",
                   names[op], n, ans(r), ready, got, ok);
            close(c);
            close(s);
        }
    }

    /* A second fault, a peek and a short read all start at the
     * saved head, even with newer bytes waiting at the daemon. */
    int c = socket(AF_INET, SOCK_STREAM, 0);
    int s = connect(c, (struct sockaddr *)a, sizeof *a) ? -1 : accept(l, NULL, NULL);
    struct timeval tv = { 1, 0 };
    setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
    int ok = send(s, data, 1024, MSG_NOSIGNAL) == 1024 &&
             E(read(c, page + 4096, 1024)) == -EFAULT &&
             send(s, data + 1024, 100, MSG_NOSIGNAL) == 100 &&
             E(recv(c, page + 4096 - 300, 512, 0)) == -EFAULT &&
             recv(c, buf, 1024, MSG_PEEK) == 1024 && !memcmp(data, buf, 1024);
    /* The second send may still be travelling through loopback. */
    int total = queued(c);
    for (int i = 0; total == 1024 && i < 200; i++) {
        pause_ms(5);
        total = queued(c);
    }
    memset(buf, 0, 1124);
    ok &= read(c, buf, 300) == 300;
    int left = queued(c);
    ok &= recv(c, buf + 300, 724, 0) == 724 &&
          read(c, buf + 1024, 100) == 100 && !memcmp(data, buf, 1124);
    printf("t: FIONREAD tcp after fault %d short read %d drained %d\n", total, left, queued(c));
    printf("t: tcp fault FIFO %d\n", ok);
    close(c);
    close(s);

    /* Sample just the close. The retained stage is one frame
     * (word 10). netd can fault in user pages while taking CLOSE. */
    int nul = open("/dev/null", O_RDONLY);
    int freed = 0;
    for (int attempt = 0; attempt < FRAME_TRIES; attempt++) {
        unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
        c = socket(AF_INET, SOCK_STREAM, 0);
        s = connect(c, (struct sockaddr *)a, sizeof *a) ? -1 : accept(l, NULL, NULL);
        setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
        ok = send(s, data, 1024, MSG_NOSIGNAL) == 1024 &&
             E(recv(c, page + 4096, 1024, 0)) == -EFAULT;
        if (ours)
            ok &= frame_words_quiet(nul, before) == 0;
        ok &= close(c) == 0;
        if (ours)
            ok &= frame_words_quiet(nul, after) == 0;
        close(s);
        if (!ok)
            break;
        if (ours && units_born(before, after))
            continue;
        freed = !ours || (before[10] == after[10] + 1 &&
                          frames_loose(after) + (long)after[6] ==
                          frames_loose(before) + (long)before[6] + 1);
        break;
    }
    printf("t: tcp fault close freed %d\n", freed);
    close(nul);
    munmap(page, 4096);
}

/* A single send can empty netd's receive queue into the reader's
 * stage. Keep the peer open through the first read in half the cases
 * so a FIN cannot supply readiness for the rest of that stage. */
static void tcp_bursts(void)
{
    static unsigned char data[65536], buf[65536];
    for (size_t i = 0; i < sizeof data; i++)
        data[i] = (i * 37 + i / 256) & 255;
    int l = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in a = in4("127.0.0.1", 0);
    socklen_t len = sizeof a;
    int fresh = queued(l);
    if (bind(l, (struct sockaddr *)&a, len) || listen(l, 4) ||
        getsockname(l, (struct sockaddr *)&a, &len)) {
        printf("t: tcp burst listener failed\n");
        close(l);
        return;
    }
    printf("t: FIONREAD tcp fresh %d listener %d bad %ld\n", fresh, queued(l), SC(SYS_ioctl, l, FIONREAD, NULL));
    enum { RECV, READ, READV, RECVMSG, PEEK, PEEKMSG, NOPS };
    const char *ops[NOPS] = { "recv", "read", "readv", "recvmsg", "peek", "peekmsg" };
    for (int fin = 0; fin <= 1; fin++) {
        for (int op = 0; op < NOPS; op++) {
            int c = socket(AF_INET, SOCK_STREAM, 0);
            int s = connect(c, (struct sockaddr *)&a, len) ? -1 : accept(l, NULL, NULL);
            int n = op == READ ? 4096 : 1024;
            long sent = send(s, data, n, MSG_NOSIGNAL);
            if (fin)
                close(s);
            struct timeval tv = { 1, 0 };
            setsockopt(c, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
            memset(buf, 0, sizeof buf);
            struct iovec v[] = {
                { buf, 100 }, { buf + 100, 200 }, { buf + 300, 300 }, { buf + 600, n - 600 }
            };
            struct msghdr msg = { .msg_iov = v, .msg_iovlen = 4 };
            /* A peek fault after one good chunk must leave every byte
             * available to the next call. */
            int ok = sent == n;
            if (op == PEEK) {
                struct iovec bad[] = { { buf, 256 }, { (void *)16, n - 256 } };
                struct msghdr fault = { .msg_iov = bad, .msg_iovlen = 2 };
                long r = E(recvmsg(c, &fault, MSG_PEEK));
                ok &= r == -EFAULT && !memcmp(buf, data, 256);
                memset(buf, 0, sizeof buf);
            }
            long first = op == READ ? read(c, buf, n) :
                         op == READV ? readv(c, v, 4) :
                         op == RECVMSG ? recvmsg(c, &msg, 0) :
                         op == PEEKMSG ? recvmsg(c, &msg, MSG_PEEK) :
                         recv(c, buf, n, op == PEEK ? MSG_PEEK : 0);
            if (!fin)
                close(s);
            ok &= first > 0 && first <= n && !memcmp(buf, data, first);
            int is_peek = op == PEEK || op == PEEKMSG;
            long total = is_peek ? 0 : first;
            if (is_peek) {
                ok &= first == n;
                memset(buf, 0, sizeof buf);
            }
            long next = -1;
            while (total >= 0 && total < n) {
                next = recv(c, buf + total, n - total, 0);
                if (next <= 0)
                    break;
                total += next;
            }
            ok &= total == n && !memcmp(buf, data, n) && read(c, buf, 1) == 0;
            printf("t: tcp burst %s %d close %d ok %d\n", ops[op], n, fin, ok);
            if (!ok)
                printf("t: burst sent %ld first %ld next %ld total %ld\n", sent, first, next, total);
            close(c);
        }
    }

    tcp_faults(l, &a, data, buf);

    /* 64 KiB stream transfer compared byte-for-byte with SIGUSR1 arriving
     * between chunks. */
    {
        struct sigaction sa = { .sa_handler = usr1_handler };
        sigemptyset(&sa.sa_mask);
        sigaction(SIGUSR1, &sa, NULL);
        usr1_count = 0;
        int c = socket(AF_INET, SOCK_STREAM, 0);
        int s = connect(c, (struct sockaddr *)&a, len) ? -1 : accept(l, NULL, NULL);
        struct large_ctx ctx = { .fd = s, .data = data, .len = sizeof data, .reader = pthread_self(), .done = 0 };
        pthread_t th_send, th_sig;
        pthread_create(&th_sig, NULL, large_signaler, &ctx);
        while (!usr1_count) {
            struct timespec ts = { 0, 1000000 };
            nanosleep(&ts, NULL);
        }
        pthread_create(&th_send, NULL, large_sender, &ctx);
        memset(buf, 0, sizeof buf);
        size_t total = 0;
        while (total < sizeof buf) {
            size_t want = sizeof buf - total;
            if (want > 2048)
                want = 2048;
            long r = recv(c, buf + total, want, 0);
            if (r < 0 && errno == EINTR)
                continue;
            if (r <= 0)
                break;
            total += (size_t)r;
        }
        ctx.done = 1;
        pthread_join(th_send, NULL);
        pthread_join(th_sig, NULL);
        int ok = total == sizeof data && !memcmp(buf, data, sizeof data) &&
                 read(c, buf, 1) == 0 && usr1_count > 0;
        printf("t: tcp 64k signal content ok %d\n", ok);
        close(c);
    }

    /* UDP and AF_UNIX (stream + datagram) >256-byte bursts via 4-buffer
     * recvmsg and MSG_PEEK: verify none share the truncation bug. */
    {
        int u1 = socket(AF_INET, SOCK_DGRAM, 0), u2 = socket(AF_INET, SOCK_DGRAM, 0);
        struct sockaddr_in ua = in4("127.0.0.1", 0);
        socklen_t ulen = sizeof ua;
        int uok = !bind(u1, (struct sockaddr *)&ua, ulen) &&
                  !getsockname(u1, (struct sockaddr *)&ua, &ulen) &&
                  sendto(u2, data, 1024, 0, (struct sockaddr *)&ua, ulen) == 1024;
        memset(buf, 0, 1024);
        struct iovec v[] = {
            { buf, 100 }, { buf + 100, 200 }, { buf + 300, 300 }, { buf + 600, 424 }
        };
        struct msghdr m = { .msg_iov = v, .msg_iovlen = 4 };
        uok &= recvmsg(u1, &m, MSG_PEEK) == 1024 && !memcmp(buf, data, 1024);
        memset(buf, 0, 1024);
        uok &= recvmsg(u1, &m, 0) == 1024 && !memcmp(buf, data, 1024);
        close(u1);
        close(u2);

        int xs[2], xd[2];
        int xok = !socketpair(AF_UNIX, SOCK_STREAM, 0, xs) &&
                  send(xs[0], data, 1024, 0) == 1024;
        memset(buf, 0, 1024);
        long xr = recvmsg(xs[1], &m, 0);
        xok &= xr == 1024 && !memcmp(buf, data, 1024);
        close(xs[0]);
        close(xs[1]);

        xok &= !socketpair(AF_UNIX, SOCK_DGRAM, 0, xd) &&
               send(xd[0], data, 1024, 0) == 1024;
        memset(buf, 0, 1024);
        xok &= recvmsg(xd[1], &m, 0) == 1024 && !memcmp(buf, data, 1024);
        close(xd[0]);
        close(xd[1]);
        printf("t: udp and unix 1024 bursts ok %d %d\n", uok, xok);
    }
    close(l);
}

static void streams(void)
{
    int s = (int)sk(SOCK_STREAM, 0);
    printf("t: tcp fresh: name %s, peer %s\n", name_of(s, 0), name_of(s, 1));
    struct sockaddr_in a = in4("127.0.0.1", 0);
    long b = bind_(s, &a, sizeof a);
    printf("t: tcp bind %s, name %s, peer %s\n", ans(b), name_of(s, 0), name_of(s, 1));
    struct sockaddr_in nb = in4("127.0.0.1", P9);
    printf("t: tcp connect bad fd %s\n", ans(SC(SYS_connect, 0xffffffffUL, &nb, sizeof nb)));
    long c = SC(SYS_connect, (1UL << 32) | s, &nb, sizeof nb);
    printf("t: tcp connect to nobody %s\n", ans(c));
    close(s);
}

static void others(void)
{
    int fd = open("/dev/null", O_RDWR);
    struct sockaddr_in a = in4("127.0.0.1", 0);
    socklen_t l = sizeof a;
    printf("t: not a socket: bind %s, getsockname %s, getpeername %s\n", ans(bind_(fd, &a, sizeof a)),
           ans(gsn(fd, &a, &l)), ans(gpn(fd, &a, &l)));
    printf("t: no descriptor: bind %s, getsockname %s, getpeername %s\n", ans(bind_(99, &a, sizeof a)),
           ans(gsn(99, &a, &l)), ans(gpn(99, &a, &l)));
    close(fd);
    int s = (int)sk(SOCK_DGRAM, 0);
    bind_(s, &a, sizeof a);
    int neg = -1, four = 4;
    struct sockaddr_in got;
    memset(&got, 0, sizeof got);
    long r1 = gsn(s, &got, &four);
    printf("t: getsockname len 4: %s, len %d, family %d, port untouched %d\n", ans(r1), four, got.sin_family,
           got.sin_port == 0);
    l = sizeof a;
    printf("t: getsockname len negative %s, len bad %s, null %s, address bad %s\n", ans(gsn(s, &got, &neg)),
           ans(gsn(s, &got, (void *)16)), ans(gsn(s, &got, NULL)), ans(gsn(s, (void *)16, &l)));
    l = sizeof a;
    printf("t: getpeername unconnected, address bad %s\n", ans(gpn(s, (void *)16, &l)));
    close(s);
}

static void socket_nonblock(int type)
{
    int fd = socket(AF_INET, type, 0);
    struct stat a = {0}, b = {0};
    long r = SC(SYS_newfstatat, fd, "", &a, AT_EMPTY_PATH);
    printf("t: empty %s stat %ld mode %o same %d access",
           type == SOCK_STREAM ? "tcp" : "udp", r, a.st_mode,
           !r && !SC(SYS_fstat, fd, &b) && !memcmp(&a, &b, sizeof a));
    for (int mode = 0; mode <= 8; mode++)
        printf(" %ld", SC(SYS_faccessat2, fd, "", mode, AT_EMPTY_PATH));
    printf("\n");
    static const int values[] = { 1, 0, -1, 42, 0 };
    for (int i = 0; i < 5; i++) {
        int r = ioctl(fd, FIONBIO, &values[i]);
        int flags = fcntl(fd, F_GETFL);
        printf("t: FIONBIO %s %d result %d nonblock %d\n",
               type == SOCK_STREAM ? "tcp" : "udp", values[i], r,
               flags < 0 ? -1 : !!(flags & O_NONBLOCK));
    }
    close(fd);
}

int main(void)
{
    struct utsname u;
    setvbuf(stdout, NULL, _IOLBF, 0);
    ours = uname(&u) == 0 && strcmp(u.sysname, "Punix") == 0;
    if (ours)
        start_netd();
    else
        lo_up();
    socket_nonblock(SOCK_STREAM);
    socket_nonblock(SOCK_DGRAM);
    creation();
    binds();
    devices();
    wildcard();
    ephemeral();
    echo();
    connected();
    messages();
    peek();
    large();
    streams();
    tcp_options();
    tcp_peek();
    tcp_bursts();
    others();
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
