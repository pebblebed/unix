/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md) of epoll
 * (PLAN.md, n1d): epoll_create1, epoll_ctl, epoll_pwait and
 * epoll_wait over pipes and eventfds. Hosted C against musl 1.2.5,
 * run as init on the reference kernel and on this one; it needs no
 * typed input. In order: making the descriptor and its flags; every
 * error epoll_ctl and the waits answer; level-triggered and
 * edge-triggered readiness of a pipe's read end, of an eventfd and
 * of a pipe's write end; hang-up and error, asked for or not;
 * EPOLLRDHUP on a pipe; the timeouts and a wait another thread's
 * write ends; the signal-set argument; more ready than maxevents; a
 * registered descriptor closed, and closed with a duplicate left;
 * poll on the epoll descriptor; two threads waiting on one epoll;
 * two threads on one epoll with edge-triggered registrations under
 * repeated events, as counts; one thread waiting while another
 * closes a pipe, makes a new one on the same descriptor and adds it,
 * as counts; a descriptor closed and its number opened again, its
 * epoll_ctl answers and a waiter's event; a full list of closed
 * registrations and as many new ones added; and last an epoll inside
 * another. Two things this
 * kernel answers otherwise than Linux, as syscall/ABI.md says, are a
 * line each that is true when the kernel it runs on (uname) answers
 * as it documents: a registration after its descriptor is closed
 * with a duplicate left open, and the nesting.
 *
 * Every wait is printed as its count and its events sorted by their
 * data, each as data:events in hex, so the order a kernel returns
 * them in is not compared. Where more are ready than maxevents the
 * choice is the kernel's too: there the line says only that what
 * came back was distinct and registered. Built with -DORDER the
 * program also prints the order as returned ("t: ep ORDER" lines),
 * for a look at the reference kernel's rotation; the harness's build
 * does not. One "t: " line per fact; each line computes its facts
 * before printing them. It ends by sleeping, so neither kernel has
 * an init exit to react to. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <sys/utsname.h>
#include <unistd.h>

#define DA 0xa1a2a3a4a5a6a7a8ull
#define DB 0xb1b2b3b4b5b6b7b8ull
#define DC 0xc1c2c3c4c5c6c7c8ull
#define DD 0xd1d2d3d4d5d6d7d8ull
#define DE 0xe1e2e3e4e5e6e7e8ull

static const char *en(int e)
{
    static char other[4][24];
    static int k;
    switch (e) {
    case 0: return "0";
    case EAGAIN: return "EAGAIN";
    case EINVAL: return "EINVAL";
    case EBADF: return "EBADF";
    case EFAULT: return "EFAULT";
    case ENOSYS: return "ENOSYS";
    case EINTR: return "EINTR";
    case EEXIST: return "EEXIST";
    case ENOENT: return "ENOENT";
    case EPERM: return "EPERM";
    case ELOOP: return "ELOOP";
    case ENOMEM: return "ENOMEM";
    case ENOSPC: return "ENOSPC";
    }
    k = (k + 1) % 4;
    snprintf(other[k], sizeof other[k], "errno %d", e);
    return other[k];
}

/* A call's answer as text: the number, or the error's name. */
static const char *ans(long r)
{
    static char buf[8][24];
    static int k;
    if (r < 0)
        return en(errno);
    k = (k + 1) % 8;
    snprintf(buf[k], sizeof buf[k], "%ld", r);
    return buf[k];
}

static int efd(void)
{
    return (int)syscall(SYS_eventfd2, 0, 04000 /* EFD_NONBLOCK */);
}

static long put(int fd, uint64_t v)
{
    return write(fd, &v, sizeof v);
}

static long take(int fd)
{
    uint64_t v;
    return read(fd, &v, sizeof v);
}

static int ctl(int ep, int op, int fd, uint32_t events, uint64_t data)
{
    struct epoll_event ev;
    memset(&ev, 0, sizeof ev);
    ev.events = events;
    ev.data.u64 = data;
    return epoll_ctl(ep, op, fd, &ev);
}

/* epoll_ctl's answer as text. */
static const char *ctls(int ep, int op, int fd, uint32_t events, uint64_t data)
{
    return ans(ctl(ep, op, fd, events, data));
}

/* A wait's answer as text: the count and the events, sorted by data
 * (then by events), each data:events in hex. */
static const char *fmt(int n, struct epoll_event *ev)
{
    static char buf[8][320];
    static int k;
    if (n < 0)
        return en(errno);
    for (int i = 1; i < n; i++)
        for (int j = i; j > 0; j--) {
            struct epoll_event a = ev[j - 1], b = ev[j];
            if (a.data.u64 < b.data.u64 || (a.data.u64 == b.data.u64 && a.events <= b.events))
                break;
            ev[j - 1] = b;
            ev[j] = a;
        }
    k = (k + 1) % 8;
    int at = snprintf(buf[k], sizeof buf[k], "%d", n);
    for (int i = 0; i < n && i < 8; i++)
        at += snprintf(buf[k] + at, sizeof buf[k] - at, " %llx:%x", (unsigned long long)ev[i].data.u64,
                       (unsigned)ev[i].events);
    return buf[k];
}

/* epoll_wait as the library makes it (epoll_pwait, no signal set). */
static const char *wt(int ep, int max, int timeout)
{
    struct epoll_event ev[8];
    memset(ev, 0, sizeof ev);
    return fmt(epoll_wait(ep, ev, max, timeout), ev);
}

static long now_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000L + ts.tv_nsec / 1000000L;
}

/* when write_later made its write (now_ms, before the write) */
static long wl_at;

static void *write_later(void *arg)
{
    usleep(50000);
    __atomic_store_n(&wl_at, now_ms(), __ATOMIC_SEQ_CST);
    return (void *)put((int)(long)arg, 1);
}

/* One wait of up to 5 s on kw_ep, its answer as text in kw_got. */
static int kw_ep;
static char kw_got[64];
static int kw_left;

static void *kw_wait(void *arg)
{
    (void)arg;
    struct epoll_event ev[8];
    memset(ev, 0, sizeof ev);
    int n = epoll_wait(kw_ep, ev, 8, 5000);
    snprintf(kw_got, sizeof kw_got, "%s", fmt(n, ev));
    __atomic_store_n(&kw_left, 1, __ATOMIC_SEQ_CST);
    return NULL;
}

/* Two waiters on one epoll. */
static int tw_ep;
static int tw_done;
struct tw {
    int n;
    uint64_t data;
    uint32_t events;
};

static void *tw_wait(void *arg)
{
    struct tw *t = arg;
    struct epoll_event ev[4];
    memset(ev, 0, sizeof ev);
    t->n = epoll_wait(tw_ep, ev, 4, -1);
    t->data = ev[0].data.u64;
    t->events = ev[0].events;
    __atomic_add_fetch(&tw_done, 1, __ATOMIC_SEQ_CST);
    return NULL;
}

/* Two waiters on one epoll under repeated events (PLAN.md, e2): an
 * eventfd and a pipe's read end, both edge-triggered. A waiter takes
 * what each report is of (the eventfd's count, the pipe's bytes to
 * EAGAIN) and counts the reports; it waits again until told to stop. */
static int er_ep, er_efd, er_rfd, er_stop, er_left;
static long er_took[2], er_reports[2];

static void *er_wait(void *arg)
{
    (void)arg;
    struct epoll_event ev[2];
    while (!__atomic_load_n(&er_stop, __ATOMIC_SEQ_CST)) {
        int n = epoll_wait(er_ep, ev, 2, 5000);
        for (int i = 0; i < n; i++) {
            int w = ev[i].data.u64 == DA ? 0 : 1;
            __atomic_add_fetch(&er_reports[w], 1, __ATOMIC_SEQ_CST);
            if (w == 0) {
                uint64_t v;
                if (read(er_efd, &v, sizeof v) == sizeof v)
                    __atomic_add_fetch(&er_took[0], (long)v, __ATOMIC_SEQ_CST);
            } else {
                char b[64];
                long r;
                while ((r = read(er_rfd, b, sizeof b)) > 0)
                    __atomic_add_fetch(&er_took[1], r, __ATOMIC_SEQ_CST);
            }
        }
    }
    __atomic_add_fetch(&er_left, 1, __ATOMIC_SEQ_CST);
    return NULL;
}

/* One waiter on an epoll while another thread closes a pipe's read
 * end, makes a new pipe that gets the same descriptor and adds it
 * (PLAN.md, e3). A report's data is its round (DE, an eventfd always
 * ready, keeps the waiter scanning); the waiter marks the round
 * heard and waits again until told to stop. */
#define RR_ROUNDS 2000
static int rr_ep, rr_stop, rr_left;
static char rr_heard[RR_ROUNDS];

static void *rr_wait(void *arg)
{
    (void)arg;
    struct epoll_event ev[4];
    while (!__atomic_load_n(&rr_stop, __ATOMIC_SEQ_CST)) {
        int n = epoll_wait(rr_ep, ev, 4, 5000);
        for (int i = 0; i < n; i++)
            if (ev[i].data.u64 < RR_ROUNDS)
                __atomic_store_n(&rr_heard[ev[i].data.u64], 1, __ATOMIC_SEQ_CST);
    }
    __atomic_add_fetch(&rr_left, 1, __ATOMIC_SEQ_CST);
    return NULL;
}

/* Fill a nonblocking pipe to its last byte: pages until one is
 * refused, then bytes until one is (a pipe that is a ring of bytes
 * refuses a page while it has room for less). 1 if the last write
 * was refused EAGAIN. */
static int fill(int wfd)
{
    static char page[4096];
    int i;
    for (i = 0; i < 100000; i++)
        if (write(wfd, page, sizeof page) < 0)
            break;
    if (i == 100000 || errno != EAGAIN)
        return 0;
    for (i = 0; i < 100000; i++)
        if (write(wfd, page, 1) < 0)
            return errno == EAGAIN;
    return 0;
}

static void drain(int rfd)
{
    static char page[4096];
    while (read(rfd, page, sizeof page) > 0)
        ;
}

#ifdef ORDER
static void order(const char *what, int ep, int max)
{
    struct epoll_event ev[8];
    memset(ev, 0, sizeof ev);
    int n = epoll_wait(ep, ev, max, 0);
    printf("t: ep ORDER %s: %d", what, n);
    for (int i = 0; i < n; i++)
        printf(" %llx", (unsigned long long)ev[i].data.u64);
    printf("\n");
}
#endif

int main(void)
{
    struct utsname u;
    setvbuf(stdout, NULL, _IOLBF, 0);
    uname(&u);
    int here = strcmp(u.sysname, "Punix") == 0;     /* running on this kernel */
    printf("t: hello from epoll\n");
    char buf[64];
    int p[2], q[2];
    void *bad = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    munmap(bad, 4096);                               /* an address nothing is mapped at */

    /* making one */
    int ep = epoll_create1(0);
    int fdfl = ep < 0 ? -1 : fcntl(ep, F_GETFD);
    printf("t: ep create1(0): made %d, cloexec %d\n", ep >= 0, fdfl & FD_CLOEXEC);
    int epc = epoll_create1(EPOLL_CLOEXEC);
    fdfl = epc < 0 ? -1 : fcntl(epc, F_GETFD);
    printf("t: ep create1(EPOLL_CLOEXEC): made %d, cloexec %d\n", epc >= 0, fdfl & FD_CLOEXEC);
    close(epc);
    printf("t: ep create1(1): %s\n", ans(epoll_create1(1)));
    printf("t: ep create1(O_NONBLOCK): %s\n", ans(epoll_create1(O_NONBLOCK)));
    printf("t: ep create1(all ones): %s\n", ans(epoll_create1(-1)));
    printf("t: ep wait on a new epoll, timeout 0: %s\n", wt(ep, 8, 0));

    /* epoll_ctl: the three operations and their errors */
    int e1 = efd(), e2 = efd();
    pipe(p);
    printf("t: ep ADD: %s\n", ctls(ep, EPOLL_CTL_ADD, e1, EPOLLIN, DA));
    printf("t: ep ADD twice: %s\n", ctls(ep, EPOLL_CTL_ADD, e1, EPOLLIN, DA));
    printf("t: ep MOD: %s\n", ctls(ep, EPOLL_CTL_MOD, e1, EPOLLIN | EPOLLOUT, DB));
    printf("t: ep wait after MOD to IN|OUT, new data: %s\n", wt(ep, 8, 0));
    printf("t: ep MOD of an unregistered fd: %s\n", ctls(ep, EPOLL_CTL_MOD, e2, EPOLLIN, DC));
    printf("t: ep DEL of an unregistered fd: %s\n", ctls(ep, EPOLL_CTL_DEL, e2, 0, 0));
    printf("t: ep DEL: %s\n", ctls(ep, EPOLL_CTL_DEL, e1, 0, 0));
    printf("t: ep DEL twice: %s\n", ctls(ep, EPOLL_CTL_DEL, e1, 0, 0));
    printf("t: ep wait after DEL: %s\n", wt(ep, 8, 0));
    printf("t: ep ADD again after DEL: %s\n", ctls(ep, EPOLL_CTL_ADD, e1, EPOLLIN, DA));
    printf("t: ep DEL with a null event: %s\n", ans(epoll_ctl(ep, EPOLL_CTL_DEL, e1, NULL)));
    printf("t: ep ADD of fd -1: %s\n", ctls(ep, EPOLL_CTL_ADD, -1, EPOLLIN, 0));
    printf("t: ep ADD of a closed fd: %s\n", ctls(ep, EPOLL_CTL_ADD, 999, EPOLLIN, 0));
    printf("t: ep ADD to epfd -1: %s\n", ctls(-1, EPOLL_CTL_ADD, e1, EPOLLIN, 0));
    printf("t: ep ADD to a closed epfd: %s\n", ctls(999, EPOLL_CTL_ADD, e1, EPOLLIN, 0));
    printf("t: ep ADD to an epfd that is a pipe: %s\n", ctls(p[0], EPOLL_CTL_ADD, e1, EPOLLIN, 0));
    printf("t: ep ADD to an epfd that is an eventfd: %s\n", ctls(e2, EPOLL_CTL_ADD, e1, EPOLLIN, 0));
    printf("t: ep ADD of the epoll to itself: %s\n", ctls(ep, EPOLL_CTL_ADD, ep, EPOLLIN, 0));
    int reg = open("/etc/motd", O_RDONLY);
    printf("t: ep ADD of a regular file: opened %d, %s\n", reg >= 0, ctls(ep, EPOLL_CTL_ADD, reg, EPOLLIN, 0));
    close(reg);
    int dir = open("/etc", O_RDONLY | O_DIRECTORY);
    printf("t: ep ADD of a directory: opened %d, %s\n", dir >= 0, ctls(ep, EPOLL_CTL_ADD, dir, EPOLLIN, 0));
    close(dir);
    printf("t: ep ADD with a bad event pointer: %s\n", ans(epoll_ctl(ep, EPOLL_CTL_ADD, e1, bad)));
    printf("t: ep ADD with a null event pointer: %s\n", ans(epoll_ctl(ep, EPOLL_CTL_ADD, e1, NULL)));
    printf("t: ep operation 0: %s\n", ctls(ep, 0, e1, EPOLLIN, 0));
    printf("t: ep operation 4: %s\n", ctls(ep, 4, e1, EPOLLIN, 0));
    printf("t: ep ADD after the refusals: %s\n", ctls(ep, EPOLL_CTL_ADD, e1, EPOLLIN, DA));
    printf("t: ep MOD with a bad event pointer: %s\n", ans(epoll_ctl(ep, EPOLL_CTL_MOD, e1, bad)));

    /* the waits' errors (e1 is registered for EPOLLIN, data DA) */
    struct epoll_event evs[8];
    printf("t: ep wait, maxevents 0: %s\n", ans(epoll_wait(ep, evs, 0, 0)));
    printf("t: ep wait, maxevents -1: %s\n", ans(epoll_wait(ep, evs, -1, 0)));
    printf("t: ep wait, maxevents INT_MAX, a bad pointer: %s\n", ans(epoll_wait(ep, bad, INT_MAX, 0)));
    printf("t: ep wait on fd -1: %s\n", ans(epoll_wait(-1, evs, 8, 0)));
    printf("t: ep wait on a closed fd: %s\n", ans(epoll_wait(999, evs, 8, 0)));
    printf("t: ep wait on a pipe: %s\n", ans(epoll_wait(p[0], evs, 8, 0)));
    printf("t: ep wait, bad events pointer, nothing ready: %s\n", ans(epoll_wait(ep, bad, 8, 0)));
    put(e1, 1);
    printf("t: ep wait, bad events pointer, one ready: %s\n", ans(epoll_wait(ep, bad, 8, 0)));
    printf("t: ep wait after that, a good pointer: %s\n", wt(ep, 8, 0));
    memset(evs, 0, sizeof evs);
    long rw = syscall(SYS_epoll_wait, ep, evs, 8, 0);
    printf("t: ep epoll_wait, the system call (232): %s\n", fmt((int)rw, evs));
    sigset_t ss;
    sigemptyset(&ss);
    sigaddset(&ss, SIGUSR1);
    memset(evs, 0, sizeof evs);
    rw = syscall(SYS_epoll_pwait, ep, evs, 8, 0, &ss, 8L);
    printf("t: ep epoll_pwait with a signal set of size 8: %s\n", fmt((int)rw, evs));
    rw = syscall(SYS_epoll_pwait, ep, evs, 8, 0, &ss, 4L);
    printf("t: ep epoll_pwait with a signal set of size 4: %s\n", ans(rw));
    rw = syscall(SYS_epoll_pwait, ep, evs, 8, 0, &ss, 16L);
    printf("t: ep epoll_pwait with a signal set of size 16: %s\n", ans(rw));
    memset(evs, 0, sizeof evs);
    rw = syscall(SYS_epoll_pwait, ep, evs, 8, 0, NULL, 0L);
    printf("t: ep epoll_pwait with no signal set, size 0: %s\n", fmt((int)rw, evs));
    rw = syscall(SYS_epoll_pwait, ep, evs, 8, 0, bad, 8L);
    printf("t: ep epoll_pwait with a bad signal set pointer: %s\n", ans(rw));
    take(e1);
    printf("t: ep wait once the counter is read: %s\n", wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_DEL, e1, 0, 0);
    close(p[0]);
    close(p[1]);

    /* level-triggered, a pipe's read end */
    pipe(p);
    printf("t: ep LT pipe: ADD %s, empty: %s\n", ctls(ep, EPOLL_CTL_ADD, p[0], EPOLLIN, DA), wt(ep, 8, 0));
    write(p[1], "0123456789", 10);
    printf("t: ep LT pipe: 10 bytes: %s\n", wt(ep, 8, 0));
    printf("t: ep LT pipe: again, nothing read: %s\n", wt(ep, 8, 0));
    read(p[0], buf, 4);
    printf("t: ep LT pipe: after reading 4: %s\n", wt(ep, 8, 0));
    read(p[0], buf, 6);
    printf("t: ep LT pipe: after reading the rest: %s\n", wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_DEL, p[0], 0, 0);

    /* edge-triggered, the same end */
    printf("t: ep ET pipe: ADD %s, empty: %s\n", ctls(ep, EPOLL_CTL_ADD, p[0], EPOLLIN | EPOLLET, DB), wt(ep, 8, 0));
    write(p[1], "0123456789", 10);
    printf("t: ep ET pipe: 10 bytes: %s\n", wt(ep, 8, 0));
    printf("t: ep ET pipe: again, nothing read: %s\n", wt(ep, 8, 0));
    read(p[0], buf, 4);
    printf("t: ep ET pipe: after reading 4 of 10: %s\n", wt(ep, 8, 0));
    write(p[1], "ab", 2);
    printf("t: ep ET pipe: after a new write: %s\n", wt(ep, 8, 0));
    printf("t: ep ET pipe: again: %s\n", wt(ep, 8, 0));
    write(p[1], "c", 1);
    write(p[1], "d", 1);
    printf("t: ep ET pipe: after two more writes: %s\n", wt(ep, 8, 0));
    printf("t: ep ET pipe: again: %s\n", wt(ep, 8, 0));
    printf("t: ep ET pipe: MOD to the same events %s, then: %s\n",
           ctls(ep, EPOLL_CTL_MOD, p[0], EPOLLIN | EPOLLET, DC), wt(ep, 8, 0));
    printf("t: ep ET pipe: again: %s\n", wt(ep, 8, 0));
    read(p[0], buf, sizeof buf);                     /* the 10 bytes left, at once */
    printf("t: ep ET pipe: MOD once drained %s, then: %s\n", ctls(ep, EPOLL_CTL_MOD, p[0], EPOLLIN | EPOLLET, DC),
           wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_DEL, p[0], 0, 0);
    /* registered while already readable: the first wait reports it */
    write(p[1], "x", 1);
    printf("t: ep ET pipe: ADD while readable %s, then: %s\n", ctls(ep, EPOLL_CTL_ADD, p[0], EPOLLIN | EPOLLET, DD),
           wt(ep, 8, 0));
    printf("t: ep ET pipe: again: %s\n", wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_DEL, p[0], 0, 0);
    close(p[0]);
    close(p[1]);

    /* level-triggered, an eventfd */
    printf("t: ep LT eventfd: ADD %s, zero: %s\n", ctls(ep, EPOLL_CTL_ADD, e1, EPOLLIN, DA), wt(ep, 8, 0));
    put(e1, 1);
    printf("t: ep LT eventfd: written: %s\n", wt(ep, 8, 0));
    printf("t: ep LT eventfd: again: %s\n", wt(ep, 8, 0));
    take(e1);
    printf("t: ep LT eventfd: read: %s\n", wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_MOD, e1, EPOLLIN | EPOLLOUT, DB);
    printf("t: ep LT eventfd: IN|OUT, zero: %s\n", wt(ep, 8, 0));
    put(e1, 1);
    printf("t: ep LT eventfd: IN|OUT, written: %s\n", wt(ep, 8, 0));
    put(e1, 0xfffffffffffffffdull);
    printf("t: ep LT eventfd: IN|OUT, at the maximum: %s\n", wt(ep, 8, 0));
    take(e1);
    ctl(ep, EPOLL_CTL_DEL, e1, 0, 0);

    /* edge-triggered, an eventfd */
    printf("t: ep ET eventfd: ADD %s, zero: %s\n", ctls(ep, EPOLL_CTL_ADD, e1, EPOLLIN | EPOLLET, DB), wt(ep, 8, 0));
    put(e1, 1);
    printf("t: ep ET eventfd: written: %s\n", wt(ep, 8, 0));
    printf("t: ep ET eventfd: again: %s\n", wt(ep, 8, 0));
    put(e1, 1);
    printf("t: ep ET eventfd: a second write, nothing read: %s\n", wt(ep, 8, 0));
    printf("t: ep ET eventfd: again: %s\n", wt(ep, 8, 0));
    put(e1, 1);
    put(e1, 1);
    printf("t: ep ET eventfd: two writes between waits: %s\n", wt(ep, 8, 0));
    take(e1);
    printf("t: ep ET eventfd: after the read: %s\n", wt(ep, 8, 0));
    put(e1, 1);
    printf("t: ep ET eventfd: written after the read: %s\n", wt(ep, 8, 0));
    take(e1);
    ctl(ep, EPOLL_CTL_DEL, e1, 0, 0);
    /* as the Go runtime registers: IN|OUT|RDHUP|ET */
    printf("t: ep ET eventfd, IN|OUT|RDHUP: ADD %s, zero: %s\n",
           ctls(ep, EPOLL_CTL_ADD, e1, EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLET, DC), wt(ep, 8, 0));
    printf("t: ep ET eventfd, IN|OUT|RDHUP: again: %s\n", wt(ep, 8, 0));
    put(e1, 1);
    printf("t: ep ET eventfd, IN|OUT|RDHUP: written: %s\n", wt(ep, 8, 0));
    printf("t: ep ET eventfd, IN|OUT|RDHUP: again: %s\n", wt(ep, 8, 0));
    take(e1);
    printf("t: ep ET eventfd, IN|OUT|RDHUP: read: %s\n", wt(ep, 8, 0));
    printf("t: ep ET eventfd, IN|OUT|RDHUP: again: %s\n", wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_DEL, e1, 0, 0);

    /* EPOLLOUT on a pipe's write end, level-triggered */
    pipe2(p, O_NONBLOCK);
    printf("t: ep LT pipe out: ADD %s, empty pipe: %s\n", ctls(ep, EPOLL_CTL_ADD, p[1], EPOLLOUT, DA), wt(ep, 8, 0));
    printf("t: ep LT pipe out: again: %s\n", wt(ep, 8, 0));
    write(p[1], "x", 1);
    printf("t: ep LT pipe out: a byte in it: %s\n", wt(ep, 8, 0));
    int full = fill(p[1]);
    printf("t: ep LT pipe out: filled to EAGAIN %d: %s\n", full, wt(ep, 8, 0));
    drain(p[0]);
    printf("t: ep LT pipe out: drained: %s\n", wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_DEL, p[1], 0, 0);
    /* and edge-triggered */
    printf("t: ep ET pipe out: ADD %s, empty pipe: %s\n", ctls(ep, EPOLL_CTL_ADD, p[1], EPOLLOUT | EPOLLET, DB),
           wt(ep, 8, 0));
    printf("t: ep ET pipe out: again: %s\n", wt(ep, 8, 0));
    full = fill(p[1]);
    printf("t: ep ET pipe out: filled to EAGAIN %d: %s\n", full, wt(ep, 8, 0));
    drain(p[0]);
    printf("t: ep ET pipe out: drained: %s\n", wt(ep, 8, 0));
    printf("t: ep ET pipe out: again: %s\n", wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_DEL, p[1], 0, 0);
    close(p[0]);
    close(p[1]);

    /* hang-up: the read end registered, the writer closes */
    pipe(p);
    pipe(q);
    ctl(ep, EPOLL_CTL_ADD, p[0], EPOLLIN, DA);
    ctl(ep, EPOLL_CTL_ADD, q[0], 0, DB);
    write(p[1], "xy", 2);
    write(q[1], "xy", 2);
    printf("t: ep hup: bytes waiting, EPOLLIN and events=0: %s\n", wt(ep, 8, 0));
    close(p[1]);
    close(q[1]);
    printf("t: ep hup: writers closed, bytes remain: %s\n", wt(ep, 8, 0));
    read(p[0], buf, 2);
    read(q[0], buf, 2);
    printf("t: ep hup: writers closed, bytes read: %s\n", wt(ep, 8, 0));
    printf("t: ep hup: again (level-triggered): %s\n", wt(ep, 8, 0));
    close(p[0]);
    close(q[0]);
    printf("t: ep hup: read ends closed: %s\n", wt(ep, 8, 0));
    /* hang-up under EPOLLET, events = EPOLLET alone */
    pipe(p);
    ctl(ep, EPOLL_CTL_ADD, p[0], EPOLLET, DC);
    printf("t: ep hup ET, no events asked: before %s\n", wt(ep, 8, 0));
    close(p[1]);
    printf("t: ep hup ET, no events asked: writer closed: %s\n", wt(ep, 8, 0));
    printf("t: ep hup ET, no events asked: again: %s\n", wt(ep, 8, 0));
    close(p[0]);

    /* error: the write end registered, the reader closes */
    pipe(p);
    pipe(q);
    ctl(ep, EPOLL_CTL_ADD, p[1], EPOLLOUT, DA);
    ctl(ep, EPOLL_CTL_ADD, q[1], 0, DB);
    printf("t: ep err: readers open, EPOLLOUT and events=0: %s\n", wt(ep, 8, 0));
    close(p[0]);
    close(q[0]);
    printf("t: ep err: readers closed: %s\n", wt(ep, 8, 0));
    printf("t: ep err: again: %s\n", wt(ep, 8, 0));
    close(p[1]);
    close(q[1]);
    printf("t: ep err: write ends closed: %s\n", wt(ep, 8, 0));

    /* EPOLLRDHUP on a pipe */
    pipe(p);
    pipe(q);
    ctl(ep, EPOLL_CTL_ADD, p[0], EPOLLIN | EPOLLRDHUP, DA);
    ctl(ep, EPOLL_CTL_ADD, q[0], EPOLLRDHUP, DB);
    printf("t: ep rdhup: IN|RDHUP and RDHUP alone, empty pipes: %s\n", wt(ep, 8, 0));
    write(p[1], "x", 1);
    write(q[1], "x", 1);
    printf("t: ep rdhup: a byte in each: %s\n", wt(ep, 8, 0));
    close(p[1]);
    close(q[1]);
    printf("t: ep rdhup: writers closed, the byte unread: %s\n", wt(ep, 8, 0));
    read(p[0], buf, 1);
    read(q[0], buf, 1);
    printf("t: ep rdhup: writers closed, the byte read: %s\n", wt(ep, 8, 0));
    close(p[0]);
    close(q[0]);
    /* and on a write end, with every bit asked for */
    pipe(p);
    ctl(ep, EPOLL_CTL_ADD, p[1], EPOLLIN | EPOLLOUT | EPOLLRDHUP | EPOLLPRI, DC);
    printf("t: ep rdhup: a write end, IN|OUT|RDHUP|PRI: %s\n", wt(ep, 8, 0));
    close(p[0]);
    printf("t: ep rdhup: its reader closed: %s\n", wt(ep, 8, 0));
    close(p[1]);

    /* timeouts */
    ctl(ep, EPOLL_CTL_ADD, e1, EPOLLIN, DA);
    long t0 = now_ms();
    const char *w0 = wt(ep, 8, 0);
    long t1 = now_ms();
    printf("t: ep timeout 0, nothing ready: %s, at once %d\n", w0, t1 - t0 < 1000);
    t0 = now_ms();
    w0 = wt(ep, 8, 30);
    t1 = now_ms();
    printf("t: ep timeout 30 ms, nothing ready: %s, at least 30 ms %d, under 2 s %d\n", w0, t1 - t0 >= 30,
           t1 - t0 < 2000);
    memset(evs, 0, sizeof evs);
    t0 = now_ms();
    rw = syscall(SYS_epoll_wait, ep, evs, 8, 30);
    t1 = now_ms();
    printf("t: ep epoll_wait (232), 30 ms: %s, at least 30 ms %d, under 2 s %d\n", fmt((int)rw, evs), t1 - t0 >= 30,
           t1 - t0 < 2000);
    t0 = now_ms();
    rw = syscall(SYS_epoll_pwait, ep, evs, 8, 30, &ss, 8L);
    t1 = now_ms();
    printf("t: ep epoll_pwait with a signal set, 30 ms: %s, at least 30 ms %d, under 2 s %d\n", fmt((int)rw, evs),
           t1 - t0 >= 30, t1 - t0 < 2000);
    pthread_t th;
    void *tr;
    pthread_create(&th, NULL, write_later, (void *)(long)e1);
    t0 = now_ms();
    w0 = wt(ep, 8, -1);
    t1 = now_ms();
    pthread_join(th, &tr);
    int after = t1 >= __atomic_load_n(&wl_at, __ATOMIC_SEQ_CST);
    printf("t: ep timeout -1, a thread writes after 50 ms: %s, returned after the write %d, its write %ld\n", w0,
           after, (long)tr);
    take(e1);
    pthread_create(&th, NULL, write_later, (void *)(long)e1);
    t0 = now_ms();
    w0 = wt(ep, 8, 5000);
    t1 = now_ms();
    pthread_join(th, &tr);
    after = t1 >= __atomic_load_n(&wl_at, __ATOMIC_SEQ_CST);
    printf("t: ep timeout 5 s, a thread writes after 50 ms: %s, returned after the write %d, well before the "
           "timeout %d\n", w0, after, t1 - t0 < 3000);
    take(e1);
    pthread_create(&th, NULL, write_later, (void *)(long)e1);
    memset(evs, 0, sizeof evs);
    rw = syscall(SYS_epoll_wait, ep, evs, 8, -1);
    pthread_join(th, &tr);
    printf("t: ep epoll_wait (232), -1, a thread writes: %s\n", fmt((int)rw, evs));
    take(e1);
    ctl(ep, EPOLL_CTL_DEL, e1, 0, 0);

    /* data round trip, and more ready than maxevents */
    int e3 = efd();
    printf("t: ep data: ADD %s %s %s\n", ctls(ep, EPOLL_CTL_ADD, e1, EPOLLIN, 0),
           ctls(ep, EPOLL_CTL_ADD, e2, EPOLLIN, 0xffffffffffffffffull),
           ctls(ep, EPOLL_CTL_ADD, e3, EPOLLIN, 0x8000000000000001ull));
    put(e1, 1);
    put(e2, 1);
    put(e3, 1);
    printf("t: ep data: three ready, maxevents 8: %s\n", wt(ep, 8, 0));
    printf("t: ep data: three ready, maxevents 3: %s\n", wt(ep, 3, 0));
    ctl(ep, EPOLL_CTL_MOD, e1, EPOLLIN, DA);
    ctl(ep, EPOLL_CTL_MOD, e2, EPOLLIN, DB);
    ctl(ep, EPOLL_CTL_MOD, e3, EPOLLIN, DC);
    printf("t: ep data: after MOD of each: %s\n", wt(ep, 8, 0));
#ifdef ORDER
    order("max 8", ep, 8);
    order("max 8", ep, 8);
    order("max 2", ep, 2);
    order("max 2", ep, 2);
    order("max 2", ep, 2);
    order("max 1", ep, 1);
    order("max 1", ep, 1);
    order("max 1", ep, 1);
    order("max 1", ep, 1);
    order("max 8", ep, 8);
#endif
    int seen = 0, okset = 1, counts[2];
    for (int round = 0; round < 2; round++) {
        memset(evs, 0, sizeof evs);
        int n = epoll_wait(ep, evs, 2, 0);
        counts[round] = n;
        int mine = 0;
        for (int i = 0; i < n && i < 2; i++) {
            int bit = evs[i].data.u64 == DA ? 1 : evs[i].data.u64 == DB ? 2 : evs[i].data.u64 == DC ? 4 : 0;
            if (bit == 0 || (mine & bit) || evs[i].events != EPOLLIN)
                okset = 0;
            mine |= bit;
        }
        seen |= mine;
    }
    printf("t: ep three ready, maxevents 2: first %d, second %d, each distinct and registered %d\n", counts[0],
           counts[1], okset);
    /* a line of its own: whether two waits of two reach all three */
    printf("t: ep three ready, maxevents 2, fairness: two waits covered all three %d\n", seen == 7);
    printf("t: ep three ready, maxevents 1: %d\n", epoll_wait(ep, evs, 1, 0));
    take(e1);
    take(e2);
    take(e3);
    printf("t: ep three read: %s\n", wt(ep, 8, 0));
    ctl(ep, EPOLL_CTL_DEL, e1, 0, 0);
    ctl(ep, EPOLL_CTL_DEL, e2, 0, 0);
    ctl(ep, EPOLL_CTL_DEL, e3, 0, 0);
    close(e3);

    /* a registered descriptor closed */
    int c1 = efd();
    put(c1, 1);
    ctl(ep, EPOLL_CTL_ADD, c1, EPOLLIN, DA);
    printf("t: ep close: registered and ready: %s\n", wt(ep, 8, 0));
    close(c1);
    printf("t: ep close: after close: %s\n", wt(ep, 8, 0));
    int c2 = efd();
    printf("t: ep close: a new fd takes the number %d, ADD %s, wait %s\n", c2 == c1,
           ctls(ep, EPOLL_CTL_ADD, c2, EPOLLIN, DB), wt(ep, 8, 0));
    put(c2, 1);
    printf("t: ep close: the new one written: %s\n", wt(ep, 8, 0));
    close(c2);
    printf("t: ep close: and closed: %s\n", wt(ep, 8, 0));
    /* closed with a duplicate left: the open file lives on */
    c1 = efd();
    ctl(ep, EPOLL_CTL_ADD, c1, EPOLLIN, DC);
    int d1 = dup(c1);
    close(c1);
    printf("t: ep dup: registered fd closed, a dup open, counter zero: %s\n", wt(ep, 8, 0));
    put(d1, 1);
    /* Linux's registration is of the open file and lives while the
     * duplicate does; this kernel's is of the descriptor and left
     * with it (syscall/ABI.md). */
    const char *dupw = here ? "0" : "1 c1c2c3c4c5c6c7c8:1";
    printf("t: ep dup: written through the dup, as documented: %d\n", strcmp(wt(ep, 8, 0), dupw) == 0);
    printf("t: ep dup: DEL by the closed number: %s\n", ctls(ep, EPOLL_CTL_DEL, c1, 0, 0));
    printf("t: ep dup: DEL by the dup: %s\n", ctls(ep, EPOLL_CTL_DEL, d1, 0, 0));
    printf("t: ep dup: MOD by the dup: %s\n", ctls(ep, EPOLL_CTL_MOD, d1, EPOLLIN, DD));
    printf("t: ep dup: still reported, as documented: %d\n", strcmp(wt(ep, 8, 0), dupw) == 0);
    close(d1);
    printf("t: ep dup: the dup closed too: %s\n", wt(ep, 8, 0));

    /* poll on the epoll descriptor */
    ctl(ep, EPOLL_CTL_ADD, e1, EPOLLIN, DA);
    struct pollfd pf = { ep, POLLIN | POLLOUT, 0 };
    int pn = poll(&pf, 1, 0);
    printf("t: ep poll on the epfd, nothing ready: %d revents 0x%x\n", pn, (unsigned)pf.revents);
    put(e1, 1);
    pf.revents = 0;
    pn = poll(&pf, 1, 0);
    printf("t: ep poll on the epfd, one ready: %d revents 0x%x\n", pn, (unsigned)pf.revents);
    pthread_create(&th, NULL, write_later, (void *)(long)e2);
    ctl(ep, EPOLL_CTL_ADD, e2, EPOLLIN, DB);
    take(e1);
    pf.revents = 0;
    pn = poll(&pf, 1, -1);
    unsigned prev = (unsigned)pf.revents;
    pthread_join(th, &tr);
    printf("t: ep poll on the epfd, woken by a thread's write: %d revents 0x%x, then wait %s\n", pn, prev,
           wt(ep, 8, 0));
    take(e2);
    ctl(ep, EPOLL_CTL_DEL, e1, 0, 0);
    ctl(ep, EPOLL_CTL_DEL, e2, 0, 0);

    /* two threads waiting on one epoll, both registrations
     * edge-triggered: one write wakes exactly one of them, and the
     * other stays until the second eventfd is written */
    struct tw ta = { 0, 0, 0 }, tb = { 0, 0, 0 };
    pthread_t tha, thb;
    tw_ep = ep;
    ctl(ep, EPOLL_CTL_ADD, e1, EPOLLIN | EPOLLET, DA);
    ctl(ep, EPOLL_CTL_ADD, e2, EPOLLIN | EPOLLET, DB);
    pthread_create(&tha, NULL, tw_wait, &ta);
    pthread_create(&thb, NULL, tw_wait, &tb);
    usleep(100000);
    int before = __atomic_load_n(&tw_done, __ATOMIC_SEQ_CST);
    put(e1, 1);
    usleep(200000);
    int after1 = __atomic_load_n(&tw_done, __ATOMIC_SEQ_CST);
    put(e2, 1);
    pthread_join(tha, NULL);
    pthread_join(thb, NULL);
    int na = (ta.n == 1 && ta.data == DA) + (tb.n == 1 && tb.data == DA);
    int nb = (ta.n == 1 && ta.data == DB) + (tb.n == 1 && tb.data == DB);
    printf("t: ep two waiters: returned before any write %d, after the first write %d, after the second %d\n", before,
           after1, __atomic_load_n(&tw_done, __ATOMIC_SEQ_CST));
    printf("t: ep two waiters: events in all %d, the first eventfd's %d, the second's %d, masks 0x%x 0x%x\n",
           ta.n + tb.n, na, nb, (unsigned)ta.events, (unsigned)tb.events);
    printf("t: ep two waiters: left ready: %s\n", wt(ep, 8, 0));
    take(e1);
    take(e2);
    ctl(ep, EPOLL_CTL_DEL, e1, 0, 0);
    ctl(ep, EPOLL_CTL_DEL, e2, 0, 0);

    /* Two threads waiting on one epoll, an eventfd and a pipe
     * registered edge-triggered, under repeated events: rounds of one
     * to three events on each, the next round only once all of this
     * one's are taken. What both kernels promise, as counts and never
     * as an order: every event is reported to at least one waiter
     * (all that was written is taken, each registration reported at
     * least once a round), and no waiter stays blocked while an
     * unreported event is pending (no round waits a second, where a
     * waiter's own timeout is five). Which waiter takes what, and how
     * many reports an event makes, are each kernel's own. */
    int er_p[2];
    pipe2(er_p, O_NONBLOCK);
    er_ep = epoll_create1(0);
    er_efd = efd();
    er_rfd = er_p[0];
    ctl(er_ep, EPOLL_CTL_ADD, er_efd, EPOLLIN | EPOLLET, DA);
    ctl(er_ep, EPOLL_CTL_ADD, er_rfd, EPOLLIN | EPOLLET, DB);
    pthread_t era, erb;
    pthread_create(&era, NULL, er_wait, NULL);
    pthread_create(&erb, NULL, er_wait, NULL);
    usleep(50000);
    const int rounds = 200;
    long wrote[2] = { 0, 0 };
    int late = 0;
    for (int r = 0; r < rounds; r++) {
        for (int i = 0; i < 1 + r % 3; i++) {
            if (put(er_efd, 1) == 8)
                wrote[0]++;
            if (write(er_p[1], "x", 1) == 1)
                wrote[1]++;
        }
        long t0 = now_ms();
        while ((__atomic_load_n(&er_took[0], __ATOMIC_SEQ_CST) < wrote[0] ||
                __atomic_load_n(&er_took[1], __ATOMIC_SEQ_CST) < wrote[1]) &&
               now_ms() - t0 < 1000)
            usleep(200);
        if (__atomic_load_n(&er_took[0], __ATOMIC_SEQ_CST) < wrote[0] ||
            __atomic_load_n(&er_took[1], __ATOMIC_SEQ_CST) < wrote[1])
            late++;
    }
    long took0 = __atomic_load_n(&er_took[0], __ATOMIC_SEQ_CST);
    long took1 = __atomic_load_n(&er_took[1], __ATOMIC_SEQ_CST);
    int each = __atomic_load_n(&er_reports[0], __ATOMIC_SEQ_CST) >= rounds &&
               __atomic_load_n(&er_reports[1], __ATOMIC_SEQ_CST) >= rounds;
    __atomic_store_n(&er_stop, 1, __ATOMIC_SEQ_CST);
    for (int i = 0; i < 1000 && __atomic_load_n(&er_left, __ATOMIC_SEQ_CST) < 2; i++) {
        put(er_efd, 1);
        usleep(2000);
    }
    pthread_join(era, NULL);
    pthread_join(erb, NULL);
    printf("t: ep ET two waiters, %d rounds of 1 to 3 events: eventfd %ld written %ld taken, pipe %ld written "
           "%ld taken\n", rounds, wrote[0], took0, wrote[1], took1);
    printf("t: ep ET two waiters: rounds not all taken within a second %d, each registration reported "
           "once a round at least %d\n", late, each);
    printf("t: ep ET two waiters: returned once told to stop %d\n", __atomic_load_n(&er_left, __ATOMIC_SEQ_CST));
    close(er_p[0]);
    close(er_p[1]);
    close(er_efd);
    close(er_ep);

    /* One thread waiting on an epoll while another, each round,
     * closes the pipe it made the round before (its read end
     * registered, edge-triggered), makes a new pipe, whose read end
     * gets the same descriptor, adds it with the round as its data
     * and writes a byte; the next round only once this one is heard
     * or two seconds have passed. What both kernels promise, as
     * counts and never as an order: every round's ADD answers 0 and
     * every round's event is reported (rounds heard, the rounds run).
     * An eventfd always ready, level-triggered, keeps the waiter
     * scanning, so its scans meet the closes and the ADDs; this
     * kernel's scan once cleared such an ADD's registration as stale
     * (PLAN.md, e2's finding, e3). */
    int rr_p[2];
    pipe2(rr_p, O_NONBLOCK);
    rr_ep = epoll_create1(0);
    int rr_busy = efd();
    put(rr_busy, 1);
    ctl(rr_ep, EPOLL_CTL_ADD, rr_busy, EPOLLIN, DE);
    pthread_t rra;
    pthread_create(&rra, NULL, rr_wait, NULL);
    int rr_fd = rr_p[0], rr_same = 1, rr_added = 0;
    for (int r = 0; r < RR_ROUNDS; r++) {
        close(rr_p[0]);
        close(rr_p[1]);
        pipe2(rr_p, O_NONBLOCK);
        rr_same = rr_same && rr_p[0] == rr_fd;
        if (ctl(rr_ep, EPOLL_CTL_ADD, rr_p[0], EPOLLIN | EPOLLET, (uint64_t)r) == 0)
            rr_added++;
        if (write(rr_p[1], "x", 1) != 1)
            break;
        long t0 = now_ms();
        while (!__atomic_load_n(&rr_heard[r], __ATOMIC_SEQ_CST) && now_ms() - t0 < 2000)
            sched_yield();
    }
    int rr_n = 0;
    for (int r = 0; r < RR_ROUNDS; r++)
        rr_n += __atomic_load_n(&rr_heard[r], __ATOMIC_SEQ_CST);
    __atomic_store_n(&rr_stop, 1, __ATOMIC_SEQ_CST);
    pthread_join(rra, NULL);
    printf("t: ep re-added descriptor, %d rounds: the same number each round %d, ADD answered 0 %d, "
           "rounds heard %d\n", RR_ROUNDS, rr_same, rr_added, rr_n);
    printf("t: ep re-added descriptor: the waiter returned once told to stop %d\n",
           __atomic_load_n(&rr_left, __ATOMIC_SEQ_CST));
    close(rr_p[0]);
    close(rr_p[1]);
    close(rr_busy);
    close(rr_ep);

    /* A registered descriptor closed and its number opened again on
     * another file, a thread waiting meanwhile: a registration is of
     * the file and its descriptor on both kernels (this one keys it
     * by the descriptor and the file's serial, PLAN.md, e4), so the
     * new file is not registered: MOD and DEL answer ENOENT, an ADD 0
     * and a second ADD EEXIST; the waiter hears the new file's event
     * with the new data, and nothing of the old. Then MOD and DEL act
     * on the new registration. Before e4 this kernel's epoll_ctl took
     * a registration of the same number with another serial for stale
     * and cleared it, which a close, an open and an ADD on another
     * thread could make wrong (e3's finding). */
    kw_ep = epoll_create1(0);
    int kw_a = efd();
    ctl(kw_ep, EPOLL_CTL_ADD, kw_a, EPOLLIN, DA);
    pthread_t kwt;
    pthread_create(&kwt, NULL, kw_wait, NULL);
    usleep(20000);
    close(kw_a);
    int kw_b = efd();
    const char *kw_mod = ctls(kw_ep, EPOLL_CTL_MOD, kw_b, EPOLLIN, DB);
    const char *kw_del = ctls(kw_ep, EPOLL_CTL_DEL, kw_b, 0, 0);
    const char *kw_add = ctls(kw_ep, EPOLL_CTL_ADD, kw_b, EPOLLIN, DB);
    const char *kw_add2 = ctls(kw_ep, EPOLL_CTL_ADD, kw_b, EPOLLIN, DC);
    printf("t: ep closed, its number opened again, a thread waiting: the same number %d, MOD %s, DEL %s, "
           "ADD %s, ADD again %s\n", kw_b == kw_a, kw_mod, kw_del, kw_add, kw_add2);
    put(kw_b, 1);
    pthread_join(kwt, NULL);
    printf("t: ep closed, its number opened again: the waiter heard %s, returned %d\n", kw_got,
           __atomic_load_n(&kw_left, __ATOMIC_SEQ_CST));
    const char *kw_mod2 = ctls(kw_ep, EPOLL_CTL_MOD, kw_b, EPOLLIN, DC);
    const char *kw_w = wt(kw_ep, 8, 0);
    const char *kw_del2 = ctls(kw_ep, EPOLL_CTL_DEL, kw_b, 0, 0);
    const char *kw_mod3 = ctls(kw_ep, EPOLL_CTL_MOD, kw_b, EPOLLIN, DC);
    printf("t: ep the new registration: MOD %s, then a wait %s, DEL %s, MOD after it %s\n", kw_mod2, kw_w,
           kw_del2, kw_mod3);
    close(kw_b);

    /* EPOLL_WATCH_MAX (64) registrations, every descriptor closed
     * without a DEL, then as many new eventfds, on the same numbers,
     * added: every ADD 0 on both kernels. Here the list is full of
     * stale registrations until a scan, and epoll_ctl runs one before
     * it answers ENOSPC (files/calls.c; PLAN.md, e4); Linux's go at
     * each close. Then a write to each: all of them ready. */
    {
        enum { KN = 64 };
        int kfd[KN], kok = 0, ksame = 1;
        for (int i = 0; i < KN; i++) {
            kfd[i] = efd();
            kok += ctl(kw_ep, EPOLL_CTL_ADD, kfd[i], EPOLLIN, (uint64_t)i) == 0;
        }
        for (int i = 0; i < KN; i++)
            close(kfd[i]);
        int knew = 0;
        for (int i = 0; i < KN; i++) {
            int f = efd();
            ksame = ksame && f == kfd[i];
            kfd[i] = f;
            knew += ctl(kw_ep, EPOLL_CTL_ADD, kfd[i], EPOLLIN, (uint64_t)(KN + i)) == 0;
        }
        for (int i = 0; i < KN; i++)
            put(kfd[i], 1);
        struct epoll_event kev[KN];
        memset(kev, 0, sizeof kev);
        int kn = epoll_wait(kw_ep, kev, KN, 0), kfresh = 1;
        for (int i = 0; i < kn; i++)
            kfresh = kfresh && kev[i].data.u64 >= KN && kev[i].data.u64 < 2 * KN;
        printf("t: ep %d registered, closed without DEL, %d new added on the same numbers %d: ADD 0 %d and "
               "%d, ready after a write %d, all of the new ones %d\n", KN, KN, ksame, kok, knew, kn, kfresh);
        for (int i = 0; i < KN; i++)
            close(kfd[i]);
    }
    close(kw_ep);

    /* Last: an epoll inside another. Linux nests them; this kernel
     * refuses the ADD, EINVAL (syscall/ABI.md). One line, true on
     * each kernel when it answers as documented. */
    int outer = epoll_create1(0);
    int nr = ctl(outer, EPOLL_CTL_ADD, ep, EPOLLIN, DD);
    int nre = errno;
    int nest_ok;
    if (here) {
        nest_ok = nr < 0 && nre == EINVAL;
    } else {
        nest_ok = nr == 0;
        ctl(ep, EPOLL_CTL_ADD, e1, EPOLLIN, DA);
        nest_ok = nest_ok && strcmp(wt(outer, 8, 0), "0") == 0;
        put(e1, 1);
        nest_ok = nest_ok && strcmp(wt(outer, 8, 0), "1 d1d2d3d4d5d6d7d8:1") == 0;
        nest_ok = nest_ok && strcmp(wt(outer, 8, 0), "1 d1d2d3d4d5d6d7d8:1") == 0;
        nest_ok = nest_ok && strcmp(wt(ep, 8, 0), "1 a1a2a3a4a5a6a7a8:1") == 0;
        take(e1);
        nest_ok = nest_ok && strcmp(wt(outer, 8, 0), "0") == 0;
        pthread_create(&th, NULL, write_later, (void *)(long)e1);
        w0 = wt(outer, 8, -1);
        pthread_join(th, &tr);
        nest_ok = nest_ok && strcmp(w0, "1 d1d2d3d4d5d6d7d8:1") == 0;
        take(e1);
        nest_ok = nest_ok && strcmp(ctls(ep, EPOLL_CTL_ADD, outer, EPOLLIN, 0), "ELOOP") == 0;
        int dupep = dup(ep);
        nest_ok = nest_ok && strcmp(ctls(ep, EPOLL_CTL_ADD, dupep, EPOLLIN, 0), "EINVAL") == 0;
        close(dupep);
        nest_ok = nest_ok && strcmp(ctls(outer, EPOLL_CTL_DEL, ep, 0, 0), "0") == 0;
    }
    printf("t: ep nested, as each kernel documents: %d\n", nest_ok);

    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
