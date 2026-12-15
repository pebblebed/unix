/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Every free frame held by user programs while the boot exercise runs
 * (PLAN.md, m4): the boot test's case "init=/bin/t_hold reports"
 * (test/boot/run.sh). Hosted C against musl 1.2.5, as init; not in
 * test/diff, since Linux meets the same program with its OOM killer.
 *
 * The parent execs holders (vfork, then execve of this image with
 * "holder"), each a process of its own, so no page is shared
 * copy-on-write between them and nobody needs a frame for a write
 * after the memory is gone. A holder maps anonymous memory and
 * writes a byte to each page (a page takes its frame at its first
 * write since PLAN.md's m5; at the call, untouched, until then),
 * stopping while WRITE_FLOOR frames are still free by the kernel's
 * own count (/dev/null's MEM_GETFRAMES, files/mem.h): a write that
 * found no frame would kill the holder and free all it held, and the
 * kernel keeps its last USER_FRAME_RESERVE frames from such writes.
 * Then it makes
 * epoll instances until it is refused (each takes a frame of its own,
 * files/epoll_alloc.c), and an eventfd whenever an epoll is refused
 * for want of memory (slab objects alone, files/eventfd_alloc.c):
 * an epoll whose frame was the last one is refused at its file's
 * record and gives the frame back, and that frame, which no epoll
 * could then take, the slab takes for the eventfd's records. So the
 * holder is out only when neither is to be had, with no frame free.
 * Refused for want of descriptors (EMFILE), it
 * says so and the parent execs another; refused for want of memory,
 * the machine is out, and that holder keeps taking whatever comes
 * back, every TOPUP_MS, for HOLD_MS. Meanwhile the parent asks for
 * new processes (vfork, each child gone at once), which must be
 * answered, made or refused, and never stop the kernel. Then the
 * holders are let go, and when they have exited a later program runs
 * (/bin/hello, which exits 7).
 *
 * Every line is one write (HACKING.md, "A line the boot harness
 * greps"). Nothing here writes a page it has not written before the
 * memory is gone: the parent and each holder write their stacks and
 * data first (say(), the report, the count's buffer), and a holder's
 * last write to what it maps is made with frames to spare. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define PG 4096ul
#define HOLDERS_MAX 64                  /* 64 * 1020 epolls: past 128 MB of frames */
#define HOLD_MS 2000
#define TOPUP_MS 10
#define VFORK_TRIES 50
#define FULL 1                          /* refused for want of descriptors */
#define OUT 2                           /* refused for want of memory */

struct report {
    long status;
    long pages;                         /* mapped */
    long epolls;
};

static void say(const char *fmt, ...)
{
    char b[256];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(b, sizeof b, fmt, ap);
    va_end(ap);
    if (n > (int)sizeof b - 1)
        n = sizeof b - 1;
    if (n > 0)
        (void)write(1, b, (size_t)n);
}

static long now_ms(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static void nap_ms(long ms)
{
    struct timespec t = { ms / 1000, (ms % 1000) * 1000000 };
    while (nanosleep(&t, &t) != 0 && errno == EINTR)
        ;
}

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: word 0 is the free frames */
#define MEM_FRAMES_WORDS 19
#define WRITE_FLOOR 192                 /* frames free when the writing stops: above
                                           USER_FRAME_RESERVE (64) and a check's stride */
#define STRIDE 32                       /* pages written between two reads of the count */
static unsigned long frames_w[MEM_FRAMES_WORDS] = { 1 };

/* Map 1 MB at a time and write each page while the kernel counts
 * more than WRITE_FLOOR frames free; the pages written. With no
 * count to read, none: the epolls take the frames. */
static long map_all(void)
{
    long pages = 0;
    int fd = open("/dev/null", O_RDONLY);
    while (fd >= 0) {
        char *q = mmap(0, 1ul << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (q == MAP_FAILED)
            break;
        for (unsigned long o = 0; o < (1ul << 20); o += PG) {
            if (o / PG % STRIDE == 0 &&
                (ioctl(fd, MEM_GETFRAMES, frames_w) != 0 || frames_w[0] < WRITE_FLOOR + STRIDE)) {
                close(fd);
                return pages;
            }
            q[o] = 1;
            pages++;
        }
    }
    if (fd >= 0)
        close(fd);
    return pages;
}

/* epoll instances until refused, an eventfd at each refusal for want
 * of memory until that is refused too: FULL for EMFILE, OUT otherwise. */
static long epoll_all(long *n)
{
    for (;;) {
        if (epoll_create1(0) >= 0) {
            (*n)++;
            continue;
        }
        if (errno == EMFILE)
            return FULL;
        if (eventfd(0, 0) < 0)
            return errno == EMFILE ? FULL : OUT;
    }
}

static int holder(int rep, int rel)
{
    struct report r = { 0, 0, 0 };
    int e = eventfd(0, 0);              /* the call's page, read while there are frames */
    if (e >= 0)
        close(e);
    r.pages = map_all();
    r.status = epoll_all(&r.epolls);
    if (write(rep, &r, sizeof r) != sizeof r)
        return 1;
    close(rep);
    struct pollfd p = { .fd = rel, .events = POLLIN };
    if (r.status == FULL) {
        while (poll(&p, 1, -1) != 1)
            ;
        return 0;
    }
    /* The one that found the machine out: take what comes back. */
    while (poll(&p, 1, TOPUP_MS) == 0)
        if (epoll_create1(0) < 0)       /* a frame if one came back; a page mapped would take none */
            (void)eventfd(0, 0);        /* or the slab's next, as above */
    return 0;
}

static pid_t holder_pid[HOLDERS_MAX];

int main(int argc, char **argv)
{
    if (argc == 4 && strcmp(argv[1], "holder") == 0)
        return holder(atoi(argv[2]), atoi(argv[3]));

    /* A holder keeps the report's write end and the release's read
     * end, and no other: the parent's close of the release's write end
     * is then every holder's end of file. */
    int rep[2], rel[2];
    if (pipe2(rep, O_CLOEXEC) != 0 || pipe2(rel, O_CLOEXEC) != 0 ||
        fcntl(rep[1], F_SETFD, 0) != 0 || fcntl(rel[0], F_SETFD, 0) != 0) {
        say("t: hold pipes: %s\n", strerror(errno));
        for (;;)
            pause();
    }
    char a2[16], a3[16];
    snprintf(a2, sizeof a2, "%d", rep[1]);
    snprintf(a3, sizeof a3, "%d", rel[0]);
    say("t: hold start\n");
    long t0 = now_ms();

    int holders = 0, out = 0;
    long pages = 0, epolls = 0;
    while (!out && holders < HOLDERS_MAX) {
        pid_t pid = vfork();
        if (pid == 0) {
            char *av[] = { argv[0], "holder", a2, a3, NULL };
            execv("/bin/t_hold", av);
            _exit(127);
        }
        if (pid < 0) {                  /* no memory for the process itself */
            out = 1;
            break;
        }
        /* Its report, or its exit: an exec refused, or a holder gone
         * before it could say (either is the machine out). */
        struct pollfd p = { .fd = rep[0], .events = POLLIN };
        int dead = 0;
        while (poll(&p, 1, 100) != 1)
            if (waitpid(pid, 0, WNOHANG) == pid) {
                dead = 1;
                break;
            }
        struct report r;
        if (dead || read(rep[0], &r, sizeof r) != sizeof r) {
            out = 1;
            break;
        }
        holder_pid[holders++] = pid;
        pages += r.pages;
        epolls += r.epolls;
        if (r.status == OUT)
            out = 1;
    }
    long t1 = now_ms();
    say("t: hold exhausted: %d holders, %ld pages mapped, %ld epolls, out %d, after %ld ms\n",
        holders, pages, epolls, out, t1 - t0);

    /* At the top, while it lasts: new processes, made or refused. */
    int made = 0, eagain = 0, enomem = 0, other = 0;
    long until = t1 + HOLD_MS;
    for (int i = 0; i < VFORK_TRIES && now_ms() < until; i++) {
        pid_t pid = vfork();
        if (pid == 0)
            _exit(0);
        if (pid < 0) {
            if (errno == EAGAIN)
                eagain++;
            else if (errno == ENOMEM)
                enomem++;
            else
                other++;
        } else {
            made++;
            waitpid(pid, 0, 0);
        }
        nap_ms(TOPUP_MS);
    }
    if (now_ms() < until)
        nap_ms(until - now_ms());
    say("t: hold at the top: %d new processes made, %d refused (EAGAIN %d, ENOMEM %d, other %d)\n",
        made, eagain + enomem + other, eagain, enomem, other);

    close(rel[1]);                      /* let them go */
    int gone = 0;
    for (int i = 0; i < holders; i++)
        if (waitpid(holder_pid[i], 0, 0) == holder_pid[i])
            gone++;
    say("t: hold released: %d of %d holders exited after %ld ms\n", gone, holders, now_ms() - t0);

    nap_ms(1000);                       /* the exercise's lines, after */
    int st = 0;
    pid_t pid = vfork();
    if (pid == 0) {
        char *av[] = { "hello", NULL };
        execv("/bin/hello", av);
        _exit(127);
    }
    if (pid > 0)
        waitpid(pid, &st, 0);
    say("t: hold later program: %s, exit %d\n", pid > 0 ? "ran" : "not made",
        pid > 0 && WIFEXITED(st) ? WEXITSTATUS(st) : -1);
    say("t: hold done after %ld ms\n", now_ms() - t0);
    for (;;)
        pause();
}
