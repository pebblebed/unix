/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A measurement, not a differential test (PLAN.md, m2): whether frames
 * are lost across process lifetimes. Hosted C against musl 1.2.5, run
 * as init. The count is the kernel's own, read from /dev/null by this
 * kernel's request MEM_GETFRAMES (files/mem.h): frame_nfree and a
 * census of the frame table by owner tag. A round forks NPROC
 * children that all live at once, each doing the workload its name
 * says, and reaps them all; the count is read at a quiet moment
 * (after the reaper's period, two reads that agree) at the start and
 * after rounds 1, 2, 5, 10 and 50. The workload is argv[0]'s name
 * after "t_frames_" (links in user/t_frames.manifest), or argv[1]:
 *
 *   fork    fork alone: the child waits for the round's end, exits
 *   exec    the child execs this program, which waits and exits
 *   mmap    exec, then 64 anonymous pages mapped, touched, 32 unmapped
 *   thread  exec, then a second thread alive until the round's end
 *   pipe    exec, then a pipe and two files opened
 *   full    exec and all of mmap, thread and pipe
 *   kill    full, and the children killed by SIGKILL, not released
 *   big     fork and exec /bin/t_bigro hold (n1k2's), then killed
 *   check   the boot test's case (test/boot/run.sh): full, CHECK_PROCS
 *           a round, CHECK_ROUNDS rounds, and a verdict (below)
 *
 * The verdict. With every child reaped, the frames that only a
 * process holds (owner user, pipe, stage, fdt, epoll) are as many as
 * at the start, after every round; the thread cache's units, which
 * are never given back (threads/INVARIANTS.md), may grow while more
 * threads are alive at once than ever before, each with its frames
 * and its share of the slab; and a round that made no new unit (the
 * fpu count, a frame a unit) leaves every count where the round
 * before left it, but the slab's: a class keeps one empty frame
 * when no other of its frames has room (memory_management/
 * INVARIANTS.md, "A frame goes back"), so which classes keep one
 * moves with the boot exercise's passing objects, and the slab may
 * stand up to SLAB_CLASSES frames above its least over those rounds,
 * the free count as many below. That needs SETTLED_MIN such rounds,
 * and a leak of a few objects a process outgrows the slack in them.
 * Linux has no
 * MEM_GETFRAMES (ENOTTY), and the program says so. */
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MEM_GETFRAMES 0x89f8                         /* files/mem.h */
#define MEM_FRAMES_WORDS 19
#define NPROC 100
#define CHECK_PROCS 50
#define CHECK_ROUNDS 8
#define SETTLED_MIN 3
#define SLAB_CLASSES 8                               /* 16 to KMALLOC_MAX bytes (slab.h) */
#define READY_FD 3                                   /* the child's end of the ready pipe */
#define HOLD_FD 4                                    /* the read end of the round's barrier */

static const char *tag_name[16] = {
    "free", "boot", "slab", "test", "pt", "kstack", "user", "exec",
    "fpu", "pipe", "stage", "fdt", "epoll/virtio", "zero", "14", "15",
};

struct count { unsigned long w[MEM_FRAMES_WORDS]; };

static int frames_fd = -1;

static int read_count(struct count *c)
{
    return ioctl(frames_fd, MEM_GETFRAMES, c->w);
}

static void nap_ms(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, NULL);
}

/* Free means free: frame_nfree with the busy threads' passing test
 * frames given back (each holds one for an instant: start.c,
 * frame_round). */
static unsigned long quiet_free(const struct count *c) { return c->w[0] + c->w[3]; }

/* The same frames held, by every owner and the stack cache; the
 * thread cache's count and the live threads move with the boot
 * exercise's spawner, whose threads come and go (start.c). */
static int same(const struct count *a, const struct count *b)
{
    for (int i = 1; i <= 16; i++)
        if (i != 3 && a->w[i] != b->w[i])
            return 0;
    return quiet_free(a) == quiet_free(b);
}

/* A quiet moment: past the reaper's period (REAP_TICKS, 200 ms), two
 * reads 100 ms apart that agree but for the test frames in passing. */
static int quiet_count(struct count *c)
{
    struct count prev;
    nap_ms(300);
    if (read_count(&prev) != 0)
        return -1;
    for (int tries = 0; tries < 50; tries++) {
        nap_ms(100);
        if (read_count(c) != 0)
            return -1;
        if (same(&prev, c))
            return tries;
        prev = *c;
    }
    return 50;
}

static void print_count(const char *what, int round, const struct count *c, const struct count *base, int tries)
{
    printf("t: frames %s round %d free %lu (%+ld)", what, round, quiet_free(c),
           (long)quiet_free(c) - (long)quiet_free(base));
    for (int t = 1; t < 16; t++)
        if (t != 3 && (c->w[t] != 0 || base->w[t] != 0))
            printf(" %s %lu (%+ld)", tag_name[t], c->w[t], (long)c->w[t] - (long)base->w[t]);
    printf(" stackcache %lu tcache %lu live %lu", c->w[16], c->w[17], c->w[18]);
    printf(tries >= 50 ? " NOT QUIET\n" : "\n");
    fflush(stdout);
}

/* --- the child's work, after the exec ------------------------------ */

static void *thread_main(void *arg)
{
    char b;
    (void)arg;
    while (read(HOLD_FD, &b, 1) > 0)
        ;
    return NULL;
}

static int has(const char *w, const char *what)
{
    return strcmp(w, what) == 0 || (strcmp(w, "full") == 0 || strcmp(w, "kill") == 0);
}

static int child(const char *w)
{
    pthread_t th;
    int threaded = 0, fds[2] = { -1, -1 }, a = -1, b = -1;
    if (has(w, "mmap")) {
        char *p = mmap(NULL, 64 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED)
            return 2;
        for (int i = 0; i < 64; i++)
            p[i * 4096] = (char)i;
        if (munmap(p + 32 * 4096, 32 * 4096) != 0)
            return 3;
    }
    if (has(w, "pipe")) {
        if (pipe(fds) != 0)
            return 4;
        a = open("/dev/null", O_RDWR);
        b = open("/bin/t_frames", O_RDONLY);
        char c;
        if (a < 0 || b < 0 || read(b, &c, 1) != 1 || write(fds[1], &c, 1) != 1)
            return 5;
    }
    if (has(w, "thread")) {
        if (pthread_create(&th, NULL, thread_main, NULL) != 0)
            return 6;
        threaded = 1;
    }
    char r = 'y', c;
    write(READY_FD, &r, 1);
    while (read(HOLD_FD, &c, 1) > 0)
        ;
    if (threaded)
        pthread_join(th, NULL);
    return 0;
}

/* --- the rounds ----------------------------------------------------- */

static int round_of(const char *w, int nproc)
{
    int ready[2], hold[2];
    pid_t kids[NPROC];
    int started = 0, got = 0, bad = 0;
    int big = strcmp(w, "big") == 0, killed = big || strcmp(w, "kill") == 0;
    if (pipe(ready) != 0 || pipe(hold) != 0)
        return -1;
    for (int i = 0; i < nproc; i++) {
        pid_t pid = fork();
        if (pid == 0) {
            int r = fcntl(ready[1], F_DUPFD, 16), h = fcntl(hold[0], F_DUPFD, 16);
            close(ready[0]);
            close(ready[1]);
            close(hold[0]);
            close(hold[1]);
            close(frames_fd);
            dup2(r, READY_FD);
            dup2(h, HOLD_FD);
            close(r);
            close(h);
            if (strcmp(w, "fork") == 0)
                _exit(child(w));
            char *argv[] = { big ? "/bin/t_bigro" : "/bin/t_frames", big ? "hold" : "child", (char *)w, NULL };
            char *envp[] = { NULL };
            execve(argv[0], argv, envp);
            _exit(1);
        }
        if (pid > 0)
            kids[started++] = pid;
    }
    close(ready[1]);
    close(hold[0]);
    char c;
    while (got < started && read(ready[0], &c, 1) == 1) {
        got++;
        bad += c != 'y';
    }
    close(ready[0]);
    if (killed)
        for (int i = 0; i < started; i++)
            kill(kids[i], SIGKILL);
    close(hold[1]);
    int ok = 0;
    for (int i = 0; i < started; i++) {
        int st;
        if (waitpid(kids[i], &st, 0) == kids[i] &&
            (killed ? WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL : WIFEXITED(st) && WEXITSTATUS(st) == 0))
            ok++;
    }
    return started == nproc && got == nproc && bad == 0 && ok == nproc ? 0 : -1;
}

/* The frames only processes hold: owner user, pipe, stage, fdt and
 * epoll (frame.h's tags 6, 9, 10, 11 and 12). */
static int procs_level(const struct count *c, const struct count *base)
{
    static const int tags[] = { 6, 9, 10, 11, 12 };
    for (unsigned i = 0; i < sizeof tags / sizeof tags[0]; i++)
        if (c->w[tags[i]] != base->w[tags[i]])
            return 0;
    return 1;
}

/* Every owner's count and the stack cache's the same, the slab's
 * apart. */
static int same_but_slab(const struct count *a, const struct count *b)
{
    for (int i = 1; i <= 16; i++)
        if (i != 2 && i != 3 && a->w[i] != b->w[i])
            return 0;
    return quiet_free(a) + a->w[2] == quiet_free(b) + b->w[2];
}

static int check(void)
{
    struct count base, prev, c;
    int failed = 0, settled = 0, grew = 0;
    unsigned long slab_least = ~0ul;
    printf("t: frames check, %d processes a round, %d rounds\n", CHECK_PROCS, CHECK_ROUNDS);
    if (quiet_count(&base) >= 50)
        failed = 1;
    print_count("check", 0, &base, &base, 0);
    prev = base;
    for (int r = 1; r <= CHECK_ROUNDS; r++) {
        if (round_of("full", CHECK_PROCS) != 0) {
            printf("t: frames check round %d: a child failed\n", r);
            failed = 1;
        }
        int tries = quiet_count(&c);
        print_count("check", r, &c, &base, tries);
        if (tries >= 50)
            failed = 1;
        if (!procs_level(&c, &base)) {
            printf("t: frames check round %d: frames a process holds left behind\n", r);
            failed = 1;
        }
        if (r >= 2 && c.w[8] == prev.w[8]) {
            settled++;
            if (prev.w[2] < slab_least)
                slab_least = prev.w[2];
            if (c.w[2] < slab_least)
                slab_least = c.w[2];
            if (!same_but_slab(&c, &prev) || c.w[2] > slab_least + SLAB_CLASSES) {
                printf("t: frames check round %d: no new unit and %ld frames fewer free\n", r,
                       (long)quiet_free(&prev) - (long)quiet_free(&c));
                failed = 1;
            }
        } else if (r >= 2) {
            grew++;
        }
        prev = c;
    }
    if (settled < SETTLED_MIN) {
        printf("t: frames check only %d rounds made no new unit\n", settled);
        failed = 1;
    }
    if (!failed)
        printf("t: frames check level held: %d rounds of %d made no new unit and moved no frame, "
               "%d grew the units to %lu\n", settled, CHECK_ROUNDS - 1, grew, c.w[8]);
    else
        printf("t: frames check FAILED\n");
    printf("t: done\n");
    fflush(stdout);
    return failed;
}

int main(int argc, char **argv)
{
    if (argc >= 3 && strcmp(argv[1], "child") == 0)
        return child(argv[2]);
    const char *w = strrchr(argv[0], '_');
    w = argc >= 2 ? argv[1] : (w != NULL && strncmp(w - 6, "frames", 6) == 0 ? w + 1 : "full");
    int rounds = 50;
    const char *rs = getenv("FRAMES_ROUNDS");
    if (rs != NULL)
        rounds = atoi(rs);
    frames_fd = open("/dev/null", O_RDONLY);
    struct count base, c;
    if (frames_fd < 0 || read_count(&base) != 0) {
        printf("t: frames no MEM_GETFRAMES on this kernel\n");
        fflush(stdout);
        for (;;)
            pause();
    }
    if (strcmp(w, "check") == 0) {
        check();
        for (;;)
            pause();
    }
    printf("t: frames workload %s, %d processes a round, %d rounds\n", w, NPROC, rounds);
    int tries = quiet_count(&base);
    print_count(w, 0, &base, &base, tries);
    for (int r = 1; r <= rounds; r++) {
        if (round_of(w, NPROC) != 0)
            printf("t: frames %s round %d: a child failed\n", w, r);
        if (r == 1 || r == 2 || r == 5 || r == 10 || r == 20 || r == 50 || r == rounds) {
            tries = quiet_count(&c);
            print_count(w, r, &c, &base, tries);
        }
    }
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
