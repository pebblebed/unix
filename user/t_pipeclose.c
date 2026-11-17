/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Both ends of a pipe closed at once, from two CPUs (PLAN.md, p4).
 * Hosted C against musl 1.2.5, run as init by the boot test, on the
 * shipped kernel and on the test-only one with a close's window
 * widened (build/pipeclose/; files/pipe_alloc.c, PIPE_CLOSE_WIDEN),
 * where a pipe freed inside a release of its own lock is a panic.
 *
 * A pipe was freed by the closer that found, under the pipe's lock,
 * no end open; the other closer could still be inside its release
 * of that lock. So, four parts, a pipe a round:
 *
 *   both     this thread closes the read end and another the write
 *            end, let go together, one of them late by a delay that
 *            changes with the round;
 *   reader   a thread asleep in a read of the empty pipe, the write
 *            end closed: the reader wakes to the end of the file
 *            and closes its end, on the heels of the closer's wake;
 *   writer   a thread asleep in a write to the full pipe, the read
 *            end closed: EPIPE (SIGPIPE ignored), and its close;
 *   many     MANY pipes, their read ends closed in a row by this
 *            thread and their write ends by another, at once, a
 *            reader asleep on one and a writer on another.
 *
 * Then the frames: the kernel's own count (/dev/null's
 * MEM_GETFRAMES, files/mem.h) at a quiet moment, before the parts
 * and after. A pipe is a frame (owner pipe) and a record of the
 * slab; every pipe made was closed at both ends, so the pipe
 * frames are as many as at the start and the slab's within what a
 * class keeps (user/t_frames.c has the account). */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <time.h>
#include <unistd.h>

#define MEM_GETFRAMES 0x89f8                         /* files/mem.h */
#define MEM_FRAMES_WORDS 19
#define TAG_SLAB 2
#define TAG_PIPE 9
#define SLAB_CLASSES 8
#define PIPE_SIZE 4096

#define BOTH_ROUNDS 200
#define SLEEP_ROUNDS 100
#define MANY_ROUNDS 20
#define MANY 32
#define WORKERS 3

enum { J_CLOSE, J_READ, J_FILL };

struct job {
    int kind;
    int id;                             /* the barrier's value, or 0 for none */
    int nfd;
    int fd[MANY];
};

struct worker {
    pthread_t th;
    int cmd[2];
};

static struct worker workers[WORKERS];
static int done_pipe[2];
static volatile int go, ready;

static void nap_ms(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, NULL);
}

/* A worker: a job from its pipe, the work, a byte back: 'y' for as
 * expected. */
static void *worker_main(void *arg)
{
    struct worker *w = arg;
    struct job j;
    static const char full[PIPE_SIZE];
    while (read(w->cmd[0], &j, sizeof j) == (ssize_t)sizeof j) {
        char ok = 'y', c;
        if (j.id != 0) {
            __atomic_add_fetch(&ready, 1, __ATOMIC_SEQ_CST);
            while (__atomic_load_n(&go, __ATOMIC_SEQ_CST) != j.id)
                ;
        }
        if (j.kind == J_READ && read(j.fd[0], &c, 1) != 0)
            ok = 'r';
        if (j.kind == J_FILL) {
            ssize_t n = write(j.fd[0], full, sizeof full);
            if (n == (ssize_t)sizeof full)
                n = write(j.fd[0], full, 1);
            if (n != -1 || errno != EPIPE)
                ok = 'w';
        }
        for (int i = 0; i < j.nfd; i++)
            if (close(j.fd[i]) != 0)
                ok = 'c';
        if (write(done_pipe[1], &ok, 1) != 1)
            break;
    }
    return NULL;
}

static int send_job(int w, const struct job *j)
{
    return write(workers[w].cmd[1], j, sizeof *j) == (ssize_t)sizeof *j ? 0 : -1;
}

static int collect(int n)
{
    int ok = 0;
    char c;
    for (int i = 0; i < n; i++)
        if (read(done_pipe[0], &c, 1) == 1 && c == 'y')
            ok++;
    return ok == n;
}

/* Let the workers at the barrier go, when `n` of them stand at it. */
static void release_at(int id, int n)
{
    while (__atomic_load_n(&ready, __ATOMIC_SEQ_CST) != n)
        ;
    __atomic_store_n(&ready, 0, __ATOMIC_SEQ_CST);
    __atomic_store_n(&go, id, __ATOMIC_SEQ_CST);
}

static void delay(int n)
{
    for (volatile int i = 0; i < n; i++)
        ;
}

static int both(int r)
{
    int fd[2];
    struct job j = { J_CLOSE, r + 1, 1, { 0 } };
    if (pipe(fd) != 0)
        return 0;
    j.fd[0] = fd[1];
    if (send_job(0, &j) != 0)
        return 0;
    release_at(j.id, 1);
    delay((r % 16) * 3000);
    return (close(fd[0]) == 0) & collect(1);
}

static int sleeper(int kind)
{
    int fd[2];
    struct job j = { kind, 0, 1, { 0 } };
    if (pipe(fd) != 0)
        return 0;
    j.fd[0] = fd[kind == J_READ ? 0 : 1];
    if (send_job(0, &j) != 0)
        return 0;
    nap_ms(1);
    return (close(fd[kind == J_READ ? 1 : 0]) == 0) & collect(1);
}

static int many(int r)
{
    int fd[MANY][2], ok = 1;
    struct job wr = { J_CLOSE, 1000 + r, 0, { 0 } };
    struct job rd = { J_READ, 0, 1, { 0 } }, fill = { J_FILL, 0, 1, { 0 } };
    for (int i = 0; i < MANY; i++)
        if (pipe(fd[i]) != 0)
            return 0;
    rd.fd[0] = fd[0][0];                /* a reader asleep on pipe 0 */
    fill.fd[0] = fd[1][1];              /* a writer asleep on pipe 1 */
    for (int i = 0; i < MANY; i++)
        if (i != 1)
            wr.fd[wr.nfd++] = fd[i][1];
    if (send_job(1, &rd) != 0 || send_job(2, &fill) != 0 || send_job(0, &wr) != 0)
        return 0;
    nap_ms(1);
    release_at(wr.id, 1);
    for (int i = 0; i < MANY; i++)
        if (i != 0)
            ok &= close(fd[i][0]) == 0;
    return ok & collect(3);
}

struct count { unsigned long w[MEM_FRAMES_WORDS]; };
static int frames_fd = -1;

static int read_count(struct count *c)
{
    return ioctl(frames_fd, MEM_GETFRAMES, c->w);
}

/* A quiet moment, as user/t_frames.c takes one: past the reaper's
 * period, two reads 100 ms apart with the same pipes and slab. */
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
        if (prev.w[TAG_PIPE] == c->w[TAG_PIPE] && prev.w[TAG_SLAB] == c->w[TAG_SLAB])
            return tries;
        prev = *c;
    }
    return 50;
}

int main(void)
{
    struct count base, end;
    int counted, n;
    setvbuf(stdout, NULL, _IOLBF, 0);
    signal(SIGPIPE, SIG_IGN);
    if (pipe(done_pipe) != 0)
        return 1;
    for (int i = 0; i < WORKERS; i++)
        if (pipe(workers[i].cmd) != 0 || pthread_create(&workers[i].th, NULL, worker_main, &workers[i]) != 0)
            return 1;
    n = both(0) + sleeper(J_READ) + sleeper(J_FILL) + many(0);     /* a round of each before the count */
    printf("t: pipeclose warmed %d of 4\n", n);
    frames_fd = open("/dev/null", O_RDONLY);
    counted = frames_fd >= 0 && quiet_count(&base) >= 0;

    n = 0;
    for (int r = 0; r < BOTH_ROUNDS; r++)
        n += both(r);
    printf("t: pipeclose both ends at once %d of %d\n", n, BOTH_ROUNDS);
    n = 0;
    for (int r = 0; r < SLEEP_ROUNDS; r++)
        n += sleeper(J_READ);
    printf("t: pipeclose a reader asleep %d of %d\n", n, SLEEP_ROUNDS);
    n = 0;
    for (int r = 0; r < SLEEP_ROUNDS; r++)
        n += sleeper(J_FILL);
    printf("t: pipeclose a writer asleep %d of %d\n", n, SLEEP_ROUNDS);
    n = 0;
    for (int r = 0; r < MANY_ROUNDS; r++)
        n += many(r);
    printf("t: pipeclose %d pipes at once %d of %d\n", MANY, n, MANY_ROUNDS);

    if (!counted) {
        printf("t: pipeclose no MEM_GETFRAMES on this kernel\n");
    } else {
        int tries = quiet_count(&end);
        long dp = (long)end.w[TAG_PIPE] - (long)base.w[TAG_PIPE];
        long ds = (long)end.w[TAG_SLAB] - (long)base.w[TAG_SLAB];
        printf("t: pipeclose frames: pipe %lu (%+ld) slab %lu (%+ld)%s\n", end.w[TAG_PIPE], dp,
               end.w[TAG_SLAB], ds, tries < 0 || tries >= 50 ? " NOT QUIET" : "");
        if (tries >= 0 && tries < 50 && dp == 0 && ds <= SLAB_CLASSES)
            printf("t: pipeclose frames back where they started\n");
        else
            printf("t: pipeclose frames FAILED\n");
    }
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
