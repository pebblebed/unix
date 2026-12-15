/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The same static musl binary runs as init on both kernels. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/wait.h>
#include <unistd.h>
#include "frame_words.h"

_Static_assert(sizeof(struct flock) == 32 && offsetof(struct flock, l_type) == 0 &&
               offsetof(struct flock, l_whence) == 2 && offsetof(struct flock, l_start) == 8 &&
               offsetof(struct flock, l_len) == 16 && offsetof(struct flock, l_pid) == 24, "flock ABI");

static const char path[] = "/tmp/locks";
static int a, b;
static pid_t parent;

static int result(int r) { return r < 0 ? errno : r; }

static int set(int fd, int cmd, int type, int where, off_t start, off_t len)
{
    struct flock l = {.l_type = type, .l_whence = where, .l_start = start, .l_len = len};
    return result(fcntl(fd, cmd, &l));
}

static int lock(int fd, int type, off_t start, off_t len)
{
    return set(fd, F_SETLK, type, SEEK_SET, start, len);
}

static void query(off_t start)
{
    struct flock l = {.l_type = F_WRLCK, .l_whence = SEEK_SET, .l_start = start, .l_len = 1};
    int r = result(fcntl(a, F_GETLK, &l));
    printf("t: query %ld result %d type %d origin %d start %ld len %ld parent %d\n",
           start, r, l.l_type, l.l_whence, l.l_start, l.l_len, l.l_pid == parent);
}

static void collect(pid_t child)
{
    int status;
    if (child < 0 || waitpid(child, &status, 0) != child || status)
        puts("t: child failed");
}

static void inspect(void)
{
    fflush(stdout);
    pid_t child = fork();
    if (!child) {
        query(10);
        query(15);
        query(20);
        query(25);
        query(31);
        query(50);
        printf("t: child read %d\n", lock(b, F_RDLCK, 10, 1));
        printf("t: child write %d\n", lock(b, F_WRLCK, 10, 1));
        printf("t: child adjacent %d\n", lock(a, F_WRLCK, 40, 10));
        fflush(stdout);
        _exit(0);
    }
    collect(child);
}

static void caught(int sig) { (void)sig; }

enum action { UNLOCK, LAST_CLOSE, INTERRUPT, DEADLOCK };

/* The child closes its inherited copy of the parent's flock fd.
 * Announce readiness after a conflicting nonblocking attempt. */
static void block(int posix, enum action action)
{
    int p[2];
    pipe(p);
    int holder = open(path, O_RDWR);
    int r = posix ? lock(holder, F_WRLCK, 0, 1) : result(flock(holder, LOCK_EX));
    printf("t: hold %d action %d result %d\n", posix, action, r);
    fflush(stdout);
    pid_t child = fork();
    if (!child) {
        struct sigaction sa = {.sa_handler = caught};
        sigaction(SIGUSR1, &sa, NULL);
        close(holder);
        close(p[0]);
        if (action == DEADLOCK)
            printf("t: second holder %d\n", lock(b, F_WRLCK, 1, 1));
        r = posix ? lock(b, F_WRLCK, 0, 1) : result(flock(b, LOCK_EX | LOCK_NB));
        printf("t: would block %d\n", r);
        fflush(stdout);
        write(p[1], "x", 1);
        r = posix ? set(b, F_SETLKW, F_WRLCK, SEEK_SET, 0, 1) : result(flock(b, LOCK_EX));
        printf("t: blocking result %d\n", r);
        if (!posix && !r)
            flock(b, LOCK_UN);
        fflush(stdout);
        _exit(0);
    }
    close(p[1]);
    char c;
    if (read(p[0], &c, 1) == 1) {
        usleep(100000);
        if (action == DEADLOCK) {
            printf("t: cycle %d\n", set(a, F_SETLKW, F_WRLCK, SEEK_SET, 1, 1));
            fflush(stdout);
        }
        if (action == INTERRUPT)
            kill(child, SIGUSR1);
        else if (action == LAST_CLOSE)
            close(holder);
        else if (posix)
            lock(holder, F_UNLCK, 0, 0);
        else
            flock(holder, LOCK_UN);
    }
    close(p[0]);
    collect(child);
    if (action != LAST_CLOSE)
        close(holder);
}

/* The frames that are free, the slab's or a kernel test's, as one
 * sum at a quiet reading, or -1 on the reference kernel; and the
 * thread units, 0 there (frame_words.h has why each). */
static long frames(unsigned long *units)
{
    unsigned long w[FRAME_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    int ours = frame_words_quiet(fd, w) == 0;
    close(fd);
    *units = ours ? w[8] : 0;
    return ours ? frames_loose(w) : -1;
}

/* Eight more rounds of step leave no fewer such frames. They are
 * the whole kernel's: rounds in which the kernel made a thread unit
 * are taken again (frame_words.h). */
static int recovered(int (*step)(void), int *r)
{
    long before, after;
    unsigned long units, units_after;
    for (int pass = 1;; pass++) {
        before = frames(&units);
        for (int i = 0; i < 8; i++)
            *r |= step();
        after = frames(&units_after);
        if (units == units_after || pass == FRAME_TRIES)
            break;
        puts("d: frames taken again: a thread unit was born");
    }
    return before == -1 || (units == units_after && after >= before);
}

static int churn(void)
{
    int fd = open(path, O_RDWR);
    int r = flock(fd, LOCK_EX | LOCK_NB);
    for (int i = 0; i < 256; i++)
        r |= lock(fd, F_WRLCK, i * 2, 1);
    r |= lock(fd, F_UNLCK, 0, 256);
    return r | close(fd);
}

enum { ROUNDS = 512 };
static pthread_barrier_t start;
static int grant_error;

static void *grant(void *arg)
{
    (void)arg;
    for (int i = 0; i < ROUNDS; i++) {
        pthread_barrier_wait(&start);
        grant_error |= lock(a, F_WRLCK, 1, 1);
    }
    return NULL;
}

/* A different table must be able to lock the released bytes. */
static int released(int len)
{
    fflush(stdout);
    pid_t child = fork();
    if (!child)
        _exit(lock(a, F_WRLCK, 0, len) != 0);
    int status;
    return child > 0 && waitpid(child, &status, 0) == child && status == 0;
}

static int race(void)
{
    pthread_t thread;
    if (pthread_barrier_init(&start, NULL, 2))
        return -1;
    if (pthread_create(&thread, NULL, grant, NULL)) {
        pthread_barrier_destroy(&start);
        return -1;
    }
    int r = lock(a, F_WRLCK, 0, 1);
    for (int i = 0; i < ROUNDS; i++) {
        int fd = dup(a);
        pthread_barrier_wait(&start);
        r |= close(fd);
    }
    r |= pthread_join(thread, NULL);
    pthread_barrier_destroy(&start);
    /* Byte zero predates every close. The last grant on byte one
     * may win the race, but cannot survive a close after join. */
    r |= !released(1);
    r |= close(dup(a));
    r |= !released(2);
    return r | grant_error;
}

static int unlocked(void)
{
    int r = 0;
    for (int i = 0; i < ROUNDS; i++)
        r |= close(open(path, O_RDWR));
    return r;
}

int main(void)
{
    parent = getpid();
    a = open(path, O_RDWR | O_CREAT | O_TRUNC, 0600);
    b = open(path, O_RDWR);
    int ro = open(path, O_RDONLY), wo = open(path, O_WRONLY), op = open(path, O_PATH);
    printf("t: setup %d\n", a >= 0 && b >= 0 && ro >= 0 && wo >= 0 && op >= 0);
    printf("t: path %d %d %d\n", result(flock(op, LOCK_SH)), lock(op, F_RDLCK, 0, 1),
           set(op, F_GETLK, F_WRLCK, SEEK_SET, 0, 1));
    printf("t: access %d %d\n", lock(ro, F_WRLCK, 0, 1), lock(wo, F_RDLCK, 0, 1));
    close(op);
    close(ro);
    close(wo);
    int bad[] = {0, LOCK_NB, LOCK_SH | LOCK_EX, LOCK_EX | LOCK_UN, 16, 17};
    for (unsigned i = 0; i < sizeof bad / sizeof *bad; i++)
        printf("t: operation %d result %d\n", bad[i], result(flock(a, bad[i])));
    printf("t: shared %d\n", result(flock(a, LOCK_SH)));
    printf("t: compatible %d\n", result(flock(b, LOCK_SH | LOCK_NB)));
    printf("t: failed upgrade %d\n", result(flock(a, LOCK_EX | LOCK_NB)));
    printf("t: other upgrades %d\n", result(flock(b, LOCK_EX | LOCK_NB)));
    printf("t: downgrade %d\n", result(flock(b, LOCK_SH)));
    printf("t: reader %d\n", result(flock(a, LOCK_SH | LOCK_NB)));
    flock(b, LOCK_UN);
    printf("t: upgrade %d\n", result(flock(a, LOCK_EX | LOCK_NB)));
    int d = dup(a);
    close(a);
    printf("t: dup retained %d\n", result(flock(b, LOCK_SH | LOCK_NB)));
    a = dup(d);
    printf("t: dup unlock %d\n", result(flock(d, LOCK_UN | LOCK_NB)));
    printf("t: after unlock %d\n", result(flock(b, LOCK_EX | LOCK_NB)));
    fflush(stdout);
    pid_t child = fork();
    if (!child)
        _exit(flock(b, LOCK_UN) != 0);
    collect(child);
    printf("t: fork unlock %d\n", result(flock(a, LOCK_EX | LOCK_NB)));
    printf("t: independent %d\n", lock(b, F_WRLCK, 10, 30));
    printf("t: replace %d\n", lock(a, F_RDLCK, 15, 10));
    printf("t: split %d\n", lock(a, F_UNLCK, 20, 2));
    printf("t: owner query ");
    struct flock l = {.l_type = F_RDLCK};
    int r = fcntl(b, F_GETLK, &l);
    printf("%d %d\n", r, l.l_type);
    inspect();
    printf("t: coalesce %d\n", lock(b, F_WRLCK, 15, 10));
    printf("t: infinity %d\n", lock(b, F_RDLCK, 50, 0));
    inspect();
    close(d);
    puts("t: after closing a duplicate");
    inspect();
    flock(a, LOCK_UN);
    ftruncate(a, 60);
    lseek(a, 30, SEEK_SET);
    printf("t: current %d\n", set(a, F_SETLK, F_WRLCK, SEEK_CUR, -10, -10));
    printf("t: end %d\n", set(a, F_SETLK, F_RDLCK, SEEK_END, -10, 0));
    inspect();
    int other = open("/dev/null", O_RDONLY);
    dup2(other, b);
    close(other);
    close(b);
    b = open(path, O_RDWR);
    puts("t: after dup2 over independent descriptor");
    inspect();
    printf("t: invalid %d %d %d %d\n", lock(a, F_RDLCK, 1, -2), lock(a, 3, 0, 0),
           set(a, F_GETLK, F_UNLCK, SEEK_SET, 0, 0), set(a, F_SETLK, F_RDLCK, 3, 0, 1));
    printf("t: overflow %d %d\n", lock(a, F_WRLCK, INT64_MAX, 2),
           set(a, F_SETLK, F_WRLCK, SEEK_CUR, INT64_MAX, 1));
    printf("t: fault %d\n", result(fcntl(a, F_GETLK, (void *)1)));
    block(0, UNLOCK);
    block(0, LAST_CLOSE);
    block(0, INTERRUPT);
    block(1, UNLOCK);
    block(1, INTERRUPT);
    block(1, DEADLOCK);
    r = churn();
    int back = recovered(churn, &r);
    printf("t: churn %d frames recovered %d\n", r, back);
    printf("t: close race %d\n", race());
    r = unlocked();
    back = recovered(unlocked, &r);
    printf("t: unlocked closes %d frames recovered %d\n", r, back);
    close(a);
    close(b);
    unlink(path);
    puts("t: done");
    fflush(stdout);
    for (;;)
        pause();
}
