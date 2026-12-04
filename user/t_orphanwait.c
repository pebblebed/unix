/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of a zombie handed to init (proc/INVARIANTS.md, "A wait
 * follows the release", the zombie given to a new parent; PEB-1156):
 * when a process exits, its children become init's, and one of them
 * that is already a zombie is init's to collect at once: an init
 * asleep in wait4 is woken for it, and sent SIGCHLD, as on the
 * reference kernel. A differential test (test/diff/run.sh,
 * syscall/ABI.md): hosted C against musl 1.2.5, run as init on the
 * reference kernel and on this one; no typed input.
 *
 * A round, with this process, init, asleep in a wait for any child
 * throughout. P, its child, lives through the round and waits for
 * nobody. C, P's child, makes G and exits, so that G becomes
 * init's; nothing wakes init for C, which is P's. Two cases of G:
 *   long a zombie when C exits: C waits for the end-of-file of a
 *     pipe only G held and then sleeps before it exits;
 *   still exiting when C exits: G has written SLOW bytes of its
 *     own, which its exit is slow to give back, and has a child K
 *     that tells C the moment its own parent is no longer G, which
 *     is when G's exit has begun; C exits at once.
 * In each the line is the count of rounds in which init's wait
 * returned G. A round ends by collecting P and then C, which is
 * init's zombie once P has gone, so that the next round's wait
 * finds no zombie but its own G. A last case is the first with a
 * SIGCHLD handler in place of the wait: the count of rounds the
 * handler ran and its wait with WNOHANG found G. */
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define ROUNDS 8
#define SLOW (8l << 20)

static void nap_ms(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, NULL);
}

/* C: make G, see it a zombie (or, `early`, only that its exit has
 * begun), say G's pid and its own on `id`, and exit. */
static void middle(int early, int id)
{
    int eof[2], told[2];
    char c = 0;
    pipe(eof);
    pipe(told);
    pid_t g = fork();
    if (g == 0) {
        close(eof[0]);
        if (early) {
            pid_t me = getpid();
            if (fork() == 0) {              /* K: outlives G, tells C */
                close(eof[1]);
                while (getppid() == me)
                    ;
                write(told[1], &c, 1);
                pause();
                _exit(0);
            }
            char *m = mmap(NULL, SLOW, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (m != MAP_FAILED)
                memset(m, 1, SLOW);
        }
        _exit(0);
    }
    close(eof[1]);
    if (early) {
        read(told[0], &c, 1);
    } else {
        read(eof[0], &c, 1);                /* G's descriptors are closed */
        nap_ms(100);                        /* and G is long a zombie */
    }
    pid_t ids[2] = { g, getpid() };
    write(id, ids, sizeof ids);
    _exit(0);
}

static volatile sig_atomic_t chld_pid;

static void on_chld(int sig)
{
    (void)sig;
    pid_t r = waitpid(-1, NULL, WNOHANG);
    if (r > 0)
        chld_pid = r;
}

/* One round: 1 if init's wait (or its handler's) returned G. */
static int round_of(int early, int handler)
{
    int hold[2], id[2];
    char c = 0;
    pid_t ids[2] = { 0, 0 }, r;
    pipe(hold);
    pipe(id);
    chld_pid = 0;
    pid_t p = fork();
    if (p == 0) {                           /* P: lives on, waits for nobody */
        close(hold[1]);
        signal(SIGCHLD, SIG_DFL);
        if (fork() == 0)
            middle(early, id[1]);
        read(hold[0], &c, 1);
        _exit(0);
    }
    close(hold[0]);
    if (handler) {
        while (chld_pid == 0)
            pause();
        r = chld_pid;
    } else {
        r = waitpid(-1, NULL, 0);           /* asleep before G is ours */
    }
    read(id[0], ids, sizeof ids);
    close(id[0]);
    close(id[1]);
    signal(SIGCHLD, SIG_DFL);
    close(hold[1]);                         /* P goes, and C, its zombie, is init's too */
    while (waitpid(p, NULL, 0) != p)
        ;
    while (waitpid(ids[1], NULL, 0) != ids[1])
        ;                                   /* so that the next round's wait finds none but its G */
    return r == ids[0];
}

/* K of each `early` round is init's and still paused: end them. */
static void sweep(void)
{
    signal(SIGTERM, SIG_IGN);
    kill(-1, SIGTERM);
    while (waitpid(-1, NULL, 0) > 0)
        ;
}

int main(void)
{
    int n;
    setvbuf(stdout, NULL, _IOLBF, 0);

    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_of(0, 0);
    printf("t: a zombie given to init wakes its wait: %d of %d\n", n, ROUNDS);

    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_of(1, 0);
    sweep();
    printf("t: a child given to init while it exits wakes its wait: %d of %d\n", n, ROUNDS);

    n = 0;
    for (int i = 0; i < ROUNDS; i++) {
        struct sigaction sa;
        memset(&sa, 0, sizeof sa);
        sa.sa_handler = on_chld;
        sigaction(SIGCHLD, &sa, NULL);
        n += round_of(0, 1);
    }
    printf("t: a zombie given to init sends it SIGCHLD: %d of %d\n", n, ROUNDS);

    printf("t: done\n");
    for (;;)
        pause();
}
