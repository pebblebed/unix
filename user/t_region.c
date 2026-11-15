/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The region allocator's record pool under many processes (PLAN.md,
 * c20), for the differential harness (test/diff). Each process has a
 * descriptor table and each thread a kernel stack, and both are runs
 * of the kernel virtual area (vm/kva_region.h): clone takes the
 * thread first and the table second, so the tables of processes made
 * one after another lie between their stacks. A stack stays with its
 * thread's unit when the thread is reaped; a table is returned when
 * its process exits, and leaves a free extent between two stacks.
 * The allocator keeps one record a free extent.
 *
 * So: make many processes, each asleep; have every other one exit,
 * then the rest (after the first pass the free extents are the most
 * the tables made between cached units can leave, after the second
 * one for every table that lay between two stacks); then make and
 * reap processes again, twice, which the kernel must still do. With
 * a pool of 256 records the second pass was a kernel panic ("out of
 * extent records") once the free extents had taken them all, at 285
 * processes and not at 278. The pool is now sized from the cap on
 * threads and the panic is dead by proof (vm/kva_region_pool.lean).
 * The number made is not printed: it is the same on both kernels
 * unless memory is short, and the lines say only that it was many.
 * It stays well below the cap on threads, where the boot exercise's
 * own thread creation is refused (PLAN.md, c20). */
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

#define MANY 400                        /* processes asleep at once */
#define AGAIN 64                        /* made and reaped afterwards, twice */

static pid_t kid[MANY];

/* Make up to n processes that sleep until they are killed. */
static int make(int n)
{
    int made = 0;
    while (made < n) {
        pid_t c = fork();
        if (c < 0)
            break;
        if (c == 0) {
            for (;;)
                pause();
        }
        kid[made++] = c;
    }
    return made;
}

/* Kill and reap kid[first], kid[first + step], ...; how many went as
 * asked. */
static int reap(int first, int step, int made)
{
    int ok = 0;
    for (int i = first; i < made; i += step)
        kill(kid[i], SIGKILL);
    for (int i = first; i < made; i += step) {
        int st = 0;
        if (waitpid(kid[i], &st, 0) == kid[i] && WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL)
            ok++;
    }
    return ok;
}

int main(void)
{
    setvbuf(stdout, NULL, _IOLBF, 0);

    int made = make(MANY);
    printf("t: made many %d\n", made >= 300);

    int odd = reap(1, 2, made);
    printf("t: every other one reaped %d\n", odd == made / 2);
    int even = reap(0, 2, made);
    printf("t: the rest reaped %d\n", even == made - made / 2);

    for (int round = 0; round < 2; round++) {
        int again = make(AGAIN);
        int gone = reap(0, 1, again);
        printf("t: round %d: made %d, reaped %d\n", round, again, gone);
    }

    /* and a process that runs to its own exit */
    pid_t c = fork();
    if (c == 0)
        _exit(7);
    int st = 0;
    pid_t r = waitpid(c, &st, 0);
    printf("t: a last child exits %d\n", r == c && WIFEXITED(st) ? WEXITSTATUS(st) : -1);

    fflush(stdout);
    for (;;)
        sleep(1);
}
