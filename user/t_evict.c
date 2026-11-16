/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A space's last reference dropped on one CPU while another CPU,
 * which still has that space's root loaded, switches away from it
 * around a copy (PLAN.md, v7b), for the differential harness
 * (test/diff). The kernel loads a thread's space lazily and a CPU
 * keeps the last root it loaded; the last exit of a process evicts
 * its space from every CPU by a cross-call and destroys it. Before
 * v7b's mend the cross-call could land inside another CPU's switch
 * away from the dying space, between the CPU's record of its new
 * space and its leaving the old one's set, be acknowledged with the
 * CPU still in the set, and the destroy's check was a kernel panic
 * ("space_destroy: a cpu has root ... loaded").
 *
 * So: rounds of KIDS processes, each of two threads. A child blocks
 * in a read of one byte, is woken, makes a second thread and keeps
 * its CPU until that thread has run (on another CPU, then, unless
 * the tick gave it this one: two CPUs have the space's root), joins
 * it, answers and exits: the eviction, over both CPUs, while the
 * other one takes up some thread woken inside a read or a wait,
 * whose copy out is the switch away. The lines say only that every
 * child was made, answered and was reaped.
 *
 * Not in test/diff's default list: on an unchanged kernel the window
 * is a few instructions and eight runs of this met it never (about
 * one eviction in twenty is over two CPUs). It is the judge of a
 * build with the window widened (PLAN.md, v7b, "FORCED"), where it
 * panicked the unmended kernel in most runs. */
#include <pthread.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

/* 300: the boot test's widened case counts the evictions that met
 * the window and wants one at least (PLAN.md, v7d). */
#define ROUNDS 300
#define KIDS 3

static volatile int ran;

static void *second(void *arg)
{
    ran = 1;                            /* ran: its CPU has the space's root */
    return arg;
}

/* Keep this CPU until the second thread has run: on another CPU,
 * then, unless the tick gave it this one. */
static int spin(void)
{
    while (!ran)
        ;
    return 1;
}

int main(void)
{
    int go[2], done[2], ok = 0, made = 0;
    char c = 'x';
    setvbuf(stdout, NULL, _IOLBF, 0);
    if (pipe(go) != 0 || pipe(done) != 0)
        return 1;
    for (int r = 0; r < ROUNDS; r++) {
        pid_t kid[KIDS];
        for (int i = 0; i < KIDS; i++) {
            kid[i] = fork();
            if (kid[i] == 0) {
                pthread_t t;
                if (read(go[0], &c, 1) == 1 && pthread_create(&t, NULL, second, NULL) == 0 &&
                    spin() && pthread_join(t, NULL) == 0 && write(done[1], &c, 1) == 1)
                    _exit(7);
                _exit(1);
            }
            if (kid[i] > 0)
                made++;
        }
        for (int i = 0; i < KIDS; i++)
            if (kid[i] > 0 && write(go[1], &c, 1) != 1)
                return 1;
        for (int i = 0; i < KIDS; i++) {
            int st = 0;
            if (kid[i] > 0 && read(done[0], &c, 1) == 1 && waitpid(kid[i], &st, 0) == kid[i] &&
                WIFEXITED(st) && WEXITSTATUS(st) == 7)
                ok++;
        }
    }
    printf("t: evict made %d of %d\n", made, ROUNDS * KIDS);
    printf("t: evict answered and reaped %d\n", ok);
    printf("t: done\n");
    return 0;
}
