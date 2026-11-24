/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A vfork parent's wait against its child's reap (PLAN.md, pw2).
 * Hosted C against musl 1.2.5, run as init by the boot test on pw2's
 * judge (judge/pw2, judge/pw2-mended), whose kernel holds a window
 * open before each read of the child's record in the vfork wait
 * (proc/proc.c, do_clone) and prints a read of a freed record
 * ("procvfork: BITE") instead of making it.
 *
 * A vfork parent waits for its child's vfork_done, reading the
 * child's record under proc_lock each time round. The child's exec
 * or exit sets it and wakes the parent; another thread of the parent
 * can reap the child in between, and the reap frees the record. So,
 * two parts, each round this init's main thread vforking while its
 * second thread reaps every child the moment it is a zombie (waitpid
 * of -1, polled):
 *
 *   exit   the child exits at once;
 *   exec   the child execs this image with the argument "child",
 *          which exits at once.
 *
 * A round passes when vfork returned the child's pid and the reaper
 * reaped that pid with status 0. */
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define SELF "/bin/t_vforkreap"                      /* user/initramfs.manifest */
#define ROUNDS 30

static pid_t reaped_pid[2 * ROUNDS];
static int reaped_st[2 * ROUNDS];
static int nreaped;                                  /* stored with release after its entry */

static void *reaper(void *arg)
{
    (void)arg;
    for (;;) {
        int st;
        pid_t r = waitpid(-1, &st, WNOHANG);
        if (r > 0) {
            int n = __atomic_load_n(&nreaped, __ATOMIC_RELAXED);
            if (n < 2 * ROUNDS) {
                reaped_pid[n] = r;
                reaped_st[n] = st;
                __atomic_store_n(&nreaped, n + 1, __ATOMIC_RELEASE);
            }
        } else {
            sched_yield();
        }
    }
    return NULL;
}

/* The status the reaper had for pid, waited for. */
static int reaped(pid_t pid)
{
    for (;;) {
        int n = __atomic_load_n(&nreaped, __ATOMIC_ACQUIRE);
        for (int i = 0; i < n; i++)
            if (reaped_pid[i] == pid)
                return reaped_st[i];
        sched_yield();
    }
}

static void part(const char *name, int exec)
{
    int ok = 0;
    for (int i = 0; i < ROUNDS; i++) {
        pid_t c = vfork();
        if (c == 0) {
            if (exec)
                execl(SELF, SELF, "child", (char *)0);
            _exit(exec ? 127 : 0);
        }
        if (c < 0)
            continue;
        int st = reaped(c);
        if (WIFEXITED(st) && WEXITSTATUS(st) == 0)
            ok++;
    }
    printf("t: vforkreap %s %d of %d\n", name, ok, ROUNDS);
}

int main(int argc, char **argv)
{
    if (argc > 1 && strcmp(argv[1], "child") == 0)
        _exit(0);
    setvbuf(stdout, NULL, _IOLBF, 0);
    pthread_t t;
    if (pthread_create(&t, NULL, reaper, NULL) != 0)
        printf("t: vforkreap no reaper\n");
    else {
        part("exit", 0);
        part("exec", 1);
        printf("t: done\n");
    }
    for (;;)
        pause();
}
