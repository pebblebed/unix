/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A wake of a group's channel against the group's free (PLAN.md,
 * pw1). Hosted C against musl 1.2.5, run as init by the boot test on
 * this commit's kernel, pw1's judge (judge/pw1, judge/pw1-mended),
 * with a wake's window widened
 * (proc/proc.c, chan_wake), where a wake of a group whose record was
 * freed is printed ("procwake: BITE") and not made.
 *
 * proc.c wakes a group's channel (wait4's, vfork's, an exec's) after
 * it changes what a waiter tests under proc_lock. A wake made after
 * the release by a thread that is not of the group holds nothing of
 * the group, which can be reaped and freed first. So, a part for
 * each such wake, each round a group reaped while a waker is between
 * its section and its wake:
 *
 *   exit    a child's exit wakes its parent; the parent's SIGCHLD
 *           handler exits at once, and this init reaps it;
 *   stop    a child's stop wakes its parent, the same;
 *   kill    kill(SIGKILL) wakes its target, which dies and is reaped;
 *   tkill   the same by tkill;
 *   vfork   a vfork child's exec wakes its parent, whose other thread
 *           has seen the exec (setpgid's EACCES) and exits the group;
 *   exec    each thread leaving for an exec wakes its group; the exec
 *           goes on at one wake, the new image exits and is reaped
 *           while the other wake is still to be made.
 *
 * This init reaps by polling (WNOHANG), so no reap waits on a wake
 * the kernel holds open. The image run again with the argument
 * "child" exits at once (vfork's and exec's new image). */
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define SELF "/bin/t_procwake"                       /* user/initramfs.manifest */
#define ROUNDS 30

/* Reap pid (or any child, -1) by polling: its pid and *st, or -1 on
 * an error but EINTR. */
static pid_t reap(pid_t pid, int *st)
{
    for (;;) {
        pid_t r = waitpid(pid, st, WNOHANG);
        if (r > 0)
            return r;
        if (r < 0 && errno != EINTR)
            return -1;
    }
}

static int exited(int st, int code) { return WIFEXITED(st) && WEXITSTATUS(st) == code; }
static int killed(int st) { return WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL; }

static void die(int sig)
{
    (void)sig;
    _exit(7);
}

/* exit and stop: P, with a SIGCHLD handler that exits, and its child
 * C, which exits or stops; C's pid comes up a pipe. */
static int part_child(int stop)
{
    int up[2], st, ok;
    pid_t c = -1;
    if (pipe(up) != 0)
        return 0;
    pid_t p = fork();
    if (p == 0) {
        struct sigaction sa;
        memset(&sa, 0, sizeof sa);
        sa.sa_handler = die;
        sigaction(SIGCHLD, &sa, NULL);
        pid_t k = fork();
        if (k == 0) {
            if (stop)
                kill(getpid(), SIGSTOP);
            _exit(0);
        }
        if (write(up[1], &k, sizeof k) != sizeof k)
            _exit(8);
        for (;;)
            pause();
    }
    close(up[1]);
    ok = p > 0 && read(up[0], &c, sizeof c) == sizeof c && c > 0;
    close(up[0]);
    ok = ok && reap(p, &st) == p && exited(st, 7);
    if (c > 0) {
        if (stop)
            kill(c, SIGKILL);
        ok = ok && reap(c, &st) == c && (stop ? killed(st) : exited(st, 0));
    }
    return ok;
}

/* kill and tkill: B pauses, K kills it. */
static int part_kill(int tk)
{
    int st, ok;
    pid_t b = fork();
    if (b == 0)
        for (;;)
            pause();
    if (b < 0)
        return 0;
    pid_t k = fork();
    if (k == 0) {
        long r = tk ? syscall(SYS_tkill, b, SIGKILL) : kill(b, SIGKILL);
        _exit(r == 0 ? 0 : 1);
    }
    if (k < 0)
        kill(b, SIGKILL);
    ok = reap(b, &st) == b && killed(st);
    ok = ok && k > 0 && reap(k, &st) == k && exited(st, 0);
    return ok;
}

/* vfork: in P, a thread watches the vfork child (its pid written
 * into the memory they share) until its exec makes setpgid on it
 * EACCES, sends the pid up and exits the group, while the vfork's
 * caller waits. */
static pid_t vchild;
static int vup;

static void *vwatch(void *arg)
{
    pid_t c;
    (void)arg;
    while ((c = __atomic_load_n(&vchild, __ATOMIC_ACQUIRE)) == 0)
        ;
    while (setpgid(c, getpid()) == 0)
        ;
    int e = errno;
    if (write(vup, &c, sizeof c) != sizeof c)
        e = 0;
    syscall(SYS_exit_group, e == EACCES ? 7 : 8);
    return NULL;
}

static int part_vfork(void)
{
    int up[2], st, ok;
    pid_t c = -1;
    if (pipe(up) != 0)
        return 0;
    pid_t p = fork();
    if (p == 0) {
        pthread_t th;
        close(up[0]);
        vup = up[1];
        if (setsid() < 0 || pthread_create(&th, NULL, vwatch, NULL) != 0)
            _exit(9);
        if (vfork() == 0) {
            __atomic_store_n(&vchild, getpid(), __ATOMIC_RELEASE);
            execl(SELF, SELF, "child", (char *)NULL);
            _exit(127);
        }
        for (;;)
            pause();
    }
    close(up[1]);
    ok = p > 0 && read(up[0], &c, sizeof c) == sizeof c && c > 0;
    close(up[0]);
    ok = ok && reap(p, &st) == p && exited(st, 7);
    ok = ok && c > 0 && reap(c, &st) == c && exited(st, 0);
    return ok;
}

/* exec: P's two other threads pause; P execs the image again. */
static int started;

static void *sleeper(void *arg)
{
    (void)arg;
    __atomic_add_fetch(&started, 1, __ATOMIC_ACQ_REL);
    for (;;)
        pause();
    return NULL;
}

static int part_exec(void)
{
    int st;
    pid_t p = fork();
    if (p == 0) {
        pthread_t a, b;
        if (pthread_create(&a, NULL, sleeper, NULL) != 0 || pthread_create(&b, NULL, sleeper, NULL) != 0)
            _exit(9);
        while (__atomic_load_n(&started, __ATOMIC_ACQUIRE) < 2)
            ;
        execl(SELF, SELF, "child", (char *)NULL);
        _exit(127);
    }
    return p > 0 && reap(p, &st) == p && exited(st, 0);
}

static void part(const char *name, int (*f)(int), int arg)
{
    int n = 0;
    for (int r = 0; r < ROUNDS; r++)
        n += f(arg);
    printf("t: procwake %s %d of %d\n", name, n, ROUNDS);
}

static int vfork_r(int x) { (void)x; return part_vfork(); }
static int exec_r(int x) { (void)x; return part_exec(); }

int main(int argc, char **argv)
{
    if (argc > 1 && strcmp(argv[1], "child") == 0)
        _exit(0);
    setvbuf(stdout, NULL, _IOLBF, 0);
    part("exit", part_child, 0);
    part("stop", part_child, 1);
    part("kill", part_kill, 0);
    part("tkill", part_kill, 1);
    part("vfork", vfork_r, 0);
    part("exec", exec_r, 0);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
