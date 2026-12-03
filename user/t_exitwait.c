/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of the order of an exit (proc/INVARIANTS.md, "A wait
 * follows the release"; PEB-1155): a wait that collects a process
 * comes after the release of its descriptors and of its filesystem
 * context, as on the reference kernel, where a task is a zombie
 * only once exit_files and exit_fs have run. A differential test
 * (test/diff/run.sh, syscall/ABI.md): hosted C against musl 1.2.5,
 * run as init on the reference kernel and on this one; no typed
 * input.
 *
 * Each case is ROUNDS rounds, and a line is the count of rounds
 * that went as they must, so a line says how often, not whether.
 * A round makes a child that holds one thing (its working
 * directory inside a tmpfs mount, a descriptor of a file there,
 * the one write end of a pipe), is slow to let go (it has written
 * SLOW bytes of memory of its own, which its exit gives back
 * before its descriptors and its directory), and exits without
 * ever having blocked. The parent does not block either: it asks
 * with WNOHANG until the child is collected, so it arrives at the
 * first moment the kernel will give the child up, and then at once
 * asks for what the child held: the unmount (EBUSY while the
 * child's directory or descriptor is still held), a read of the
 * pipe (EAGAIN while the write end is still open, 0 once it is
 * closed). How many times it asked is not printed, only that every
 * answer before the child's pid was 0. Neither blocks so that the two are on two CPUs: a new
 * process starts on the CPU after its maker's, and a thread that
 * is woken joins its waker's (scheduler/INVARIANTS.md, "A thread's
 * home"), where the two would take turns and the parent would see
 * the child's exit whole or not at all.
 *
 * Also: a SIGCHLD handler that waits with WNOHANG (the signal must
 * not come before the child can be collected, or a handler that
 * waits so loses it) and unmounts; a child of a vfork, waited for
 * by a wait that blocks; and a grandchild whose parent has gone,
 * collected by this process, which is init on both kernels. */
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#define D "/mnt/a"
#define ROUNDS 8
#define SLOW (8l << 20)

enum hold { CWD, FD, PIPE_END };

/* The child's slow release: memory of its own, every page written. */
static void slow(void)
{
    char *m = mmap(NULL, SLOW, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m != MAP_FAILED)
        memset(m, 1, SLOW);
}

/* The child: take what it holds, and go; it never blocks. */
static void child(enum hold h)
{
    if (h == CWD && chdir(D "/d") != 0)
        _exit(2);
    if (h == FD && open(D "/d/f", O_RDONLY) < 0)
        _exit(2);
    slow();
    _exit(0);
}

/* Ask until pid is collected, never asleep in the wait; between two
 * asks, a while in no call, so the child's exit seldom queues
 * behind the parent for the kernel's process lock. */
static int collects, plain;

static void collect(pid_t pid)
{
    int odd = 0;
    pid_t r;
    while ((r = waitpid(pid, NULL, WNOHANG)) != pid) {
        odd |= r != 0;                   /* a child still exiting is one still running: 0 */
        for (volatile int i = 0; i < 2000; i++)
            ;
    }
    collects++;
    plain += !odd;
}

static void mount_d(void)
{
    mount("tmpfs", D, "tmpfs", 0, NULL);
    mkdir(D "/d", 0755);
    close(open(D "/d/f", O_CREAT | O_WRONLY, 0644));
}

/* Unmount: whether the first try answered 0. After a refusal, until
 * it is taken, so the next round starts clean. */
static int unmount_d(void)
{
    int ok = umount2(D, 0) == 0;
    while (!ok && umount2(D, 0) != 0)
        sched_yield();
    return ok;
}

static int round_mount(enum hold h)
{
    mount_d();
    pid_t pid = fork();
    if (pid == 0)
        child(h);
    collect(pid);
    return unmount_d();
}

static int round_pipe(void)
{
    char c = 0;
    int p[2];
    pipe2(p, O_NONBLOCK);
    pid_t pid = fork();
    if (pid == 0) {
        close(p[0]);
        child(PIPE_END);
    }
    close(p[1]);
    collect(pid);
    long r = read(p[0], &c, 1);
    close(p[0]);
    return r == 0;
}

static volatile sig_atomic_t chld_pid, chld_got, chld_umount;

static void on_chld(int sig)
{
    (void)sig;
    if (waitpid(chld_pid, NULL, WNOHANG) == chld_pid) {
        chld_got = 1;
        chld_umount = umount2(D, 0) == 0;
    }
}

/* The handler's wait finds the child, and its unmount is taken. */
static void round_chld(int *got, int *unmounted)
{
    sigset_t blocked, old;
    sigemptyset(&blocked);
    sigaddset(&blocked, SIGCHLD);
    sigprocmask(SIG_BLOCK, &blocked, &old);
    chld_got = chld_umount = 0;
    mount_d();
    pid_t pid = fork();
    if (pid == 0) {
        sigprocmask(SIG_SETMASK, &old, NULL);
        child(CWD);
    }
    chld_pid = pid;
    sigsuspend(&old);                    /* the one SIGCHLD of the child's exit */
    sigprocmask(SIG_SETMASK, &old, NULL);
    *got += chld_got;
    *unmounted += chld_umount;
    if (!chld_got)
        collect(pid);
    if (!chld_umount)
        unmount_d();
}

static int round_vfork(void)
{
    mount_d();
    pid_t pid = vfork();
    if (pid == 0) {
        chdir(D "/d");
        _exit(0);
    }
    waitpid(pid, NULL, 0);
    return unmount_d();
}

/* A grandchild whose parent is gone before it exits: this process,
 * init, is its parent then and collects it. The grandchild waits
 * for that without blocking. */
static int round_orphan(void)
{
    int id[2];
    pid_t g = 0;
    mount_d();
    pipe(id);
    pid_t pid = fork();
    if (pid == 0) {
        g = fork();
        if (g == 0) {
            while (getppid() != 1)
                ;
            child(CWD);
        }
        write(id[1], &g, sizeof g);
        _exit(0);
    }
    read(id[0], &g, sizeof g);
    close(id[0]);
    close(id[1]);
    waitpid(pid, NULL, 0);
    collect(g);
    return unmount_d();
}

int main(void)
{
    int n;
    setvbuf(stdout, NULL, _IOLBF, 0);

    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_mount(CWD);
    printf("t: a child's directory, collected: umount 0 in %d of %d\n", n, ROUNDS);

    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_mount(FD);
    printf("t: a child's descriptor, collected: umount 0 in %d of %d\n", n, ROUNDS);

    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_pipe();
    printf("t: a child's write end, collected: end of file in %d of %d\n", n, ROUNDS);

    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_chld;
    sigaction(SIGCHLD, &sa, NULL);
    int got = 0, unmounted = 0;
    for (int i = 0; i < ROUNDS; i++)
        round_chld(&got, &unmounted);
    printf("t: SIGCHLD's handler: collected in %d of %d, umount 0 in %d of %d\n", got, ROUNDS, unmounted,
           ROUNDS);
    sa.sa_handler = SIG_DFL;
    sigaction(SIGCHLD, &sa, NULL);

    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_vfork();
    printf("t: a vfork's child, waited for: umount 0 in %d of %d\n", n, ROUNDS);

    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_orphan();
    printf("t: an orphan init collects: umount 0 in %d of %d\n", n, ROUNDS);

    printf("t: WNOHANG answered 0 until it answered the child in %d of %d collectings\n", plain, collects);
    printf("t: done\n");
    for (;;)
        pause();
}
