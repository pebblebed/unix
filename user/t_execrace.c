/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Threads of one group in execve at once (test/diff/run.sh,
 * syscall/ABI.md; PLAN.md, x-exec-two-threads). Hosted C against
 * musl 1.2.5, run as init on the reference kernel and on this one;
 * no typed input.
 *
 * On the reference kernel one exec of a group goes through: at its
 * point of no return (de_thread) it marks the group and kills every
 * other thread, and a second thread that arrives there finds the
 * mark and dies without returning. Until this grain this kernel had
 * no mark: each exec'er waited, uninterruptibly, for the group's
 * count of threads to be one, and two of them waited for each other
 * for ever. A round that meets that never ends, so on that kernel
 * this program does not reach its last line: the harness's boot is
 * bounded by user/t_execrace.settle and the lines after are missing.
 *
 * Init forks a child a round; the child makes its threads, waits
 * until each says it is running (a flag and a spin, which is what
 * brings two of them into the kernel together), lets them go and
 * races; init waits for the child and judges what the wait saw. The
 * image a good exec runs is this program again, told so by its
 * arguments (image, below): it checks what the process then is and
 * says it in its exit status. Seven races, ROUNDS rounds each:
 *   two      the first thread and a second both exec the image.
 *   three    three threads exec the image.
 *   exit     one thread execs the image, the other calls
 *            exit_group(7), the roles changing by the round: the
 *            wait sees the image's status or 7.
 *   clone    one thread execs the image while another makes
 *            threads as fast as it can.
 *   bad      one thread execs the image, the other a path that
 *            names nothing, the roles changing by the round: the
 *            failing call either returns ENOENT, which it writes
 *            down a pipe the image reads, or never returns.
 *   badbad   two threads exec the path that names nothing: both
 *            calls return ENOENT and the group goes on.
 *   segv     two threads exec an image that cannot be placed
 *            (/x/va_kernel, tools/mkhostile.py): past the point of
 *            no return, the group dies of SIGSEGV.
 * The image's facts, each a bit of its status when it does NOT
 * hold: the pid is the one the group had; the thread's id is the
 * pid, whichever thread exec'd; no other thread of the old image is
 * there (tgkill of each old id but the pid answers ESRCH); and no
 * exec'er but the bad path's returned (the pipe holds nothing but
 * its ENOENT marks). Init adds: the wait answers the child's pid
 * once, and no child is left after.
 * Which thread wins is the interleaving's and goes to "note: "
 * lines, which the harness shows and does not compare. Every "t: "
 * line is a fact both kernels agree on. It ends by sleeping. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define ROUNDS 30
#define SPIN 200000
#define NTHREADS 2                       /* beside the first */
#define IMAGE_OK 0x40                    /* the image's status with every fact held */
#define IMG_PID 1                        /* the bits of what did not hold */
#define IMG_TID 2
#define IMG_THREADS 4
#define IMG_RETURNED 8
#define IMG_SECOND 16                    /* said, not judged: a thread other than the first exec'd */
#define IMG_ENOENT 32                    /* said, not judged: the bad path's call returned */

enum { K_TWO, K_THREE, K_EXIT, K_CLONE, K_BAD, K_BADBAD, K_SEGV, KINDS };
static const char *const kind_name[KINDS] = { "two", "three", "exit", "clone", "bad", "badbad", "segv" };

extern char **environ;
static const char self[] = "/bin/t_execrace";
static const char nothing[] = "/bin/t_execrace.none";
static const char unplaced[] = "/x/va_kernel";

static volatile int go, up[NTHREADS];
static int kind, swap;                   /* swap: the roles the other way round */
static int marks[2];                     /* the pipe a returning exec'er writes down */
static int bad_errno[2];                 /* badbad: what each call returned with */
static char arg_pid[24], arg_tid[NTHREADS][24], arg_fd[24];

static void spin(void)
{
    for (volatile int i = 0; i < SPIN; i++)
        ;
}

static long gettid_(void) { return syscall(SYS_gettid); }

/* Exec the image as thread `who` (0 the first). If the call returns
 * the thread says so down the pipe and stays. */
static void exec_image(int who)
{
    char whoarg[4] = { (char)('0' + who), 0 };
    char *argv[] = { "t_execrace", "image", arg_pid, arg_tid[0], arg_tid[1], whoarg, arg_fd, NULL };
    execve(self, argv, environ);
    (void)!write(marks[1], "R", 1);
    for (;;)
        pause();
}

/* Exec the path that names nothing; the call's errno. */
static int exec_nothing(void)
{
    char *argv[] = { "none", NULL };
    execve(nothing, argv, environ);
    return errno;
}

static void exec_unplaced(void)
{
    char *argv[] = { "va_kernel", NULL };
    execve(unplaced, argv, environ);
    (void)!write(marks[1], "R", 1);
    for (;;)
        pause();
}

static void *nop(void *arg) { return arg; }

/* What thread `who` does once let go; role 0 is the first thread's
 * unless the round swaps the two. */
static void act(int who)
{
    int role = (who == 0) == !swap ? 0 : 1;
    switch (kind) {
    case K_TWO:
    case K_THREE:
        exec_image(who);
        break;
    case K_EXIT:
        if (role == 0)
            exec_image(who);
        syscall(SYS_exit_group, 7);
        break;
    case K_CLONE:
        if (who == 0)
            exec_image(who);
        for (;;) {
            pthread_t t;
            pthread_attr_t a;
            pthread_attr_init(&a);
            pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
            pthread_create(&t, &a, nop, NULL);
        }
        break;
    case K_BAD:
        if (role == 0)
            exec_image(who);
        (void)!write(marks[1], exec_nothing() == ENOENT ? "E" : "X", 1);
        for (;;)
            pause();
        break;
    case K_BADBAD:
        bad_errno[who] = exec_nothing();
        break;
    case K_SEGV:
        exec_unplaced();
        break;
    }
}

static void *thread_main(void *arg)
{
    int who = (int)(long)arg;
    snprintf(arg_tid[who - 1], sizeof arg_tid[0], "%ld", gettid_());
    up[who - 1] = 1;
    while (!go)
        ;
    act(who);
    return NULL;
}

/* The child's round: never returns. */
static void race(void)
{
    int n = kind == K_THREE ? 2 : 1;
    pthread_t t[NTHREADS];
    if (pipe(marks) != 0)
        _exit(90);
    snprintf(arg_pid, sizeof arg_pid, "%d", (int)getpid());
    snprintf(arg_fd, sizeof arg_fd, "%d", marks[0]);
    strcpy(arg_tid[1], "0");
    for (int i = 0; i < n; i++)
        if (pthread_create(&t[i], NULL, thread_main, (void *)(long)(i + 1)) != 0)
            _exit(91);
    for (int i = 0; i < n; i++)
        while (!up[i])
            ;
    spin();
    spin();
    go = 1;
    act(0);
    /* badbad alone comes back */
    pthread_join(t[0], NULL);
    _exit(bad_errno[0] == ENOENT && bad_errno[1] == ENOENT ? 50 : 51);
}

/* The exec'd image: argv is image, the pid, the old ids of the
 * threads beside the first (0: none), which thread exec'd, and the
 * pipe's reading end. */
static int image(char **argv)
{
    int st = IMAGE_OK;
    long pid = atol(argv[2]);
    if (getpid() != pid)
        st |= IMG_PID;
    if (gettid_() != pid)
        st |= IMG_TID;
    for (int i = 0; i < NTHREADS; i++) {
        long tid = atol(argv[3 + i]);
        if (tid != 0 && !(syscall(SYS_tgkill, pid, tid, 0) == -1 && errno == ESRCH))
            st |= IMG_THREADS;
    }
    if (argv[5][0] != '0')
        st |= IMG_SECOND;
    int fd = atoi(argv[6]);
    fcntl(fd, F_SETFL, O_NONBLOCK);
    char c;
    while (read(fd, &c, 1) == 1) {
        if (c == 'E')
            st |= IMG_ENOENT;
        else
            st |= IMG_RETURNED;
    }
    return st;
}

int main(int argc, char **argv)
{
    if (argc == 7 && strcmp(argv[1], "image") == 0)
        return image(argv);
    setvbuf(stdout, NULL, _IONBF, 0);
    printf("t: ready\n");
    for (kind = 0; kind < KINDS; kind++) {
        int bad = 0, first_bad = 0, second = 0, enoent = 0, exited = 0;
        for (int r = 0; r < ROUNDS; r++) {
            swap = r & 1;
            pid_t pid = fork();
            if (pid == 0)
                race();
            int st = 0, st2 = 0;
            pid_t w = waitpid(pid, &st, 0);
            pid_t w2 = waitpid(-1, &st2, WNOHANG);
            int code = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
            int img = code >= 0 && (code & ~(IMG_SECOND | IMG_ENOENT)) == IMAGE_OK;
            int ok;
            if (kind == K_BADBAD)
                ok = code == 50;
            else if (kind == K_SEGV)
                ok = WIFSIGNALED(st) && WTERMSIG(st) == SIGSEGV;
            else if (kind == K_EXIT)
                ok = code == 7 || (img && !(code & IMG_ENOENT));
            else if (kind == K_BAD)
                ok = img;
            else
                ok = img && !(code & IMG_ENOENT);
            if (w != pid || !(w2 == -1 && errno == ECHILD))
                ok = 0;
            if (!ok && bad++ == 0)
                first_bad = st;
            if (img && (code & IMG_SECOND))
                second++;
            if (img && (code & IMG_ENOENT))
                enoent++;
            if (code == 7)
                exited++;
        }
        printf("note: %s: another thread than the first exec'd in %d, exit_group's status in %d, "
               "the bad path's call returned in %d\n", kind_name[kind], second, exited, enoent);
        if (bad == 0)
            printf("t: %s: %d rounds, each as the reference kernel has it\n", kind_name[kind], ROUNDS);
        else
            printf("t: %s: %d rounds, %d not so, the first's status %x\n", kind_name[kind], ROUNDS, bad,
                   first_bad);
    }
    printf("t: done\n");
    for (;;)
        pause();
}
