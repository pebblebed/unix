/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md): the first
 * process's immunity to signals whose action is the default. Hosted
 * C against musl 1.2.5, run as init (pid 1) on the reference kernel
 * and on this one; the harness types user/t_initsig.stdin into both
 * serial ports once "t: ready" has been printed.
 *
 * On the reference kernel pid 1 takes no signal whose action is
 * SIG_DFL, from itself, a child or the terminal, SIGKILL and SIGSTOP
 * included: such a signal is dropped as it is sent unless the target
 * thread blocks it, and dropped as it is taken when it was blocked
 * then and is unblocked with the default action still in place. A
 * signal init handles is delivered as to any process. Each case
 * prints what kill (or raise, tgkill, write) returned and what a
 * handler saw (whether a signal was kept pending is seen by a
 * handler installed after: rt_sigpending is ENOSYS here); a line
 * after a case is init still alive. Each line computes its facts before
 * printing them. It ends by sleeping, so neither kernel has an init
 * exit to react to. */
#include <errno.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static volatile sig_atomic_t got;
static void handler(int sig) { got = sig; }

static sigjmp_buf fault_env;
static void on_fault(int sig)
{
    got = sig;
    siglongjmp(fault_env, 1);
}

static void say(const char *s) { write(1, s, strlen(s)); }

static void on(int sig, void (*h)(int))
{
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = h;
    sa.sa_flags = SA_RESTART;
    sigaction(sig, &sa, NULL);
}

static void mask(int how, int sig)
{
    sigset_t s;
    sigemptyset(&s);
    sigaddset(&s, sig);
    sigprocmask(how, &s, NULL);
}

static const int dfl[] = { SIGINT, SIGTERM, SIGKILL, SIGSTOP, SIGSEGV, SIGTSTP, SIGHUP };

/* init sends itself each default-action signal, unblocked. */
static void self_kill(void)
{
    char line[80];
    for (unsigned i = 0; i < sizeof dfl / sizeof dfl[0]; i++) {
        errno = 0;
        int r = kill(1, dfl[i]);
        int e = errno;
        snprintf(line, sizeof line, "t: self kill %d: %d %d\n", dfl[i], r, e);
        say(line);
    }
    errno = 0;
    int r = raise(SIGINT);
    int e = errno;
    snprintf(line, sizeof line, "t: raise int: %d %d\n", r, e);
    say(line);
    r = (int)syscall(SYS_tgkill, 1, 1, SIGTERM);
    snprintf(line, sizeof line, "t: tgkill term: %d\n", r);
    say(line);
}

/* A handled signal is delivered; an ignored one is not; one dropped
 * while it had the default action is not delivered to a handler
 * installed after. */
static void handled_and_ignored(void)
{
    char line[80];
    on(SIGUSR1, handler);
    got = 0;
    int r = kill(1, SIGUSR1);
    int g = got;
    snprintf(line, sizeof line, "t: handled usr1: %d got %d\n", r, g);
    say(line);
    signal(SIGUSR2, SIG_IGN);
    r = kill(1, SIGUSR2);
    snprintf(line, sizeof line, "t: ignored usr2: %d\n", r);
    say(line);
    got = 0;
    r = kill(1, SIGINT);
    on(SIGINT, handler);
    g = got;
    snprintf(line, sizeof line, "t: dropped then handler: %d got %d\n", r, g);
    say(line);
    signal(SIGINT, SIG_DFL);
}

/* A blocked default-action signal is kept pending; unblocked with a
 * handler installed it is delivered, unblocked with the default
 * action it is dropped. */
static void blocked(void)
{
    char line[96];
    mask(SIG_BLOCK, SIGINT);
    int r = kill(1, SIGINT);
    on(SIGINT, handler);
    got = 0;
    mask(SIG_UNBLOCK, SIGINT);
    int g = got;
    snprintf(line, sizeof line, "t: blocked int, handler after: %d got %d\n", r, g);
    say(line);
    signal(SIGINT, SIG_DFL);
    for (int sig = SIGTERM; sig != 0; sig = sig == SIGTERM ? SIGTSTP : 0) {
        mask(SIG_BLOCK, sig);
        r = kill(1, sig);
        mask(SIG_UNBLOCK, sig);
        on(sig, handler);                            /* kept pending, it would be taken here */
        got = 0;
        raise(SIGUSR1);                              /* a return to user mode with the handler in */
        g = got;
        signal(sig, SIG_DFL);
        snprintf(line, sizeof line, "t: blocked %d, default after: %d got %d\n", sig, r, g);
        say(line);
    }
}

/* A write to a pipe nobody reads: EPIPE, and SIGPIPE dropped. */
static void broken_pipe(void)
{
    char line[64];
    int fd[2];
    pipe(fd);
    close(fd[0]);
    errno = 0;
    int r = (int)write(fd[1], "x", 1);
    int e = errno == EPIPE;
    close(fd[1]);
    snprintf(line, sizeof line, "t: sigpipe: %d epipe %d\n", r, e);
    say(line);
}

/* A child sends init each default-action signal, and a handled one. */
static void from_child(void)
{
    char line[80];
    on(SIGUSR1, handler);
    got = 0;
    pid_t c = fork();
    if (c == 0) {
        for (unsigned i = 0; i < sizeof dfl / sizeof dfl[0]; i++) {
            int r = kill(1, dfl[i]);
            snprintf(line, sizeof line, "t: child kill %d: %d\n", dfl[i], r);
            say(line);
        }
        int r = (int)syscall(SYS_tgkill, 1, 1, SIGINT);
        snprintf(line, sizeof line, "t: child tgkill int: %d\n", r);
        say(line);
        r = kill(1, SIGUSR1);
        snprintf(line, sizeof line, "t: child kill usr1: %d\n", r);
        say(line);
        _exit(3);
    }
    int st = 0;
    pid_t w = waitpid(c, &st, 0);
    int a = w == c, b = WIFEXITED(st) ? WEXITSTATUS(st) : -1, g = got;
    snprintf(line, sizeof line, "t: child reaped %d status %d got %d\n", a, b, g);
    say(line);
}

/* A thread of init other than its first: its sends to the group, to
 * itself and to the first thread; and a signal the first thread
 * blocks, which the second takes.
 *
 * It sends nothing until the first thread is out of pthread_create.
 * musl blocks every signal in the creating thread around clone, and
 * the new thread has its own mask back first. A SIGINT sent to the
 * group in that window finds the first thread blocking it, so the
 * reference kernel keeps it; the sender wants it, the action is the
 * default and there is no core to dump, so the group is marked
 * exiting on the spot and the reference kernel panics for want of an
 * init. One run in 24 here did, and three of three with the window
 * held open. SIGQUIT below is kept the same way and is safe: a
 * signal that dumps core waits to be taken, and is dropped then. */
static int go[2];

static void *second(void *arg)
{
    char *line = arg, c;
    read(go[0], &c, 1);
    mask(SIG_UNBLOCK, SIGQUIT);                      /* the first thread's mask was inherited */
    int r1 = kill(1, SIGINT);
    int r2 = raise(SIGTERM);
    int r3 = (int)syscall(SYS_tgkill, 1, 1, SIGHUP);
    int r4 = (int)syscall(SYS_tgkill, 1, (int)syscall(SYS_gettid), SIGINT);
    int r5 = kill(1, SIGQUIT);                       /* the first thread blocks it */
    snprintf(line, 96, "t: thread: %d %d %d %d %d\n", r1, r2, r3, r4, r5);
    return NULL;
}

static void from_thread(void)
{
    static char line[96];
    mask(SIG_BLOCK, SIGQUIT);
    pthread_t th;
    pipe(go);
    pthread_create(&th, NULL, second, line);
    write(go[1], "g", 1);
    pthread_join(th, NULL);
    close(go[0]);
    close(go[1]);
    say(line);
    on(SIGQUIT, handler);                            /* left pending, it would be taken here */
    got = 0;
    mask(SIG_UNBLOCK, SIGQUIT);
    int g = got;
    signal(SIGQUIT, SIG_DFL);
    snprintf(line, sizeof line, "t: thread quit after got %d\n", g);
    say(line);
}

/* A fault init handles is delivered to its handler. */
static void handled_fault(void)
{
    char line[64];
    on(SIGSEGV, on_fault);
    got = 0;
    if (sigsetjmp(fault_env, 1) == 0)
        *(volatile int *)16 = 1;
    int g = got;
    signal(SIGSEGV, SIG_DFL);
    snprintf(line, sizeof line, "t: handled fault got %d\n", g);
    say(line);
}

/* init's group in the foreground of the console: the typed interrupt
 * character reaches it, and the read goes on to the line after. */
static void typed_interrupt(void)
{
    char line[96], buf[64];
    int a = setsid() == 1;
    int b = ioctl(0, TIOCSCTTY, 0);
    int c = tcgetpgrp(0) == 1;
    snprintf(line, sizeof line, "t: session %d ctty %d foreground %d\n", a, b, c);
    say(line);
    say("t: ready\n");
    ssize_t n = read(0, buf, sizeof buf - 1);
    if (n < 0)
        n = 0;
    buf[n] = 0;
    if (n > 0 && buf[n - 1] == '\n')
        buf[n - 1] = 0;
    snprintf(line, sizeof line, "t: read after interrupt: %s\n", buf);
    say(line);
}

int main(void)
{
    char line[48];
    snprintf(line, sizeof line, "t: pid %d\n", (int)getpid());
    say(line);
    self_kill();
    handled_and_ignored();
    blocked();
    broken_pipe();
    from_child();
    from_thread();
    handled_fault();
    typed_interrupt();
    say("t: done\n");
    for (;;)
        pause();
}
