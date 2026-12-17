/* Copyright 2026 Pebblebed Management Company, LLC. */
/* ITIMER_REAL on both kernels. Compare ranges for running timers
 * and exact fields for intervals and stopped timers. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>
#include "frame_words.h"

_Static_assert(sizeof(struct itimerval) == 32, "x86_64 itimerval");
static volatile sig_atomic_t hits;
static const struct itimerval longer = { { 2, 345678 }, { 100, 0 } };
static const struct itimerval off = { { 1, 0 }, { 0, 0 } };

static void caught(int sig)
{
    if (sig == SIGALRM)
        hits++;
}

static int stopped(void)
{
    struct itimerval t;
    return !getitimer(ITIMER_REAL, &t) && !timerisset(&t.it_value) && !timerisset(&t.it_interval);
}

static int running(struct itimerval t)
{
    return timercmp(&t.it_interval, &longer.it_interval, ==) &&
           timerisset(&t.it_value) && timercmp(&t.it_value, &longer.it_value, <=);
}

static int armed(void)
{
    struct itimerval t;
    return !getitimer(ITIMER_REAL, &t) && running(t);
}

static int set_error(int which, const void *in, void *out)
{
    return syscall(SYS_setitimer, which, in, out) < 0 ? errno : 0;
}

static int get_error(int which, void *out)
{
    return syscall(SYS_getitimer, which, out) < 0 ? errno : 0;
}

static void errors(void)
{
    void *bad = (void *)-1;
    struct itimerval old;
    void *hole = (void *)1;
    printf("t: unmapped %d %d %d\n", get_error(0, hole),
           set_error(0, hole, NULL), set_error(0, &off, hole));
    printf("t: get faults %d %d selector %d\n",
           get_error(0, NULL), get_error(0, bad), get_error(-1, bad));
    printf("t: set selector %d input %d both %d\n",
           set_error(3, &off, bad), set_error(0, bad, NULL), set_error(3, bad, bad));
    struct timeval invalid[] = { { -1, 0 }, { 0, -1 }, { 0, 1000000 } };
    for (int i = 0; i < 3; i++) {
        struct itimerval t = { .it_value = invalid[i] };
        struct itimerval u = { .it_interval = invalid[i] };
        printf("t: invalid %d value %d interval %d\n", i,
               set_error(0, &t, bad), set_error(0, &u, bad));
    }
    int err = set_error(0, &longer, bad);
    printf("t: old fault %d installed %d\n", err, armed());
    err = set_error(0, NULL, &old);
    printf("t: null new %d previous %d stopped %d\n", err, !err && running(old), stopped());
}

static void *cancel(void *unused)
{
    (void)unused;
    struct itimerval old;
    return !setitimer(ITIMER_REAL, &off, &old) && running(old) ? NULL : (void *)1;
}

static void shared(void)
{
    pthread_t thread;
    void *result;
    int ok = !setitimer(ITIMER_REAL, &longer, NULL) &&
             !pthread_create(&thread, NULL, cancel, NULL) &&
             !pthread_join(thread, &result) && !result && stopped();
    printf("t: thread cancelled %d\n", ok);
}

static void delivery(void)
{
    struct sigaction sa = { .sa_handler = caught };
    sigaction(SIGALRM, &sa, NULL);
    unsigned prev = alarm(100);
    unsigned left = alarm(0);
    printf("t: alarm remaining %d\n", !prev && left > 0 && left <= 100);

    int fd[2];
    char c;
    if (!pipe(fd)) {
        alarm(1);
        int r = read(fd[0], &c, 1);
        int err = errno;
        printf("t: read %d errno %d hits %d stopped %d\n", r, err, hits, stopped());
        close(fd[0]);
        close(fd[1]);
    }

    hits = 0;
    struct itimerval repeat = { { 0, 50000 }, { 0, 50000 } }, old;
    setitimer(ITIMER_REAL, &repeat, NULL);
    for (int i = 0; i < 8 && hits < 3; i++)
        usleep(200000);
    int ok = !setitimer(ITIMER_REAL, &off, &old) && old.it_interval.tv_usec == 50000;
    int count = hits;
    usleep(150000);
    printf("t: repeated %d disarmed %d\n", count >= 3, ok && hits == count && stopped());
}

static int children(void)
{
    if (setitimer(ITIMER_REAL, &longer, NULL))
        return 0;
    pid_t pid = fork();
    if (!pid) {
        if (!stopped() || setitimer(ITIMER_REAL, &longer, NULL))
            _exit(1);
        execl("/bin/t_itimer", "t_itimer", "check", (char *)NULL);
        _exit(2);
    }
    int status;
    if (pid < 0 || waitpid(pid, &status, 0) != pid || status || !armed())
        return 0;
    alarm(0);
    pid = fork();
    if (!pid) {
        struct itimerval once = { .it_value.tv_usec = 50000 };
        signal(SIGALRM, SIG_DFL);
        setitimer(ITIMER_REAL, &once, NULL);
        sleep(2);
        _exit(3);
    }
    return pid > 0 && waitpid(pid, &status, 0) == pid &&
           WIFSIGNALED(status) && WTERMSIG(status) == SIGALRM;
}

static int census(void)
{
    struct utsname u;
    /* Warm the pages touched by fork, exec and wait before counting. */
    if (uname(&u) || !children())
        return 0;
    if (!strcmp(u.sysname, "Linux"))
        return 1;
    int fd = open("/dev/null", O_RDONLY);
    if (fd < 0)
        return 0;
    int ok = 0;
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    for (int i = 0; i < FRAME_TRIES; i++) {
        if (frame_words_quiet(fd, before) || !children() || frame_words_quiet(fd, after))
            break;
        if (!units_born(before, after)) {
            ok = frames_loose(before) == frames_loose(after);
            break;
        }
        usleep(500000);
    }
    close(fd);
    return ok;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "check"))
        return !armed();
    printf("t: initial %d\n", stopped());
    errors();
    shared();
    delivery();
    printf("t: fork exec default frames %d\n", census());
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(3600);
}
