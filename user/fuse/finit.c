/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * finit: the init of the FUSE survey's guest (PLAN.md, u1a;
 * doc/fuse-survey.md). Mounts proc, sys, devtmpfs and a tmpfs, loads
 * /lib/fuse.ko by finit_module (the reference kernel builds FUSE as a
 * module), then runs each scenario named on the command line: a
 * daemon under `strace -f`, the client t_fuse over its mount under
 * strace too, the client's last case the unmount; then prints every
 * trace between "=== FILE name" and "=== END" lines on the console
 * and powers off. With "judge" as the only scenario nothing is
 * traced and only t_fuse's lines are printed (test/fuse/run.sh); with
 * no argument at all, judge-c and judge-goloop-min.
 *   finit SCENARIO...   c, gohello, gohello-min, goloop, goloop-min,
 *                       gofusermount, death, stall, judge-c,
 *                       judge-goloop-min
 */
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MNT "/mnt"
static int trace = 1;

static void caught(int sig)
{
    (void)sig;
}

static void nap(long ms)
{
    struct timespec t = { ms / 1000, (ms % 1000) * 1000000 };
    nanosleep(&t, 0);
}

static pid_t run(const char *out, char *const *argv)
{
    char *sv[24] = { "/bin/strace", "-f", "-tt", "-xx", "-s", "160", "-o", (char *)out };
    int n = 8;
    for (int i = 0; argv[i]; i++)
        sv[n++] = argv[i];
    sv[n] = 0;
    pid_t p = fork();
    if (p == 0) {
        char *env[] = { "PATH=/bin", 0 };
        if (!trace && strcmp(argv[0], "/bin/t_fuse"))
            dup2(open("/dev/null", O_WRONLY), 2);   /* the judge: t_fuse's lines only */
        execve(trace && out ? sv[0] : argv[0], trace && out ? sv : argv, env);
        _exit(127);
    }
    return p;
}

static int mounted(void)
{
    struct stat a, b;
    return stat("/", &a) == 0 && stat(MNT, &b) == 0 && a.st_dev != b.st_dev;
}

static int wait_mount(void)
{
    for (int i = 0; i < 500; i++, nap(20))
        if (mounted())
            return 1;
    printf("finit: no mount on %s\n", MNT);
    return 0;
}

static void reap(pid_t p, const char *who)
{
    int st;
    for (int i = 0; i < 300; i++, nap(20))
        if (waitpid(p, &st, WNOHANG) == p) {
            printf("finit: %s exit %d sig %d\n", who, WIFEXITED(st) ? WEXITSTATUS(st) : -1,
                   WIFSIGNALED(st) ? WTERMSIG(st) : 0);
            return;
        }
    printf("finit: %s still running after 6 s; killed\n", who);
    kill(p, SIGKILL);
    waitpid(p, &st, 0);
}

static void dump(const char *name)
{
    char buf[4096];
    int fd = open(name, O_RDONLY);
    if (fd < 0)
        return;
    printf("=== FILE %s\n", name);
    fflush(stdout);
    ssize_t n;
    while ((n = read(fd, buf, sizeof buf)) > 0)
        write(1, buf, n);
    close(fd);
    printf("=== END\n");
    fflush(stdout);
}

/* A daemon, then the client over its mount, then the unmount. */
static void scenario(const char *tag, char *const *daemon, const char *file)
{
    char srv[64], cli[64];
    snprintf(srv, sizeof srv, "/tmp/%s.srv", tag);
    snprintf(cli, sizeof cli, "/tmp/%s.cli", tag);
    printf("=== SCENARIO %s\n", tag);
    fflush(stdout);
    pid_t d = run(srv, daemon);
    if (wait_mount()) {
        char *c[] = { "/bin/t_fuse", MNT, (char *)file, "-u", 0 };
        pid_t k = run(cli, c);
        reap(k, "client");
    }
    if (mounted())
        printf("finit: umount2 after the client: %d\n", umount2(MNT, MNT_DETACH));
    reap(d, "daemon");
    dump(srv);
    dump(cli);
}

/* The daemon killed under a mount: the next call on it. */
static void death(void)
{
    printf("=== SCENARIO death\n");
    char *d[] = { "/bin/minfuse", MNT, 0 };
    pid_t p = run(0, d);
    struct stat st;
    if (!wait_mount())
        return;
    printf("death: stat before: %d\n", stat(MNT "/hello", &st));
    kill(p, SIGKILL);
    waitpid(p, 0, 0);
    int r = stat(MNT "/hello", &st);
    printf("death: stat after the daemon's death: %d %s\n", r, r ? strerror(errno) : "");
    r = open(MNT, O_RDONLY);
    printf("death: open after: %d %s\n", r, r < 0 ? strerror(errno) : "");
    printf("death: umount2: %d %s\n", umount2(MNT, 0), strerror(errno));
}

/* The state letter of a process, from /proc/PID/stat. */
static char state(pid_t p)
{
    char path[64], b[256];
    snprintf(path, sizeof path, "/proc/%d/stat", p);
    int fd = open(path, O_RDONLY);
    ssize_t n = fd < 0 ? -1 : read(fd, b, sizeof b - 1);
    close(fd);
    if (n <= 0)
        return '?';
    b[n] = 0;
    char *q = strrchr(b, ')');
    return q && q[1] ? q[2] : '?';
}

static pid_t reader(int handler)
{
    pid_t r = fork();
    if (r == 0) {
        if (handler) {
            struct sigaction sa = { .sa_handler = caught };
            sigaction(SIGUSR1, &sa, 0);         /* a handler, no SA_RESTART */
        }
        char b[64];
        int fd = open(MNT "/hello", O_RDONLY);
        ssize_t n = read(fd, b, sizeof b);
        printf("stall: read %zd %s\n", n, n < 0 ? strerror(errno) : "");
        _exit(0);
    }
    nap(300);
    return r;
}

static void ended(pid_t r, const char *after)
{
    int st;
    nap(500);
    if (waitpid(r, &st, WNOHANG) == r)
        printf("stall: after %s the reader %s\n", after,
               WIFSIGNALED(st) ? "was killed" : "exited");
    else
        printf("stall: after %s the reader still waits, state %c\n", after, state(r));
}

/* A daemon that never answers READ. (1) A caught signal to the
 * reader, then SIGKILL, then the connection's abort file. (2) The
 * daemon killed under a waiting reader. */
static void stall(void)
{
    printf("=== SCENARIO stall\n");
    char *d[] = { "/bin/minfuse", "-s", MNT, 0 };
    pid_t p = run("/tmp/stall.srv", d);
    if (!wait_mount())
        return;
    struct stat st;
    stat(MNT, &st);
    char abort_path[64];
    snprintf(abort_path, sizeof abort_path, "/sys/fs/fuse/connections/%u/abort", minor(st.st_dev));
    pid_t r = reader(1);
    printf("stall: the reader waits, state %c\n", state(r));
    kill(r, SIGUSR1);
    ended(r, "SIGUSR1 (caught)");
    kill(r, SIGKILL);
    ended(r, "SIGKILL");
    int a = open(abort_path, O_WRONLY);
    printf("stall: write %s: %zd\n", abort_path, a < 0 ? -1 : write(a, "1", 1));
    close(a);
    ended(r, "the abort");
    waitpid(r, 0, 0);
    printf("stall: umount2: %d\n", umount2(MNT, MNT_DETACH));
    reap(p, "daemon");
    dump("/tmp/stall.srv");

    printf("=== SCENARIO stall-death\n");
    p = run(0, d);
    if (!wait_mount())
        return;
    r = reader(0);
    printf("stall: the reader waits, state %c\n", state(r));
    kill(p, SIGKILL);
    waitpid(p, 0, 0);
    ended(r, "the daemon's SIGKILL");
    waitpid(r, 0, 0);
    printf("stall: umount2: %d\n", umount2(MNT, MNT_DETACH));
}

int main(int argc, char **argv)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    mount("proc", "/proc", "proc", 0, 0);
    mount("sys", "/sys", "sysfs", 0, 0);
    mount("dev", "/dev", "devtmpfs", 0, 0);
    mount("tmp", "/tmp", "tmpfs", 0, 0);
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    if (ko >= 0) {
        long r = syscall(SYS_finit_module, ko, "", 0);
        printf("finit: finit_module fuse.ko: %ld %s\n", r, r ? strerror(errno) : "");
        close(ko);
    }
    mount("fusectl", "/sys/fs/fuse/connections", "fusectl", 0, 0);
    mkdir(MNT, 0755);
    mkdir("/tmp/src", 0755);
    int f = open("/tmp/src/hello", O_CREAT | O_WRONLY, 0644);
    write(f, "hello, fuse\n", 12);
    close(f);
    char *judge[] = { argv[0], "judge-c", "judge-goloop-min", 0 };
    if (argc < 2)                       /* this kernel gives init no arguments */
        argc = 3, argv = judge;
    for (int i = 1; i < argc; i++) {
        const char *s = argv[i];
        if (!strncmp(s, "judge-", 6)) {
            trace = 0;
            s += 6;
        }
        if (!strcmp(s, "c")) {
            char *d[] = { "/bin/minfuse", MNT, 0 };
            scenario(trace ? "c" : "judge-c", d, "hello");
        } else if (!strcmp(s, "gohello") || !strcmp(s, "gohello-min")) {
            char *d[] = { "/bin/gohello", "-direct", "-debug", s[7] ? "-minimal" : "-debug", MNT, 0 };
            scenario(s, d, "file.txt");
        } else if (!strcmp(s, "gofusermount")) {
            char *d[] = { "/bin/gohello", MNT, 0 };
            scenario("gofusermount", d, "file.txt");
        } else if (!strcmp(s, "goloop") || !strcmp(s, "goloop-min")) {
            char *d[] = { "/bin/goloop", "-debug", s[6] ? "-minimal" : "-debug", MNT, "/tmp/src", 0 };
            scenario(trace ? s : "judge-goloop", d, "hello");
        } else if (!strcmp(s, "death")) {
            death();
        } else if (!strcmp(s, "stall")) {
            stall();
        }
        trace = 1;
    }
    printf("=== DONE\n");
    sync();
    reboot(RB_POWER_OFF);
    return 0;
}
