/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Raw words preserve the high bits through the syscall boundary. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define HIGH (1UL << 32)

static long call(long op, long a, long b, long c, long d)
{
    long r = syscall(SYS_prctl, op, a, b, c, d);
    return r < 0 ? -errno : r;
}

static long pr(long op, long arg)
{
    return call(op, arg, 0, 0, 0);
}

static void state(const char *label)
{
    char name[17];
    memset(name, '*', sizeof name);
    long r = call(PR_GET_NAME, (long)name, 1, 2, 3);
    int padded = name[16] == '*' && !name[15];
    for (size_t i = strnlen(name, 16); i < 16; i++)
        padded &= !name[i];
    printf("t: %s %ld [%.16s] pad %d dump %ld sticky %ld\n", label,
           r, name, padded, pr(PR_GET_DUMPABLE, 0), pr(PR_GET_NO_NEW_PRIVS, 0));
}

static void show(const char *path, const char *end)
{
    char buf[128] = {0};
    int fd = open(path, O_RDONLY);
    if (read(fd, buf, sizeof buf - 1) > 0) {
        char *p = strstr(buf, end);
        if (p)
            *p = 0;
    }
    close(fd);
    printf("t: %s %s\n", path, buf);
}

static void *worker(void *arg)
{
    if (*(int *)arg) {
        printf("t: worker set %ld %ld\n", pr(PR_SET_NO_NEW_PRIVS, 1),
               pr(PR_SET_DUMPABLE, 1));
        state("private");
        return NULL;
    }
    state("clone");
    printf("t: rename %ld\n", pr(PR_SET_NAME, (long)"worker"));
    state("worker");
    show("/proc/self/status", "\n");
    return NULL;
}

static void clone_test(int set_flags)
{
    pthread_t t;
    if (pthread_create(&t, NULL, worker, &set_flags) || pthread_join(t, NULL))
        puts("t: FAIL clone");
}

int main(int argc, char **argv)
{
    setbuf(stdout, NULL);
    if (argc > 1 && !strcmp(argv[1], "again")) {
        state("exec");
        return 0;
    }
    mount("proc", "/proc", "proc", MS_RDONLY, NULL);
    state("initial");
    printf("t: options %ld %ld %ld\n", pr(-1, 0), pr(9999, 0),
           pr(HIGH | PR_GET_DUMPABLE, 0));
    for (int i = 0; i <= 40; i++)
        if (pr(PR_CAPBSET_READ, i) != 1)
            printf("t: FAIL capability %d\n", i);
    long caps[] = {0, 1, 39, 40, 41, 42, 44, 48, -1, HIGH, HIGH + 40, HIGH + 41};
    for (unsigned i = 0; i < sizeof caps / sizeof *caps; i++)
        printf("t: cap %ld %ld\n", caps[i], call(PR_CAPBSET_READ, caps[i], 1, 2, 3));

    char *page = mmap(NULL, 8192, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (page == MAP_FAILED || mprotect(page + 4096, 4096, PROT_NONE))
        puts("t: FAIL mapping");
    else {
        memset(page + 4081, 'a', 15);
        printf("t: edge %ld\n", pr(PR_SET_NAME, (long)(page + 4081)));
        printf("t: partial %ld\n", pr(PR_SET_NAME, (long)(page + 4082)));
        state("edge");
        page[4095] = 0;
        printf("t: nul %ld\n", pr(PR_SET_NAME, (long)(page + 4094)));
        state("short");
        munmap(page, 8192);
    }
    printf("t: escape %ld\n", pr(PR_SET_NAME, (long)"a\\b\nc"));
    show("/proc/self/status", "\n");
    printf("t: long %ld\n", call(HIGH | PR_SET_NAME, (long)"abcdefghijklmnopq", 1, 2, 3));
    printf("t: fault %ld %ld\n", pr(PR_SET_NAME, 1), pr(PR_GET_NAME, 1));
    state("truncated");
    show("/proc/self/status", "\n");
    show("/proc/self/stat", ") ");
    long values[] = {2, -1, HIGH, HIGH + 1, 1, 0};
    for (unsigned i = 0; i < sizeof values / sizeof *values; i++) {
        long r = call(PR_SET_DUMPABLE, values[i], 1, 2, 3);
        printf("t: dump %ld %ld %ld\n", values[i], r, call(PR_GET_DUMPABLE, 9, 8, 7, 6));
    }
    for (int i = 0; i < 4; i++) {
        long x[4] = {0};
        x[i] = HIGH;
        long get = call(PR_GET_NO_NEW_PRIVS, x[0], x[1], x[2], x[3]);
        printf("t: reserved %d %ld %ld\n", i, get,
               call(PR_SET_NO_NEW_PRIVS, 1 + x[0], x[1], x[2], x[3]));
    }
    printf("t: invalid %ld %ld\n", pr(PR_SET_NO_NEW_PRIVS, 0), pr(PR_SET_NO_NEW_PRIVS, 2));
    state("before");
    clone_test(1);
    state("shared");
    printf("t: reset dump %ld\n", pr(PR_SET_DUMPABLE, 0));
    printf("t: set %ld\n", pr(PR_SET_NO_NEW_PRIVS, 1));
    printf("t: repeat %ld\n", pr(PR_SET_NO_NEW_PRIVS, 1));
    printf("t: clear %ld\n", pr(PR_SET_NO_NEW_PRIVS, 0));
    clone_test(0);
    state("parent");
    pid_t child = fork();
    if (!child) {
        state("fork");
        execl("/bin/t_prctl", "other", "again", NULL);
        _exit(1);
    }
    int status;
    if (child < 0 || waitpid(child, &status, 0) != child || status)
        puts("t: FAIL fork/exec");
    puts("t: done");
    fflush(stdout);
    pause();
}
