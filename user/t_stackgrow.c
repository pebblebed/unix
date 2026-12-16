/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Run as init. Grow a child's stack so its exit gives back every
 * new page. Only Punix exposes the frame census and fixed stack
 * addresses. Linux randomizes the stack and can have a higher
 * hard limit. */
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>
#include "frame_words.h"

#define PAGE 4096
#define LIMIT (8ul << 20)
#define BASE (0x7ffffffff000ul - LIMIT)
#define PAGES 768

static int exited_ok(pid_t pid)
{
    int s;
    return pid > 0 && waitpid(pid, &s, 0) == pid && WIFEXITED(s) && !WEXITSTATUS(s);
}

/* Sample after moving rsp but before writing the intervening pages.
 * A few pages can already hold calls, locals or the initial stack. */
static __attribute__((noinline)) int grow(int fd)
{
    volatile unsigned char stack[PAGES * PAGE];
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    if (fd >= 0 && (frame_words_quiet(fd, before) || before[6] > 64))
        return 0;
    for (int i = PAGES - 1; i >= 0; i--)
        stack[i * PAGE] = i % 251 + 1;
    if (fd >= 0 && (frame_words_quiet(fd, after) || after[6] < before[6] + PAGES - 8))
        return 0;

    pid_t pid = fork();
    if (!pid) {
        for (int i = 0; i < PAGES; i++) {
            if (stack[i * PAGE] != i % 251 + 1)
                _exit(1);
            stack[i * PAGE] = 0;
        }
        _exit(0);
    }
    if (!exited_ok(pid))
        return 0;
    for (int i = 0; i < PAGES; i++)
        if (stack[i * PAGE] != i % 251 + 1)
            return 0;
    return 1;
}

static int recovery(int fd)
{
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    for (int i = 0; i < FRAME_TRIES; i++) {
        if (fd >= 0 && frame_words_quiet(fd, before))
            return 0;
        pid_t pid = fork();
        if (!pid)
            _exit(!grow(fd));
        if (!exited_ok(pid))
            return 0;
        if (fd < 0)
            return 1;
        if (frame_words_quiet(fd, after))
            return 0;
        if (!units_born(before, after))
            return frames_loose(before) == frames_loose(after) && before[6] == after[6];
        /* This attempt's own forks took new units because the last
         * one's are not reaped yet. Let the reaper (REAP_TICKS,
         * 200 ms) run. */
        usleep(500000);
    }
    return 0;
}

static int guard(int punix)
{
    int s;
    uintptr_t addr = (uintptr_t)&s - LIMIT;
    if (punix) {
        volatile unsigned char *bottom = (void *)BASE;
        if (*bottom)
            return 0;
        *bottom = 42;
        addr = BASE - 1;
    }
    pid_t pid = fork();
    if (!pid) {
        *(volatile unsigned char *)addr = 1;
        _exit(1);
    }
    return pid > 0 && waitpid(pid, &s, 0) == pid && WIFSIGNALED(s) && WTERMSIG(s) == SIGSEGV;
}

int main(void)
{
    struct utsname u;
    struct rlimit a, b;
    int punix = !uname(&u) && !strcmp(u.sysname, "Punix");
    int fd = punix ? open("/dev/null", O_RDONLY) : -1;
    setbuf(stdout, NULL);
    printf("t: limits %d\n", !getrlimit(RLIMIT_STACK, &a) &&
           !syscall(SYS_prlimit64, 0, RLIMIT_STACK, NULL, &b) &&
           a.rlim_cur == LIMIT && b.rlim_cur == LIMIT &&
           a.rlim_max == b.rlim_max && (!punix || a.rlim_max == LIMIT));
    printf("t: guard %d\n", guard(punix));
    printf("t: demand cow recovery %d\n", (!punix || fd >= 0) && recovery(fd));
    printf("t: done\n");
    for (;;)
        pause();
}
