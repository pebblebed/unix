/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A measurement, not a differential test (PLAN.md, n1k2): the frames
 * a hundred processes of user/t_bigro.c take on this kernel. Hosted C
 * against musl 1.2.5, run as init with plenty of memory (-m 3G). The
 * free frames are counted from user space: an anonymous mmap here
 * takes its frames at the call (PLAN.md, n1b), so probe children map
 * CHUNK bytes at a time until ENOMEM, each to its own USER_MMAP_MAX,
 * the full ones holding theirs while the next maps on; the sum, in
 * pages, is what was free, to a chunk and a probe's page tables. The
 * count before, the hundred started (each execs /bin/t_bigro "hold",
 * checks its sums and writes a byte to descriptor 3), the count with
 * them running, and the difference a process. Linux commits an
 * anonymous mapping at the touch, so this counts nothing there. */
#include <signal.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

#define CHUNK (64u << 10)
#define PROBE_CHUNKS 4000                            /* under USER_MMAP_MAX's 65536 pages */
#define NPROC 100

static pid_t holders[64];

static unsigned long free_pages(void)
{
    unsigned long total = 0;
    int nh = 0;
    for (;;) {
        int fd[2];
        if (pipe(fd) != 0)
            break;
        pid_t pid = fork();
        if (pid == 0) {
            unsigned long n = 0;
            while (n < PROBE_CHUNKS &&
                   mmap(NULL, CHUNK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) != MAP_FAILED)
                n++;
            write(fd[1], &n, sizeof n);
            if (n < PROBE_CHUNKS)
                _exit(0);
            for (;;)
                pause();
        }
        unsigned long n = 0;
        close(fd[1]);
        if (pid < 0 || read(fd[0], &n, sizeof n) != sizeof n)
            n = 0;
        close(fd[0]);
        total += n * (CHUNK / 4096);
        if (n < PROBE_CHUNKS || nh == 64) {
            waitpid(pid, NULL, 0);
            break;
        }
        holders[nh++] = pid;
    }
    for (int i = 0; i < nh; i++) {
        kill(holders[i], SIGKILL);
        waitpid(holders[i], NULL, 0);
    }
    return total;
}

int main(void)
{
    static pid_t kids[NPROC];
    unsigned long before = free_pages();
    printf("t: bigmem free before %lu pages\n", before);
    fflush(stdout);
    int fd[2];
    if (pipe(fd) != 0)
        return 1;
    int started = 0;
    for (int i = 0; i < NPROC; i++) {
        pid_t pid = fork();
        if (pid == 0) {
            char *argv[] = { "/bin/t_bigro", "hold", NULL };
            char *envp[] = { NULL };
            dup2(fd[1], 3);
            execve(argv[0], argv, envp);
            _exit(1);
        }
        if (pid > 0)
            kids[started++] = pid;
    }
    close(fd[1]);
    int right = 0, got = 0;
    char c;
    while (got < started && read(fd[0], &c, 1) == 1) {
        got++;
        right += c == 'y';
    }
    unsigned long after = free_pages();
    printf("t: bigmem %d started, %d running, %d right\n", started, got, right);
    printf("t: bigmem free with them %lu pages\n", after);
    if (got > 0)
        printf("t: bigmem %lu pages a process\n", (before - after) / (unsigned long)got);
    fflush(stdout);
    for (int i = 0; i < started; i++) {
        kill(kids[i], SIGKILL);
        waitpid(kids[i], NULL, 0);
    }
    unsigned long end = free_pages();
    printf("t: bigmem free after %lu pages\n", end);
    fflush(stdout);
    for (;;)
        pause();
}
