/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A measurement, not a differential test (PLAN.md, n1k2): the frames
 * a hundred processes of user/t_bigro.c take on this kernel. Hosted C
 * against musl 1.2.5, run as init with plenty of memory (-m 3G). The
 * free frames are the kernel's own count (/dev/null's MEM_GETFRAMES,
 * files/mem.h; PLAN.md, m2), read when two reads agree. (Until
 * PLAN.md's m5 a child mapped until it was refused and its pages
 * were the count; a mapping takes no frame now.) The
 * count before, the hundred started (each execs /bin/t_bigro "hold",
 * checks its sums and writes a byte to descriptor 3), the count with
 * them running, and the difference a process. Linux commits an
 * anonymous mapping at the touch, so this counts nothing there. */
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <sys/ioctl.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

#define NPROC 100
#define MEM_GETFRAMES 0x89f8                         /* files/mem.h */
#define MEM_FRAMES_WORDS 19

static unsigned long free_pages(void)
{
    unsigned long a[MEM_FRAMES_WORDS], b[MEM_FRAMES_WORDS];
    struct timespec ts = { 0, 100000000L };
    int fd = open("/dev/null", O_RDONLY);
    a[0] = b[0] = 0;
    if (fd < 0 || ioctl(fd, MEM_GETFRAMES, a) != 0)
        return 0;
    for (int i = 0; i < 100; i++) {
        nanosleep(&ts, NULL);
        ioctl(fd, MEM_GETFRAMES, b);
        if (b[0] == a[0])
            break;
        a[0] = b[0];
    }
    close(fd);
    return b[0];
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
