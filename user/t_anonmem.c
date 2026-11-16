/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A measurement, not a differential test (PLAN.md, m5): the frames
 * private anonymous memory takes on this kernel, step by step. Hosted
 * C against musl 1.2.5, run as init (init=/bin/t_anonmem, -m 128M).
 *
 * The free frames are read from user space, user/t_bigmem.c's way
 * turned to what a mapping costs now: a probe child maps 32 MB at a
 * time and writes a byte to each page, telling a pipe its count every
 * GRAIN pages, until a write finds no frame and the kernel kills it;
 * the last count the pipe gave is what was free, to GRAIN pages, the
 * probe's own page tables and the frames the kernel keeps from user
 * writes (USER_FRAME_RESERVE). Init probes; a worker it forked makes
 * the mappings and waits at each step, so a probe never carries the
 * worker's page tables. Each line is the step and the frames it took
 * (the free count before it less the count after). The reference
 * kernel is not asked: its OOM killer would answer each probe. */
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define PG 4096ul
#define MB (1ul << 20)
#define GB (1ul << 30)
#define GRAIN 16

static long free_pages(void)
{
    int fd[2];
    if (pipe(fd) != 0)
        return -1;
    pid_t pid = fork();
    if (pid == 0) {
        volatile char onstack = 1;                   /* the stack page is the child's own first */
        unsigned long n = 0;
        (void)onstack;
        close(fd[0]);
        for (;;) {
            char *q = mmap(0, 32 * MB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (q == MAP_FAILED)
                _exit(0);
            for (unsigned long o = 0; o < 32 * MB; o += PG) {
                q[o] = 1;
                if (++n % GRAIN == 0)
                    write(fd[1], &n, sizeof n);
            }
        }
    }
    unsigned long n = 0, last = 0;
    close(fd[1]);
    while (read(fd[0], &n, sizeof n) == sizeof n)
        last = n;
    close(fd[0]);
    waitpid(pid, 0, 0);
    return (long)last;
}

static int to_worker[2], from_worker[2];

/* The worker has done its next step; the frames it took. */
static long was;
static void step(const char *what)
{
    char c;
    write(to_worker[1], "g", 1);
    if (read(from_worker[0], &c, 1) != 1)
        c = '?';
    long now = free_pages();
    printf("m: %-44s %6ld frames (free %ld)%s\n", what, was - now, now, c == 'y' ? "" : " WRONG");
    was = now;
}

static void wait_go(void)
{
    char c;
    if (read(to_worker[0], &c, 1) != 1)
        _exit(1);
}

static void done(int ok)
{
    write(from_worker[1], ok ? "y" : "n", 1);
}

static void worker(void)
{
    wait_go();
    char *a = mmap(0, 32 * MB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    done(a != MAP_FAILED);
    wait_go();
    int z = 1;
    for (unsigned long o = 0; o < 32 * MB; o += PG)
        z &= a[o] == 0;
    done(z);
    wait_go();
    for (unsigned long o = 0; o < 1000 * PG; o += PG)
        a[o] = 1;
    done(1);
    wait_go();
    done(madvise(a, 1000 * PG, MADV_DONTNEED) == 0 && a[0] == 0);
    wait_go();
    for (unsigned long o = 0; o < 32 * MB; o += PG)
        a[o] = 2;
    done(1);
    wait_go();
    done(madvise(a, 32 * MB, MADV_DONTNEED) == 0 && a[5 * PG] == 0);
    wait_go();
    for (unsigned long o = 0; o < 32 * MB; o += PG)
        a[o] = 3;
    done(munmap(a, 32 * MB) == 0);
    wait_go();
    unsigned long b0 = (unsigned long)syscall(SYS_brk, 0L);
    done((unsigned long)syscall(SYS_brk, b0 + 8 * MB) == b0 + 8 * MB);
    wait_go();
    for (unsigned long o = PG; o < 8 * MB; o += PG)
        ((char *)b0)[o] = 4;
    done(1);
    wait_go();
    done((unsigned long)syscall(SYS_brk, b0) == b0);
    wait_go();
    char *g = mmap(0, GB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    done(g != MAP_FAILED);
    wait_go();
    for (unsigned long o = 0; o < 100 * PG; o += PG)
        g[GB / 2 + o] = 5;
    done(1);
    wait_go();
    int pp[2];
    pipe(pp);
    pid_t kid = fork();                              /* the child holds its copy until told */
    if (kid == 0) {
        char c;
        close(pp[1]);
        read(pp[0], &c, 1);
        for (unsigned long o = 0; o < 50 * PG; o += PG)
            g[GB / 2 + o] = 6;
        write(from_worker[1], "y", 1);
        read(pp[0], &c, 1);
        _exit(0);
    }
    done(kid > 0);
    wait_go();
    write(pp[1], "x", 1);                             /* the child writes 50 of the 100: its done() */
    wait_go();
    close(pp[1]);
    waitpid(kid, 0, 0);
    done(1);
    wait_go();
    done(munmap(g, GB) == 0);
    wait_go();
    _exit(0);
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    if (pipe(to_worker) != 0 || pipe(from_worker) != 0)
        return 1;
    pid_t w = fork();
    if (w == 0)
        worker();
    was = free_pages();
    long again = free_pages();
    printf("m: free at the start %ld pages, read again %ld\n", was, again);
    was = again;
    step("mmap 32 MB read-write");
    step("read every page of it");
    step("write 1000 pages");
    step("MADV_DONTNEED of the 1000");
    step("write all 8192");
    step("MADV_DONTNEED of all");
    step("write all again, munmap");
    step("brk up 8 MB");
    step("write its 2047 pages");
    step("brk back");
    step("mmap 1 GB, no reserve");
    step("write 100 pages of it");
    step("fork");
    step("the child writes 50 of the 100");
    step("the child exits");
    step("munmap of the 1 GB");
    write(to_worker[1], "g", 1);
    waitpid(w, 0, 0);
    long end = free_pages();
    printf("m: free at the end %ld pages\n", end);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
