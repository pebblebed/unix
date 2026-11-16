/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A measurement, not a differential test (PLAN.md, m5): the frames
 * private anonymous memory takes on this kernel, step by step. Hosted
 * C against musl 1.2.5, run as init (init=/bin/t_anonmem, -m 128M).
 *
 * The count is the kernel's own, /dev/null's MEM_GETFRAMES
 * (files/mem.h; PLAN.md, m2): the free frames, and the frames by
 * owner, of which a program's pages (user) and the page tables (pt)
 * are printed. A worker makes the mappings and waits at each step;
 * init reads the count when the worker has answered and the count
 * has stood still for two reads. Each line is the step and what it
 * took: the free frames before it less those after, and the change
 * in each owner's. The reference kernel has no such request. */
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <fcntl.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <time.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define PG 4096ul
#define MB (1ul << 20)
#define GB (1ul << 30)
#define MEM_GETFRAMES 0x89f8                         /* files/mem.h: this kernel's count */
#define MEM_FRAMES_WORDS 19
#define OWNER_PT 4
#define OWNER_USER 6

struct count { unsigned long w[MEM_FRAMES_WORDS]; };
static int frames_fd = -1;

/* The count at a quiet moment: two reads 50 ms apart that agree. */
static struct count quiet(void)
{
    struct count a, b;
    struct timespec ts = { 0, 50000000L };
    memset(&a, 0, sizeof a);
    ioctl(frames_fd, MEM_GETFRAMES, a.w);
    for (int i = 0; i < 40; i++) {
        nanosleep(&ts, 0);
        memset(&b, 0, sizeof b);
        ioctl(frames_fd, MEM_GETFRAMES, b.w);
        if (b.w[0] == a.w[0] && b.w[OWNER_USER] == a.w[OWNER_USER] && b.w[OWNER_PT] == a.w[OWNER_PT])
            break;
        a = b;
    }
    return b;
}

static int to_worker[2], from_worker[2];

/* The worker has done its next step; the frames it took. */
static struct count was;
static void step(const char *what)
{
    char c;
    write(to_worker[1], "g", 1);
    if (read(from_worker[0], &c, 1) != 1)
        c = '?';
    struct count now = quiet();
    printf("m: %-34s %6ld frames: user %+6ld, pt %+5ld (free %lu)%s\n", what, (long)(was.w[0] - now.w[0]),
           (long)(now.w[OWNER_USER] - was.w[OWNER_USER]), (long)(now.w[OWNER_PT] - was.w[OWNER_PT]), now.w[0],
           c == 'y' ? "" : " WRONG");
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
    frames_fd = open("/dev/null", O_RDONLY);
    was = quiet();
    if (frames_fd < 0 || was.w[0] == 0) {
        printf("m: no MEM_GETFRAMES on this kernel\n");
        printf("t: done\n");
        for (;;)
            pause();
    }
    printf("m: free at the start %lu frames (user %lu, pt %lu)\n", was.w[0], was.w[OWNER_USER], was.w[OWNER_PT]);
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
    struct count end = quiet();
    printf("m: free at the end %lu frames (user %lu, pt %lu)\n", end.w[0], end.w[OWNER_USER], end.w[OWNER_PT]);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
