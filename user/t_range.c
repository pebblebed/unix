/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The range differential test (test/diff/run.sh, syscall/ABI.md;
 * PLAN.md, m3): munmap, mprotect and madvise over addresses the
 * program never mapped. Hosted C against musl 1.2.5, run as init on
 * the reference kernel and on this one; no typed input.
 *
 * A call that only asks about a range must cost the kernel nothing
 * the program can keep, however long the range: before m3 a lookup
 * made the page tables of every page it asked about and kept them
 * until the exit (munmap of 1 GB never mapped took 514 frames), and
 * 64 GB of it panicked the kernel for want of a frame. So each call
 * here is made over 1 GB and over 64 GB never mapped, over a range
 * with one mapping in its middle, and over the whole user half, and
 * the free memory is read before and after. On this kernel it is
 * the kernel's own count of free frames (/dev/null's MEM_GETFRAMES,
 * files/mem.h; PLAN.md, m2), read when two reads agree: an anonymous
 * page takes its frame at its first write since PLAN.md's m5, so a
 * child that maps until it is refused, the probe this test had,
 * counts nothing here any more. The reference kernel has no such
 * request and never took frames at a mapping: there a child maps
 * 64 KB at a time until it is refused or has PROBE_CHUNKS, which it
 * always has. The line is whether
 * the count moved by more than SLACK pages. Then a store to each of
 * a thousand never-mapped addresses, a GB apart, each fault taken and
 * stepped over; and a thousand pages mapped and unmapped at scattered
 * addresses, a page table each on this kernel, which kept an empty
 * table until the exit before PLAN.md's m3b (user/t_trim.c judges
 * that they go back): the line is that a
 * large mapping is still to be had after. Every line is a fact both
 * kernels agree on; a value is the call's result, or minus its
 * errno. It ends by sleeping. */
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <fcntl.h>
#include <sys/ioctl.h>
#include <time.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>

#define PG 4096ul
#define MB (1ul << 20)
#define GB (1ul << 30)
#define CHUNK (64ul << 10)
#define PROBE_CHUNKS 3900                /* 243 MB, more than the machine: a cap */
#define SLACK 64                         /* pages: a probe's grain and its own tables */
#define HALF 0x7ffffffff000ul            /* the user half, as both kernels bound it */

static long sc(int r)
{
    return r < 0 ? -(long)errno : r;
}

#define MEM_GETFRAMES 0x89f8                         /* files/mem.h: this kernel's count */
#define MEM_FRAMES_WORDS 19
static int frames_fd = -1;               /* /dev/null where MEM_GETFRAMES answers: this kernel */

/* This kernel's free frames at a quiet moment: two reads 20 ms apart
 * that agree (a child just reaped is freed by the reaper a little
 * later). */
static long free_frames(void)
{
    unsigned long a[MEM_FRAMES_WORDS], b[MEM_FRAMES_WORDS];
    struct timespec ts = { 0, 20000000L };
    a[0] = 0;
    ioctl(frames_fd, MEM_GETFRAMES, a);
    for (int i = 0; i < 100; i++) {
        nanosleep(&ts, 0);
        b[0] = 0;
        ioctl(frames_fd, MEM_GETFRAMES, b);
        if (b[0] == a[0])
            break;
        a[0] = b[0];
    }
    return (long)b[0];
}

/* The free memory: this kernel's free frames; on the reference
 * kernel the pages a child can map before it is refused,
 * PROBE_CHUNKS * 16 at most and always. */
static long free_pages(void)
{
    int fd[2];
    unsigned long n = 0;
    if (frames_fd >= 0)
        return free_frames();
    if (pipe(fd) != 0)
        return -1;
    pid_t pid = fork();
    if (pid == 0) {
        while (n < PROBE_CHUNKS &&
               mmap(0, CHUNK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) != MAP_FAILED)
            n++;
        write(fd[1], &n, sizeof n);
        _exit(0);
    }
    close(fd[1]);
    if (pid < 0 || read(fd[0], &n, sizeof n) != sizeof n)
        n = 0;
    close(fd[0]);
    waitpid(pid, 0, 0);
    return (long)(n * (CHUNK / PG));
}

static long was;

/* Whether the free memory is what it was at the last call, to SLACK. */
static int steady(void)
{
    long now = free_pages(), d = was - now;
    was = now;
    return now > 0 && d <= SLACK && d >= -SLACK;
}

/* A store to p kills a child with this signal (0 if it does not). */
static int store_sig(char *p)
{
    pid_t c = fork();
    if (c == 0) {
        *(volatile char *)p = 1;
        _exit(0);
    }
    int st = 0;
    waitpid(c, &st, 0);
    return WIFSIGNALED(st) ? WTERMSIG(st) : 0;
}

/* The store below is three bytes (c6 00 01); the handler counts the
 * fault and steps over it. */
static volatile int faults;

static void on_segv(int sig, siginfo_t *si, void *ctx)
{
    ucontext_t *uc = ctx;
    (void)sig; (void)si;
    faults++;
    uc->uc_mcontext.gregs[REG_RIP] += 3;
}

static void store(char *p)
{
    __asm__ volatile("movb $1, (%0)" : : "r"(p) : "memory");
}

static int zero(const char *p, unsigned long n)
{
    for (unsigned long i = 0; i < n; i++)
        if (p[i] != 0)
            return 0;
    return 1;
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    unsigned long w[MEM_FRAMES_WORDS];
    frames_fd = open("/dev/null", O_RDONLY);
    if (frames_fd >= 0 && ioctl(frames_fd, MEM_GETFRAMES, w) != 0) {
        close(frames_fd);                             /* the reference kernel: ENOTTY */
        frames_fd = -1;
    }
    char *never = (char *)0x100000000000ul;           /* nothing at 16 TB on either */
    was = free_pages();
    printf("t: the free memory can be read %d\n", was > 0);
    printf("t: and reads the same again %d\n", steady());

    /* Never mapped: 1 GB, then 64 GB. */
    printf("t: munmap 1 GB never mapped %ld\n", sc(munmap(never, GB)));
    printf("t: mprotect 1 GB never mapped %ld\n", sc(mprotect(never + 2 * GB, GB, PROT_READ)));
    printf("t: madvise 1 GB never mapped %ld\n", sc(madvise(never + 4 * GB, GB, MADV_DONTNEED)));
    printf("t: the free memory is what it was %d\n", steady());
    printf("t: munmap 64 GB never mapped %ld\n", sc(munmap(never + 64 * GB, 64 * GB)));
    printf("t: mprotect 64 GB never mapped %ld\n", sc(mprotect(never + 128 * GB, 64 * GB, PROT_READ)));
    printf("t: madvise 64 GB never mapped %ld\n", sc(madvise(never + 192 * GB, 64 * GB, MADV_DONTNEED)));
    printf("t: the free memory is what it was %d\n", steady());

    /* One mapping in the middle of 2 GB otherwise unmapped: three
     * pages of a reservation committed, the rest of it given back. */
    char *r = mmap(0, 2 * GB, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    char *m = r + GB;
    printf("t: reserve 2 GB %d\n", r != MAP_FAILED);
    printf("t: commit three pages in its middle %ld\n", sc(mprotect(m, 3 * PG, PROT_READ | PROT_WRITE)));
    memset(m, 7, 3 * PG);
    printf("t: munmap below them %ld\n", sc(munmap(r, GB)));
    printf("t: munmap above them %ld\n", sc(munmap(m + 3 * PG, GB - 3 * PG)));
    printf("t: mprotect the 2 GB around them %ld\n", sc(mprotect(r, 2 * GB, PROT_READ)));
    printf("t: they keep their bytes and take a write %d\n", m[0] == 7 && m[3 * PG - 1] == 7 && (m[1] = 8) == 8);
    printf("t: madvise DONTNEED the 2 GB around them %ld\n", sc(madvise(r, 2 * GB, MADV_DONTNEED)));
    printf("t: they read zero %d\n", zero(m, 3 * PG));
    printf("t: mprotect them read-only %ld\n", sc(mprotect(m, 3 * PG, PROT_READ)));
    printf("t: a store there faults %d\n", store_sig(m + PG));
    printf("t: munmap the 2 GB around them %ld\n", sc(munmap(r, 2 * GB)));
    printf("t: a store there faults %d\n", store_sig(m + PG));
    printf("t: the free memory is what it was %d\n", steady());

    /* The whole user half. munmap of it takes the caller's own image
     * and stack, so a child makes the call and dies on its return. */
    printf("t: mprotect the whole user half %ld\n", sc(mprotect(0, HALF, PROT_READ)));
    printf("t: madvise the whole user half %ld\n", sc(madvise(0, HALF, MADV_NORMAL)));
    pid_t c = fork();
    if (c == 0) {
        syscall(SYS_munmap, 0, HALF);
        _exit(0);
    }
    int st = 0;
    waitpid(c, &st, 0);
    printf("t: munmap the whole user half kills the caller %d\n", WIFSIGNALED(st) ? WTERMSIG(st) : 0);
    printf("t: the free memory is what it was %d\n", steady());

    /* A thousand faults at never-mapped addresses, a GB apart. */
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_segv;
    sa.sa_flags = SA_SIGINFO;
    sigaction(SIGSEGV, &sa, 0);
    for (unsigned long i = 0; i < 1000; i++)
        store(never + 1024 * GB + i * GB);
    signal(SIGSEGV, SIG_DFL);
    printf("t: a thousand stores to never-mapped addresses fault %d\n", faults);
    printf("t: the free memory is what it was %d\n", steady());

    /* A thousand pages mapped and unmapped, 4 MB apart. */
    int ok = 1;
    for (int i = 0; i < 1000; i++) {
        char *p = mmap(0, 4 * MB, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        ok = ok && p != MAP_FAILED && mprotect(p, PG, PROT_READ | PROT_WRITE) == 0;
        if (!ok)
            break;
        p[0] = 1;
        ok = munmap(p, 4 * MB) == 0;
    }
    printf("t: a thousand pages mapped and unmapped at scattered addresses %d\n", ok);
    char *big = mmap(0, 32 * MB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    printf("t: and 32 MB is still to be had %d\n", big != MAP_FAILED);
    if (big != MAP_FAILED) {
        for (unsigned long i = 0; i < 32 * MB; i += PG)
            big[i] = 5;
        printf("t: every page of it takes a write %d\n", big[32 * MB - PG] == 5);
        printf("t: munmap it %ld\n", sc(munmap(big, 32 * MB)));
    }

    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
