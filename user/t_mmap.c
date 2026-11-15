/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The mmap differential test (test/diff/run.sh, syscall/ABI.md;
 * PLAN.md, n1b): what the Go runtime asks of the user half, as
 * doc/net-survey.md measured it. Hosted C against musl 1.2.5, run as
 * init on the reference kernel and on this one; no typed input.
 *
 * The runtime reserves about 1.2 GB of addresses with PROT_NONE and
 * never touches most of it (the page summary, the scavenge index, the
 * first heap arena); it commits pieces of a reservation with
 * mmap(MAP_FIXED, PROT_READ | PROT_WRITE), at its start and inside it,
 * and commits again over a commit; it gives pages back with
 * madvise(MADV_DONTNEED), after which they read zero, and trims a
 * reservation with munmap. The machine has 128 MB, so the
 * reservations succeeding at all says they take no frames.
 *
 * MAP_FIXED (PLAN.md, n1a's Q5, ruled): this kernel takes it only
 * where every page of the range is the caller's own, reserved or
 * mapped by an mmap it made, and answers EINVAL otherwise, so no
 * address is handed out twice by the kernel's own choice; Linux
 * maps over anything. The cases that differ (a range that runs past
 * a reservation's end into a hole, a range in a hole munmap left, an
 * address never mapped) print, on each kernel, whether the answer is
 * the one syscall/ABI.md gives for that kernel: the mapped address
 * on Linux, EINVAL here. Every other line is a fact both agree on; a
 * value is the call's result, or minus its errno. It ends by
 * sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

#define PG 4096ul
#define MB (1ul << 20)

static int here;                        /* running on this kernel (uname) */

static void *res(unsigned long len)
{
    return mmap(0, len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
}

/* mmap(addr, len, prot, MAP_FIXED): the address, or minus the errno. */
static long fixed(char *addr, unsigned long len, int prot)
{
    void *r = mmap(addr, len, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
    return r == MAP_FAILED ? -(long)errno : (long)r;
}

static long sc(int r)
{
    return r < 0 ? -(long)errno : r;
}

/* Every byte of [p, p + n) is zero. */
static int zero(const char *p, unsigned long n)
{
    for (unsigned long i = 0; i < n; i++)
        if (p[i] != 0)
            return 0;
    return 1;
}

/* Fill [p, p + n) with byte v: a write to every page. */
static void fill(char *p, unsigned long n, char v)
{
    memset(p, v, n);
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

/* The documented answer of a MAP_FIXED this kernel refuses: the
 * address there, EINVAL here. */
static int as_documented(long r, char *addr)
{
    return here ? r == -EINVAL : r == (long)addr;
}

int main(void)
{
    struct utsname u;
    setvbuf(stdout, 0, _IOLBF, 0);
    uname(&u);
    here = strcmp(u.sysname, "Punix") == 0;

    /* The reservations of the runtime's start (mallocinit): the page
     * summary's levels, the scavenge index and the first arena; 1.2
     * GB in all, never touched. */
    static const unsigned long sizes[] = { 128 * 1024, MB, 8 * MB, 64 * MB, 512 * MB, 512 * MB, 64 * MB };
    char *r[7];
    int ok = 1;
    for (int i = 0; i < 7; i++) {
        r[i] = res(sizes[i]);
        ok = ok && r[i] != MAP_FAILED;
        if (i == 4)
            printf("t: reserve 512 MB %d\n", r[i] != MAP_FAILED);
    }
    printf("t: reserve 1.2 GB in all %d\n", ok);
    if (!ok) {
        printf("t: done\n");
        for (;;)
            sleep(1);
    }
    printf("t: a store into a reservation faults %d\n", store_sig(r[5] + 100 * MB));

    /* MAP_FIXED, read and write, inside a reservation: at its start,
     * in its middle, and a second commit over the first. */
    char *a = r[3];                                   /* 64 MB, the arena */
    long v = fixed(a, 4 * MB, PROT_READ | PROT_WRITE);
    printf("t: fixed at a reservation's start %d\n", v == (long)a);
    if (v == (long)a) {
        printf("t: committed pages read zero %d\n", zero(a, 4 * MB));
        fill(a, 4 * MB, 7);
        printf("t: committed pages keep a write %d\n", a[4 * MB - 1] == 7);
    }
    printf("t: the page past the commit is still reserved %d\n", store_sig(a + 4 * MB));
    char *m = a + 32 * MB;
    v = fixed(m, 2 * MB, PROT_READ | PROT_WRITE);
    printf("t: fixed in a reservation's middle %d\n", v == (long)m);
    if (v == (long)m) {
        fill(m, 2 * MB, 9);
        printf("t: middle commit holds %d\n", m[MB] == 9);
    }
    printf("t: the page below the middle is still reserved %d\n", store_sig(m - PG));
    v = fixed(m, PG * 4, PROT_READ | PROT_WRITE);
    printf("t: fixed over a commit %d\n", v == (long)m);
    if (v == (long)m)
        printf("t: the second commit reads zero, the rest kept %d\n",
               zero(m, 4 * PG) && m[4 * PG] == 9);
    v = fixed(m, PG, PROT_NONE);
    printf("t: fixed PROT_NONE over a commit %d\n", v == (long)m);
    printf("t: a store there faults %d\n", store_sig(m));
    printf("t: mprotect it back %ld\n", sc(mprotect(m, PG, PROT_READ | PROT_WRITE)));
    printf("t: and it reads zero %d\n", zero(m, PG));

    /* Across a reservation's end: into a page the caller mapped (both
     * take it), and into a hole (Linux maps it; this kernel refuses). */
    char *e = r[2];                                   /* 8 MB */
    printf("t: mprotect the last page of a reservation %ld\n",
           sc(mprotect(e + 8 * MB - PG, PG, PROT_READ | PROT_WRITE)));
    v = fixed(e + 8 * MB - 3 * PG, 3 * PG, PROT_READ | PROT_WRITE);
    printf("t: fixed across the end into a mapped page %d\n", v == (long)(e + 8 * MB - 3 * PG));
    char *h = r[1];                                   /* 1 MB */
    printf("t: munmap a reservation's tail %ld\n", sc(munmap(h + MB - 4 * PG, 4 * PG)));
    v = fixed(h + MB - 6 * PG, 4 * PG, PROT_READ | PROT_WRITE);
    printf("t: fixed across the end into a hole, as documented %d\n",
           as_documented(v, h + MB - 6 * PG));
    printf("t: mprotect past the commit, in the hole %ld\n",
           sc(mprotect(h + MB - PG, PG, PROT_READ)));

    /* mprotect of part of a reservation. */
    char *q = r[4] + 100 * MB;
    printf("t: mprotect part of a reservation %ld\n", sc(mprotect(q, 16 * PG, PROT_READ | PROT_WRITE)));
    printf("t: those pages read zero %d\n", zero(q, 16 * PG));
    fill(q, 16 * PG, 5);
    printf("t: and keep a write %d\n", q[16 * PG - 1] == 5);
    printf("t: the page after is reserved %d\n", store_sig(q + 16 * PG));

    /* madvise(MADV_DONTNEED) on committed pages: zero afterwards, and
     * still mapped. */
    printf("t: madvise DONTNEED %ld\n", sc(madvise(a, 2 * MB, MADV_DONTNEED)));
    printf("t: those pages read zero %d\n", zero(a, 2 * MB));
    printf("t: the pages after keep theirs %d\n", a[2 * MB] == 7 && a[4 * MB - 1] == 7);
    fill(a, PG, 3);
    printf("t: and take a write %d\n", a[0] == 3);
    printf("t: madvise DONTNEED of mprotected pages %ld\n", sc(madvise(q, 16 * PG, MADV_DONTNEED)));
    printf("t: read zero %d\n", zero(q, 16 * PG));
    printf("t: madvise DONTNEED of reserved pages %ld\n", sc(madvise(r[5], 4 * PG, MADV_DONTNEED)));

    /* munmap of part of a reservation, and MAP_FIXED into the hole it
     * leaves (Linux maps it; here the address is never handed out
     * again). */
    char *t = r[5] + 256 * MB;
    printf("t: munmap part of a reservation %ld\n", sc(munmap(t, 64 * MB)));
    printf("t: a store into the hole faults %d\n", store_sig(t + MB));
    printf("t: mprotect of the hole %ld\n", sc(mprotect(t, PG, PROT_READ)));
    printf("t: the rest is reserved %d\n", store_sig(t + 64 * MB));
    printf("t: mprotect of the rest %ld\n", sc(mprotect(t + 64 * MB, PG, PROT_READ | PROT_WRITE)));
    v = fixed(t, 4 * PG, PROT_READ | PROT_WRITE);
    printf("t: fixed into the hole, as documented %d\n", as_documented(v, t));

    /* MAP_FIXED where the caller never mapped, and unaligned. */
    char *never = (char *)0x100000000000ul;           /* nothing at 16 TB on either */
    v = fixed(never, PG, PROT_READ | PROT_WRITE);
    printf("t: fixed where nothing was mapped, as documented %d\n", as_documented(v, never));
    printf("t: fixed unaligned %ld\n", fixed(a + 1, PG, PROT_READ | PROT_WRITE));

    /* The reservations go back whole. */
    ok = 1;
    for (int i = 0; i < 7; i++)
        ok = ok && munmap(r[i], sizes[i]) == 0;
    printf("t: munmap every reservation %d\n", ok);
    printf("t: a store after the munmap faults %d\n", store_sig(a));

    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
