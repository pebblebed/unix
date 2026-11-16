/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Private anonymous memory takes a frame when it is first written,
 * not when it is mapped (PLAN.md, m5): the differential test
 * (test/diff/run.sh, syscall/ABI.md). Hosted C against musl 1.2.5,
 * run as init on the reference kernel and on this one, both with
 * 128 MB; no typed input.
 *
 * What can be compared is behaviour, never a count of frames (those
 * are user/t_anonmem.c's, on this kernel alone). A mapping of 32 MB
 * read-write is made and reads zero wherever it is read; 1 GB
 * read-write is refused by both at the call (the reference kernel's
 * overcommit heuristic: one mapping above all of memory) and made by
 * both with MAP_NORESERVE, eight times the machine, its ends and
 * middle reading zero and holding a write; a write to one page is
 * its own and its neighbours still read zero; MADV_DONTNEED of
 * written pages leaves them reading zero and writable again; the
 * break grows and shrinks by the same rule; after a fork the parent
 * and the child each write a page written before the fork and one
 * never written, and neither reads the other's bytes; untouched
 * pages made read-only read zero, refuse a store with SIGSEGV, and
 * take one when writable again. Last, a child maps more than the
 * machine has, 32 MB at a time, and writes every page: when no frame
 * can be had for a write the process is killed with SIGKILL (the
 * reference kernel's OOM killer; this kernel's fault path), init
 * lives, and the memory is there again. It ends by sleeping. */
#include <errno.h>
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

static char *anon(unsigned long len, int prot, int more)
{
    void *r = mmap(0, len, prot, MAP_PRIVATE | MAP_ANONYMOUS | more, -1, 0);
    return r == MAP_FAILED ? NULL : r;
}

static unsigned long brk_to(unsigned long a)
{
    return (unsigned long)syscall(SYS_brk, a);
}

static int zero(const char *p, unsigned long n)
{
    for (unsigned long i = 0; i < n; i++)
        if (p[i] != 0)
            return 0;
    return 1;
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

/* The first, a middle and the last page of [p, p + n) read zero. */
static int ends_zero(const char *p, unsigned long n)
{
    return zero(p, PG) && zero(p + (n / 2 & ~(PG - 1)), PG) && zero(p + n - PG, PG);
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);

    /* Mapped at once, and zero wherever read. */
    char *a = anon(32 * MB, PROT_READ | PROT_WRITE, 0);
    printf("t: 32 MB read-write maps %d\n", a != NULL);
    if (a == NULL)
        a = anon(64 * PG, PROT_READ | PROT_WRITE, 0);
    printf("t: its untouched pages read zero %d\n", ends_zero(a, 32 * MB));
    errno = 0;
    char *g = anon(GB, PROT_READ | PROT_WRITE, 0);
    int e = errno;
    printf("t: 1 GB read-write %d errno %d\n", g != NULL, e);
    if (g != NULL)
        munmap(g, GB);
    errno = 0;
    g = anon(GB, PROT_READ | PROT_WRITE, MAP_NORESERVE);
    e = errno;
    printf("t: 1 GB read-write, no reserve %d errno %d\n", g != NULL, e);
    if (g != NULL) {
        int z = ends_zero(g, GB);
        g[GB / 2] = 7;
        g[GB - 1] = 9;
        printf("t: it reads zero and holds a write %d\n",
               z && g[GB / 2] == 7 && g[GB - 1] == 9 && g[GB / 2 + PG] == 0 && g[0] == 0);
        printf("t: and is unmapped %d\n", munmap(g, GB));
    }

    /* One page written; its neighbours are not. */
    char *w = a + 100 * PG;
    memset(w, 0x5a, PG);
    int own = 1;
    for (unsigned long i = 0; i < PG; i++)
        own &= w[i] == 0x5a;
    printf("t: a written page reads as written %d\n", own);
    printf("t: its neighbours read zero %d\n", zero(w - PG, PG) && zero(w + PG, PG));

    /* MADV_DONTNEED: written pages, untouched ones between them. */
    char *d = a + 200 * PG;
    for (int i = 0; i < 64; i += 2)
        memset(d + i * PG, i + 1, PG);
    int r = madvise(d, 64 * PG, MADV_DONTNEED);
    printf("t: dontneed %d, then zero %d\n", r, zero(d, 64 * PG));
    d[5 * PG] = 3;
    d[6 * PG] = 4;
    printf("t: a write after it holds %d\n", d[5 * PG] == 3 && d[6 * PG] == 4 && d[5 * PG + 1] == 0 && zero(d + 7 * PG, PG));
    printf("t: the page beside the range kept %d\n", own && w[0] == 0x5a);
    r = madvise(a, 32 * MB, MADV_DONTNEED);
    printf("t: dontneed of all 32 MB %d, then zero %d\n", r, zero(w, PG) && zero(d, 64 * PG) && ends_zero(a, 32 * MB));

    /* The break. */
    unsigned long b0 = brk_to(0), b1 = brk_to(b0 + 8 * MB);
    char *h = (char *)((b0 + PG - 1) & ~(PG - 1));
    printf("t: brk grows 8 MB %d\n", b1 == b0 + 8 * MB);
    if (b1 == b0 + 8 * MB) {
        printf("t: the new heap reads zero %d\n", ends_zero(h, 8 * MB - PG));
        h[3 * MB] = 1;
        h[3 * MB + PG] = 2;
        printf("t: a write to it holds %d\n", h[3 * MB] == 1 && h[3 * MB + PG] == 2 && h[3 * MB - 1] == 0);
        brk_to(b0);
        b1 = brk_to(b0 + 8 * MB);
        printf("t: shrunk and grown again it reads zero %d\n", b1 == b0 + 8 * MB && h[3 * MB] == 0 && h[3 * MB + PG] == 0);
        brk_to(b0);
    }

    /* A fork: a page written before it and a page never written,
     * each written by both after. */
    char *f = a + 400 * PG;
    f[0] = 'p';
    int pp[2], cc[2];
    if (pipe(pp) != 0 || pipe(cc) != 0)
        return 1;
    pid_t kid = fork();
    if (kid == 0) {
        char c;
        int ok = f[0] == 'p' && f[PG] == 0;         /* what the fork gave it */
        f[0] = 'c';
        f[PG] = 'c';
        f[2 * PG] = 'c';
        write(cc[1], "x", 1);                        /* the child has written */
        read(pp[0], &c, 1);                          /* the parent has written */
        ok = ok && f[0] == 'c' && f[PG] == 'c' && f[2 * PG] == 'c' && f[3 * PG] == 0;
        _exit(ok ? 0 : 1);
    }
    char c;
    read(cc[0], &c, 1);
    int before = f[0] == 'p' && f[PG] == 0 && f[2 * PG] == 0;
    f[0] = 'P';
    f[PG] = 'P';
    f[3 * PG] = 'P';
    write(pp[1], "x", 1);
    int st = -1;
    waitpid(kid, &st, 0);
    printf("t: the parent does not read the child's bytes %d\n", before);
    printf("t: the child does not read the parent's %d\n", WIFEXITED(st) && WEXITSTATUS(st) == 0);
    printf("t: the parent's own hold %d\n", f[0] == 'P' && f[PG] == 'P' && f[2 * PG] == 0 && f[3 * PG] == 'P');

    /* Read-only and back, of pages never written. */
    char *m = a + 600 * PG;
    r = mprotect(m, 8 * PG, PROT_READ);
    printf("t: untouched pages read-only %d, read zero %d\n", r, zero(m, 8 * PG));
    printf("t: a store there is signal %d\n", store_sig(m + 2 * PG));
    r = mprotect(m, 8 * PG, PROT_READ | PROT_WRITE);
    m[2 * PG] = 6;
    printf("t: writable again %d, a store holds %d\n", r, m[2 * PG] == 6 && zero(m + 3 * PG, PG) && zero(m, PG));

    /* No frame for a write: 256 MB mapped, 32 MB at a time, every
     * page written. The child touches its stack first, so the store
     * that finds no memory is to the mapping. */
    kid = fork();
    if (kid == 0) {
        volatile char onstack = 1;
        (void)onstack;
        for (int i = 0; i < 8; i++) {
            char *q = anon(32 * MB, PROT_READ | PROT_WRITE, 0);
            if (q == NULL)
                _exit(2);
            for (unsigned long o = 0; o < 32 * MB; o += PG)
                q[o] = 1;
        }
        _exit(3);
    }
    st = -1;
    waitpid(kid, &st, 0);
    printf("t: writing more than the machine has: signal %d, exit %d\n", WIFSIGNALED(st) ? WTERMSIG(st) : 0,
           WIFEXITED(st) ? WEXITSTATUS(st) : -1);
    for (unsigned long o = 0; o < 32 * MB; o += PG)
        a[o] = (char)(o >> 12);
    int back = 1;
    for (unsigned long o = 0; o < 32 * MB; o += PG)
        back &= a[o] == (char)(o >> 12);
    printf("t: init lives and 32 MB can be written %d\n", back);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
