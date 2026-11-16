/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Asking for memory the machine does not have (PLAN.md, m1): the
 * differential test (test/diff/run.sh, syscall/ABI.md). Hosted C
 * against musl 1.2.5, run as init on the reference kernel and on this
 * one, both with 128 MB; no typed input.
 *
 * This kernel takes an anonymous mapping's frames at the call (brk,
 * mmap, mprotect of a reservation, MAP_FIXED; PLAN.md, n1b), so a
 * request for more than is free runs out part way and must give back
 * what it took, in batches of at most SPACE_RUN_MAX pages, and answer
 * ENOMEM (brk: the break unmoved) with the user half as it was. Linux
 * commits at the touch: a request above all of memory is ENOMEM at
 * the call (the overcommit heuristic, mode 0), and anything smaller
 * succeeds untouched. The first part is what both agree on: a mapping
 * of 200 MB read-write is ENOMEM (read-only, Linux charges nothing
 * and maps it: a line of each kernel's answer), a small one made
 * before it reads as written
 * after, and memory is there again (32 MB through brk, every page
 * touched, four times over). The second part eats memory on this
 * kernel: chunks of 1 MB until ENOMEM (Linux maps all 256 untouched),
 * two chunks given back, then a brk, an mprotect of a reservation and
 * a MAP_FIXED over one, each of 4 MB, more than the two chunks: here
 * each fails part way and must give back what it took, so one chunk
 * maps after each; there each succeeds. Those lines print whether the
 * answer is the one syscall/ABI.md gives for the kernel the program
 * runs on. Then the chunks read as written and memory is back. It
 * ends by sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <unistd.h>

#define PG 4096ul
#define MB (1ul << 20)
#define NCHUNK 256                      /* 256 MB: more than the machine */

static int here;                        /* running on this kernel (uname) */
static char *chunk[NCHUNK];

static char *anon(unsigned long len, int prot)
{
    void *r = mmap(0, len, prot, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return r == MAP_FAILED ? NULL : r;
}

static unsigned long brk_to(unsigned long a)
{
    return (unsigned long)syscall(SYS_brk, a);
}

/* A mark in the first and the last page of [p, p + n): its own
 * address, so a page mapped at the wrong place reads wrong. */
static void mark(char *p, unsigned long n)
{
    *(unsigned long *)p = (unsigned long)p;
    *(unsigned long *)(p + n - PG) = (unsigned long)(p + n - PG);
}

static int marked(char *p, unsigned long n)
{
    return *(unsigned long *)p == (unsigned long)p &&
           *(unsigned long *)(p + n - PG) == (unsigned long)(p + n - PG);
}

/* 32 MB through brk, every page written and read, then given back;
 * four times, more than the machine holds at once. */
static int memory_back(void)
{
    unsigned long b0 = brk_to(0);
    for (int round = 0; round < 4; round++) {
        if (brk_to(b0 + 32 * MB) != b0 + 32 * MB)
            return 0;
        for (unsigned long o = 0; o < 32 * MB; o += PG)
            *(unsigned long *)(b0 + o) = o + round;
        for (unsigned long o = 0; o < 32 * MB; o += PG)
            if (*(unsigned long *)(b0 + o) != o + round)
                return 0;
        if (brk_to(b0) != b0)
            return 0;
    }
    return 1;
}

/* One chunk maps, reads zero, and is given back. */
static int one_chunk(void)
{
    char *c = anon(MB, PROT_READ | PROT_WRITE);
    if (c == NULL)
        return 0;
    int ok = *(volatile unsigned long *)(c + MB / 2) == 0;
    return munmap(c, MB) == 0 && ok;
}

int main(void)
{
    struct utsname u;
    uname(&u);
    here = strcmp(u.sysname, "Punix") == 0;

    /* What both agree on. */
    char *a = anon(16 * PG, PROT_READ | PROT_WRITE);
    if (a != NULL)
        mark(a, 16 * PG);
    printf("t: small mapping %d\n", a != NULL);
    errno = 0;
    char *big = anon(200 * MB, PROT_READ | PROT_WRITE);
    int e = errno;
    printf("t: 200 MB read-write %d errno %d\n", big != NULL, e);
    errno = 0;
    big = anon(200 * MB, PROT_READ);
    e = errno;
    printf("t: 200 MB read-only, as documented %d\n", here ? big == NULL && e == ENOMEM : big != NULL);
    if (big != NULL)
        munmap(big, 200 * MB);
    printf("t: small mapping reads as written %d\n", a != NULL && marked(a, 16 * PG));
    printf("t: memory back %d\n", memory_back());
    fflush(stdout);

    /* Memory eaten: here to ENOMEM, there 256 chunks untouched but
     * for their marks. */
    int n = 0;
    errno = 0;
    while (n < NCHUNK && (chunk[n] = anon(MB, PROT_READ | PROT_WRITE)) != NULL) {
        mark(chunk[n], MB);
        n++;
    }
    e = errno;
    printf("t: chunks, as documented %d\n", here ? n < NCHUNK && e == ENOMEM : n == NCHUNK);
    if (n >= 2) {                       /* two chunks free */
        munmap(chunk[--n], MB);
        munmap(chunk[--n], MB);
    }

    unsigned long b0 = brk_to(0), b1 = brk_to(b0 + 4 * MB);
    printf("t: brk past memory, as documented %d\n", here ? b1 == b0 : b1 == b0 + 4 * MB);
    brk_to(b0);
    printf("t: a chunk after the brk %d\n", one_chunk());

    char *r = anon(4 * MB, PROT_NONE);
    errno = 0;
    int m = mprotect(r, 4 * MB, PROT_READ | PROT_WRITE);
    e = errno;
    printf("t: mprotect past memory, as documented %d\n", r != NULL && (here ? m == -1 && e == ENOMEM : m == 0));
    printf("t: a chunk after the mprotect %d\n", one_chunk());
    if (r != NULL)
        munmap(r, 4 * MB);

    r = anon(4 * MB, PROT_NONE);
    errno = 0;
    void *f = r == NULL ? MAP_FAILED :
              mmap(r, 4 * MB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
    e = errno;
    printf("t: fixed past memory, as documented %d\n", r != NULL && (here ? f == MAP_FAILED && e == ENOMEM : f == r));
    printf("t: a chunk after the fixed %d\n", one_chunk());
    if (r != NULL)
        munmap(r, 4 * MB);

    int right = 1;
    for (int i = 0; i < n; i++)
        right &= marked(chunk[i], MB);
    printf("t: chunks read as written %d\n", right && marked(a, 16 * PG));
    for (int i = 0; i < n; i++)
        munmap(chunk[i], MB);
    printf("t: memory back after the chunks %d\n", memory_back());
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
