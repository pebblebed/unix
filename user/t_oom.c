/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Asking for memory the machine does not have (PLAN.md, m1, m5): the
 * differential test (test/diff/run.sh, syscall/ABI.md). Hosted C
 * against musl 1.2.5, run as init on the reference kernel and on this
 * one, both with 128 MB; no typed input.
 *
 * Both kernels give private anonymous memory untouched and find a
 * frame for a page at its first write (this one since PLAN.md's m5;
 * until then it took the frames at the call, and this test was of
 * the undo when they ran out part way). So nearly every line is one
 * both agree on: a mapping of 200 MB read-write is ENOMEM (one
 * request for more than all of memory: the reference kernel's
 * overcommit heuristic, which this kernel keeps) and read-only it
 * is made and reads zero; a small mapping made before reads as
 * written after; memory is there again (32 MB through brk, every
 * page touched, four times over); 256 chunks of 1 MB, twice the
 * machine, all map, marked at both ends; a brk, an mprotect of a
 * reservation and a MAP_FIXED over one, of 4 MB each, succeed with
 * the chunks standing; the chunks read as written.
 *
 * What is left of running out at the call is the page tables, which
 * this kernel takes for a mapping's whole range before it maps any
 * of it, all or none (PLAN.md, m3). So here a child first holds all
 * but a few hundred frames (it writes as many pages as the kernel's
 * own count of free frames allows: /dev/null's MEM_GETFRAMES,
 * files/mem.h), and then 1 GB with
 * MAP_NORESERVE, whose tables are 512 frames, is ENOMEM, by mmap and
 * by MAP_FIXED over a reservation, with nothing kept: the
 * reservation is still one, a page of it commits and takes a write,
 * and a chunk maps after each. The reference kernel is not asked
 * (its page tables come at the touch); the lines print whether the
 * answer is the one syscall/ABI.md gives for the kernel the program
 * runs on. It ends by sleeping, so neither kernel has an init exit
 * to react to. */
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <sys/wait.h>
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

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: this kernel's count of its frames */
#define MEM_FRAMES_WORDS 19
/* This kernel's free frames, or -1 on the reference kernel (ENOTTY). */
static long free_frames(void)
{
    unsigned long w[MEM_FRAMES_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    long r = fd >= 0 && ioctl(fd, MEM_GETFRAMES, w) == 0 ? (long)w[0] : -1;
    if (fd >= 0)
        close(fd);
    return r;
}

/* A child that writes n pages and keeps them until killed. */
static pid_t hold(long n)
{
    int fd[2];
    char c;
    if (pipe(fd) != 0)
        return -1;
    pid_t pid = fork();
    if (pid == 0) {
        char *q = anon((unsigned long)n * PG, PROT_READ | PROT_WRITE);
        if (q != NULL)
            for (long i = 0; i < n; i++)
                q[(unsigned long)i * PG] = 1;
        write(fd[1], "h", 1);
        for (;;)
            pause();
    }
    close(fd[1]);
    read(fd[0], &c, 1);
    close(fd[0]);
    return pid;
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
    printf("t: 200 MB read-only %d errno %d, reads zero %d\n", big != NULL, e,
           big != NULL && big[0] == 0 && big[100 * MB] == 0 && big[200 * MB - 1] == 0);
    if (big != NULL)
        munmap(big, 200 * MB);
    printf("t: small mapping reads as written %d\n", a != NULL && marked(a, 16 * PG));
    printf("t: memory back %d\n", memory_back());
    fflush(stdout);

    /* Twice the machine in chunks, untouched but for their marks. */
    int n = 0;
    errno = 0;
    while (n < NCHUNK && (chunk[n] = anon(MB, PROT_READ | PROT_WRITE)) != NULL) {
        mark(chunk[n], MB);
        n++;
    }
    e = errno;
    printf("t: chunks %d errno %d\n", n, e);
    if (n >= 2) {                       /* two chunks free */
        munmap(chunk[--n], MB);
        munmap(chunk[--n], MB);
    }

    unsigned long b0 = brk_to(0), b1 = brk_to(b0 + 4 * MB);
    printf("t: brk with the chunks standing %d\n", b1 == b0 + 4 * MB);
    brk_to(b0);
    printf("t: a chunk after the brk %d\n", one_chunk());

    char *r = anon(4 * MB, PROT_NONE);
    errno = 0;
    int m = mprotect(r, 4 * MB, PROT_READ | PROT_WRITE);
    e = errno;
    printf("t: mprotect of a reservation %d errno %d\n", r != NULL ? m : -2, e);
    printf("t: a chunk after the mprotect %d\n", one_chunk());
    if (r != NULL)
        munmap(r, 4 * MB);

    r = anon(4 * MB, PROT_NONE);
    errno = 0;
    void *f = r == NULL ? MAP_FAILED :
              mmap(r, 4 * MB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
    e = errno;
    printf("t: fixed over a reservation %d errno %d\n", r != NULL && f == r, e);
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
    fflush(stdout);

    /* Here: no frames for a mapping's page tables. */
    int refused = 1, fixed = 1, kept = 1, after = 1;
    if (here) {
        /* All but LEFT frames held: more than the frames kept from a
         * program's writes and a small mapping's needs, fewer than
         * the 512 tables of 1 GB. */
        enum { LEFT = 300 };
        long free = free_frames();
        pid_t h = free > 4096 ? hold(free - LEFT) : -1;
        long left = free_frames();
        if (left < 0 || left > 450)
            h = -1;                     /* the holder did not hold: the lines below say so */
        char *res = (char *)mmap(0, 1ul << 30, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        errno = 0;
        void *g = mmap(0, 1ul << 30, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        refused = h > 0 && g == MAP_FAILED && errno == ENOMEM;
        after = one_chunk();
        errno = 0;
        g = res == MAP_FAILED ? MAP_FAILED :
            mmap(res, 1ul << 30, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED | MAP_NORESERVE, -1, 0);
        fixed = res != MAP_FAILED && g == MAP_FAILED && errno == ENOMEM;
        kept = res != MAP_FAILED && mprotect(res + 512 * MB, PG, PROT_READ | PROT_WRITE) == 0 &&
               (res[512 * MB] = 5) == 5 && munmap(res, 1ul << 30) == 0;
        after = after && one_chunk();
        if (h > 0) {
            kill(h, SIGKILL);
            waitpid(h, 0, 0);
        }
    }
    printf("t: 1 GB with no frames for its tables, as documented %d\n", refused);
    printf("t: fixed over a reservation likewise, as documented %d\n", fixed);
    printf("t: the reservation kept and a page of it committed %d\n", kept);
    printf("t: a chunk after each %d\n", after);
    printf("t: memory back at the end %d\n", memory_back());
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
