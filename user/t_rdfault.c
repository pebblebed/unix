/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md) of what a
 * read or a write whose user buffer faults does to the file's state
 * (PLAN.md, p2). Hosted C against musl 1.2.5, run as init on the
 * reference kernel and on this one; the harness feeds
 * user/t_rdfault.stdin to the terminal once "t: ready" is printed.
 * The buffers: an unmapped page (the edge), a read-only page never
 * written (a write fault there), the two good pages below the edge
 * (a copy that runs into it is partial), and an untouched writable
 * page (demand-zero: a read into it must succeed). For each source
 * (a pipe, the terminal canonical and raw, an eventfd, /dev/zero,
 * /dev/null, a regular file) a faulting read, then a good read that
 * says what is left: its count and its bytes, or the error; for a
 * regular file, the position. Then the same for a write from a bad
 * source: what it answered and what entered. One "t: " line per
 * fact; each line computes its facts before printing them. A fact
 * the two kernels are known to answer differently, and that PLAN.md
 * (p2) records as left, is printed "n: ", which the harness does not
 * compare: it stays in the serial log (DIFF_KEEP) for the record.
 * The counts of the pipe's reads that find bytes are compared: both
 * kernels count whole pieces of the pipe's buffers and leave whole a
 * piece whose copy faults (PLAN.md, p3; files/pipe2.lean), but for a
 * long read that the capacities answer differently (4096 bytes here,
 * 16 pages there) and readv, one call a vector here (syscall/ABI.md).
 * pipe_keeps judges what any count must keep (every byte counted or
 * still in the pipe, in order) and pipe_buffers the reference
 * kernel's rules, each line compared. The pipe's empty, end-of-file
 * and untouched-buffer reads, and its writes, are compared. It ends
 * by sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#define PG 4096

static char *base;      /* two good pages; the edge above them unmapped */
static char *edge;
static char *ro;        /* read-only, never written */
static char *fresh;     /* writable, never touched before its read */

static const char *en(int e)
{
    static char other[4][24];
    static int k;
    switch (e) {
    case EAGAIN: return "EAGAIN";
    case EINVAL: return "EINVAL";
    case EBADF: return "EBADF";
    case EFAULT: return "EFAULT";
    case EINTR: return "EINTR";
    }
    k = (k + 1) % 4;
    snprintf(other[k], sizeof other[k], "errno %d", e);
    return other[k];
}

/* A call's result with its error taken at once: the count, or minus
 * the errno. */
static long sc(long r)
{
    return r < 0 ? -(long)errno : r;
}

/* A result as text: the count, or the error's name. */
static const char *ans(long r)
{
    static char buf[8][24];
    static int k;
    if (r < 0)
        return en((int)-r);
    k = (k + 1) % 8;
    snprintf(buf[k], sizeof buf[k], "%ld", r);
    return buf[k];
}

static long rd(int fd, void *p, size_t n)
{
    return sc(syscall(SYS_read, fd, p, n));
}

static long wr(int fd, const void *p, size_t n)
{
    return sc(syscall(SYS_write, fd, p, n));
}

/* What a good read of up to n bytes finds: the count and, for a
 * short one, the bytes (a newline as |); for a long one, the count
 * and whether every byte is the pattern's (pat(i) at offset i from
 * `from`). */
static char good[2 * 65536];

static const char *next(int fd, size_t n)
{
    static char out[4][160];
    static int k;
    k = (k + 1) % 4;
    long r = rd(fd, good, n);
    if (r < 0) {
        snprintf(out[k], sizeof out[k], "%s", en((int)-r));
    } else if (r <= 32) {
        char t[40];
        for (long i = 0; i < r; i++)
            t[i] = good[i] == '\n' ? '|' : good[i];
        snprintf(out[k], sizeof out[k], "%ld '%.*s'", r, (int)r, t);
    } else {
        snprintf(out[k], sizeof out[k], "%ld", r);
    }
    return out[k];
}

/* The pattern a long write carries, and how far a read's bytes keep
 * to it from offset `from`. */
static char pat(long i) { return (char)('a' + (i % 23)); }

static long pattern_run(const char *p, long n, long from)
{
    long i = 0;
    while (i < n && p[i] == pat(from + i))
        i++;
    return i;
}

static void fill(char *p, long n, long from)
{
    for (long i = 0; i < n; i++)
        p[i] = pat(from + i);
}

/* ---- the pipe ------------------------------------------------------ */

static int pr, pw;      /* the case's pipe, neither end blocking */

/* Each case on a pipe of its own, so no case sees what an earlier
 * one left in the reference kernel's ring (an empty buffer a failed
 * write installs, which a later small write merges into). */
static void fresh_pipe(void)
{
    if (pr > 0) {
        close(pr);
        close(pw);
    }
    int p[2];
    pipe(p);
    pr = p[0];
    pw = p[1];
    fcntl(pr, F_SETFL, O_NONBLOCK);
    fcntl(pw, F_SETFL, O_NONBLOCK);
}

static void pipe_reads(void)
{
    const char *s = "0123456789abcdef";
    long r;

    fresh_pipe();
    wr(pw, s, 16);
    r = rd(pr, edge, 16);
    printf("t: pipe read unmapped %s, then %s\n", ans(r), next(pr, 64));
    fresh_pipe();
    wr(pw, s, 16);
    r = rd(pr, ro, 16);
    printf("t: pipe read read-only %s, then %s\n", ans(r), next(pr, 64));
    fresh_pipe();
    wr(pw, s, 16);
    r = rd(pr, fresh, 16);
    printf("t: pipe read untouched %s '%.16s', then %s\n", ans(r), fresh, next(pr, 64));
    /* nothing in the pipe: what the read would answer anyway */
    fresh_pipe();
    r = rd(pr, edge, 16);
    printf("t: pipe read unmapped empty %s\n", ans(r));
    /* partial: 16 bytes, 8 of them below the edge */
    fresh_pipe();
    wr(pw, s, 16);
    r = rd(pr, edge - 8, 16);
    printf("t: pipe read across the edge by 8 %s, then %s\n", ans(r), next(pr, 64));
    /* 8192 bytes, one write; the buffer's first page good */
    fresh_pipe();
    fill(good, 8192, 0);
    wr(pw, good, 8192);
    memset(base, 0, 2 * PG);
    r = rd(pr, base + PG, 8192);
    long run = pattern_run(base + PG, PG, 0);
    long left = rd(pr, good, sizeof good);
    printf("n: pipe read 8192 a page below the edge %s (pattern %ld), then %s from %ld\n",
           ans(r), run, ans(left), left > 0 ? pattern_run(good, left, r > 0 ? r : 0) : 0);
    /* 4096 bytes, one write; the buffer starting 1024 below the edge */
    fresh_pipe();
    fill(good, PG, 0);
    wr(pw, good, PG);
    r = rd(pr, edge - 1024, PG);
    left = rd(pr, good, sizeof good);
    printf("t: pipe read 4096 1024 below the edge %s, then %s\n", ans(r), ans(left));
    /* the same with 300 below: a whole chunk and a part */
    fresh_pipe();
    fill(good, PG, 0);
    wr(pw, good, PG);
    r = rd(pr, edge - 300, PG);
    left = rd(pr, good, sizeof good);
    printf("t: pipe read 4096 300 below the edge %s, then %s\n", ans(r), ans(left));
    /* the same with 16 bytes in four writes of 4 */
    fresh_pipe();
    for (int i = 0; i < 4; i++)
        wr(pw, s + 4 * i, 4);
    r = rd(pr, edge - 8, 16);
    printf("t: pipe read four writes across the edge by 8 %s, then %s\n", ans(r), next(pr, 64));
    /* readv: a good first vector, a bad second */
    fresh_pipe();
    wr(pw, s, 16);
    struct iovec v[2] = { { base, 8 }, { edge, 8 } };
    r = sc(syscall(SYS_readv, pr, v, 2));
    printf("n: pipe readv good then unmapped %s, then %s\n", ans(r), next(pr, 64));
    fresh_pipe();
    wr(pw, s, 16);
    struct iovec v2[2] = { { edge, 8 }, { base, 8 } };
    r = sc(syscall(SYS_readv, pr, v2, 2));
    printf("t: pipe readv unmapped then good %s, then %s\n", ans(r), next(pr, 64));
}

/* ---- a faulting pipe read loses no bytes (p3's judge) -------------- */

/* After a read whose copy faulted: the bytes it counted, found at the
 * start of its buffer, then all the pipe still holds, against the n
 * bytes the write took. The line says so only when every byte is
 * there once, in order, as the reference kernel's always is; the
 * kernel before p3 takes its chunk before the copy out, and the line
 * says how many of the n are left. It holds whatever the count, so
 * it stands even where the counts above may differ. */
static char sent[8192], held[8192 + 64];

static void keeps(const char *what, long r, const char *at, long n)
{
    long have = r > 0 ? r : 0;
    memcpy(held, at, (size_t)have);
    for (;;) {
        long m = rd(pr, held + have, sizeof held - (size_t)have);
        if (m <= 0)
            break;
        have += m;
    }
    if (have == n && memcmp(held, sent, (size_t)n) == 0)
        printf("t: pipe keeps after %s: every byte, in order\n", what);
    else
        printf("t: pipe keeps after %s: %ld of %ld, %s\n", what, have, n,
               memcmp(held, sent, (size_t)(have < n ? have : n)) == 0 ? "a prefix" : "out of order");
}

static void pipe_keeps(void)
{
    long r, n;

    memcpy(sent, "0123456789abcdef", 16);
    fresh_pipe();
    n = wr(pw, sent, 16);
    r = rd(pr, edge, 16);
    keeps("a read unmapped", r, edge, n);
    fresh_pipe();
    n = wr(pw, sent, 16);
    r = rd(pr, ro, 16);
    keeps("a read read-only", r, ro, n);
    fresh_pipe();
    n = wr(pw, sent, 16);
    r = rd(pr, edge - 8, 16);
    keeps("a read across the edge by 8", r, edge - 8, n);
    fresh_pipe();
    n = 0;
    for (int i = 0; i < 4; i++)
        n += wr(pw, sent + 4 * i, 4);
    r = rd(pr, edge - 8, 16);
    keeps("four writes, a read across the edge by 8", r, edge - 8, n);
    fresh_pipe();
    n = wr(pw, sent, 16);
    struct iovec v[2] = { { base, 8 }, { edge, 8 } };
    r = sc(syscall(SYS_readv, pr, v, 2));
    keeps("readv good then unmapped", r, base, n);
    fresh_pipe();
    n = wr(pw, sent, 16);
    struct iovec v2[2] = { { edge, 8 }, { base, 8 } };
    r = sc(syscall(SYS_readv, pr, v2, 2));
    keeps("readv unmapped then good", r, base, n);
    /* long writes: the pattern, as far as each kernel's pipe takes it */
    fill(sent, sizeof sent, 0);
    fresh_pipe();
    n = wr(pw, sent, sizeof sent);
    r = rd(pr, base + PG, sizeof sent);
    keeps("a read of 8192 a page below the edge", r, base + PG, n);
    fresh_pipe();
    n = wr(pw, sent, PG);
    r = rd(pr, edge - 1024, PG);
    keeps("a read of 4096 1024 below the edge", r, edge - 1024, n);
    fresh_pipe();
    n = wr(pw, sent, PG);
    r = rd(pr, edge - 300, PG);
    keeps("a read of 4096 300 below the edge", r, edge - 300, n);
}

/* ---- the reference kernel's pipe buffers (p3's count) -------------- */

/* A pipe read counts whole pieces, a piece being the rest of the oldest
 * buffer or of the request, and leaves whole a piece whose copy faults.
 * A small write merges into the newest buffer while its page has room
 * past all that was ever written to it; a write that faults on a new
 * page leaves that page in the pipe, empty, for the next small write to
 * merge into, and poll finds it readable. A read waits only for its
 * first byte. files/pipe_linux_sim.py models each rule, and these lines
 * are the reference kernel's on each. */
static void pipe_buffers(void)
{
    long a, b, c, d, e, f;

    fill(sent, sizeof sent, 0);
    /* two buffers: 1500 written after 3000 of which 2000 were read */
    fresh_pipe();
    a = wr(pw, sent, 3000);
    b = rd(pr, good, 2000);
    c = wr(pw, sent, 1500);
    d = rd(pr, edge - 1800, 2500);
    e = rd(pr, good, sizeof good);
    printf("t: pipe buffers, a read across two: %s %s %s, %s, then %s\n", ans(a), ans(b), ans(c),
           ans(d), ans(e));
    /* one buffer: two writes of 1000 merged */
    fresh_pipe();
    a = wr(pw, sent, 1000);
    b = wr(pw, sent, 1000);
    c = rd(pr, edge - 1500, 2000);
    d = rd(pr, good, sizeof good);
    printf("t: pipe buffers, two writes merged: %s %s, %s, then %s\n", ans(a), ans(b), ans(c),
           ans(d));
    /* the empty buffer a faulted write leaves, and the write merged into it */
    fresh_pipe();
    a = wr(pw, sent, 3000);
    b = rd(pr, good, 2500);
    c = wr(pw, edge - 100, 1200);
    d = wr(pw, sent, 1000);
    e = rd(pr, edge - 700, 1500);
    f = rd(pr, good, sizeof good);
    printf("t: pipe buffers, a faulted write's empty page: %s %s %s %s, %s, then %s\n", ans(a),
           ans(b), ans(c), ans(d), ans(e), ans(f));
    /* poll after a faulted write to an empty pipe, and after a read */
    fresh_pipe();
    a = wr(pw, edge, 16);
    struct pollfd q = { pr, POLLIN, 0 };
    b = sc(poll(&q, 1, 0));
    int first = q.revents;
    c = rd(pr, good, 64);
    q.revents = 0;
    d = sc(poll(&q, 1, 0));
    printf("t: pipe buffers, poll after a faulted write: %s, poll %s %#x, read %s, poll %s %#x\n",
           ans(a), ans(b), first, ans(c), ans(d), q.revents);
    /* a blocking read answers with what it found: 256, the next 256 a
     * second later */
    fresh_pipe();
    fcntl(pr, F_SETFL, 0);
    pid_t child = fork();
    if (child == 0) {
        wr(pw, sent, 256);
        struct timespec t = { 1, 0 };
        nanosleep(&t, NULL);
        wr(pw, sent + 256, 256);
        _exit(0);
    }
    a = rd(pr, good, 512);
    waitpid(child, NULL, 0);
    fcntl(pr, F_SETFL, O_NONBLOCK);
    b = rd(pr, good, 512);
    printf("t: pipe buffers, a blocking read of 512 while 256 wait: %s, then %s\n", ans(a), ans(b));
}

static void pipe_writes(void)
{
    long r, left;
    fresh_pipe();
    r = wr(pw, edge, 16);
    printf("t: pipe write unmapped %s, then %s\n", ans(r), next(pr, 64));
    fresh_pipe();
    r = wr(pw, ro, 16);
    printf("t: pipe write read-only %s, then %s\n", ans(r), next(pr, 64));
    fresh_pipe();
    memcpy(edge - 8, "ABCDEFGH", 8);
    r = wr(pw, edge - 8, 16);
    printf("t: pipe write across the edge by 8 %s, then %s\n", ans(r), next(pr, 64));
    fresh_pipe();
    fill(base, 2 * PG, 0);
    r = wr(pw, base + PG, 8192);
    left = rd(pr, good, sizeof good);
    printf("t: pipe write 8192 a page below the edge %s, then %s (pattern %ld)\n", ans(r),
           ans(left), left > 0 ? pattern_run(good, left, PG) : 0);
    fresh_pipe();
    r = wr(pw, edge - 1024, PG);
    left = rd(pr, good, sizeof good);
    printf("t: pipe write 4096 1024 below the edge %s, then %s\n", ans(r), ans(left));
    fresh_pipe();
    r = wr(pw, edge - 300, PG);
    left = rd(pr, good, sizeof good);
    printf("t: pipe write 4096 300 below the edge %s, then %s\n", ans(r), ans(left));
    /* past PIPE_BUF: not atomic */
    fresh_pipe();
    r = wr(pw, edge - 2048, 6144);
    left = rd(pr, good, sizeof good);
    printf("t: pipe write 6144 2048 below the edge %s, then %s\n", ans(r), ans(left));
    fresh_pipe();
    r = wr(pw, edge - 4096 - 300, 6144);
    left = rd(pr, good, sizeof good);
    printf("t: pipe write 6144 4396 below the edge %s, then %s\n", ans(r), ans(left));
    /* writev: a good first vector, a bad second */
    fresh_pipe();
    memcpy(base, "abcdefgh", 8);
    struct iovec v[2] = { { base, 8 }, { edge, 8 } };
    r = sc(syscall(SYS_writev, pw, v, 2));
    printf("n: pipe writev good then unmapped %s, then %s\n", ans(r), next(pr, 64));
    /* a write after a failed one: what the ring kept */
    fresh_pipe();
    wr(pw, edge, 16);
    r = wr(pw, "xy", 2);
    printf("t: pipe write after a failed write %s, then %s\n", ans(r), next(pr, 64));
}

/* After the write end is closed: the end of file, a bad buffer. */
static void pipe_eof(void)
{
    fresh_pipe();
    close(pw);
    long r = rd(pr, edge, 16);
    printf("t: pipe read unmapped at end of file %s\n", ans(r));
    close(pr);
}

/* ---- a socket pair -------------------------------------------------- */
/* n2f's AF_UNIX pairs (they reuse the pipe's program): the pipe's
 * cases again on socketpair(AF_UNIX, SOCK_STREAM) when it lands. */

/* ---- the terminal --------------------------------------------------- */

/* The harness types five lines once "t: ready" is out; wait until
 * all have arrived (a second at most). */
static void wait_typed(int want)
{
    int q = 0;
    for (int i = 0; i < 200 && (ioctl(0, FIONREAD, &q) != 0 || q < want); i++)
        usleep(10000);
}

static void tty_reads(struct termios *tio)
{
    long r;
    wait_typed(43);
    r = rd(0, edge, 16);
    printf("t: tty canonical read unmapped %s, then %s\n", ans(r), next(0, 64));
    r = rd(0, ro, 16);
    printf("t: tty canonical read read-only %s, then %s\n", ans(r), next(0, 64));
    r = rd(0, edge - 2, 16);
    printf("t: tty canonical read across the edge by 2 %s '%.2s', then %s\n", ans(r), edge - 2,
           next(0, 64));
    struct termios raw = *tio;
    raw.c_lflag &= ~(ICANON | ECHO);
    raw.c_cc[VMIN] = 0;
    raw.c_cc[VTIME] = 0;
    tcsetattr(0, TCSANOW, &raw);
    r = rd(0, edge, 4);
    printf("t: tty raw read unmapped %s, then %s\n", ans(r), next(0, 4));
    r = rd(0, edge - 2, 4);
    printf("t: tty raw read across the edge by 2 %s '%.2s', then %s\n", ans(r), edge - 2,
           next(0, 64));
    r = rd(0, edge, 4);
    printf("t: tty raw read unmapped empty %s\n", ans(r));
    tcsetattr(0, TCSANOW, tio);
}

/* ---- an eventfd ---------------------------------------------------- */

static void eventfd_cases(void)
{
    int e = (int)syscall(SYS_eventfd2, 0, 04000 /* EFD_NONBLOCK */);
    uint64_t v = 5, got = 0;
    long r;
    long w = wr(e, &v, 8);
    r = rd(e, edge, 8);
    long r2 = rd(e, &got, 8);
    printf("t: eventfd write %s, read unmapped %s, then %s %lu\n", ans(w), ans(r), ans(r2),
           r2 == 8 ? got : 0);
    wr(e, &v, 8);
    r = rd(e, edge - 4, 8);
    got = 0;
    r2 = rd(e, &got, 8);
    printf("t: eventfd read across the edge by 4 %s, then %s %lu\n", ans(r), ans(r2),
           r2 == 8 ? got : 0);
    r = rd(e, edge, 8);
    printf("t: eventfd read unmapped empty %s\n", ans(r));
    r = wr(e, edge, 8);
    got = 0;
    r2 = rd(e, &got, 8);
    printf("t: eventfd write unmapped %s, then %s %lu\n", ans(r), ans(r2), r2 == 8 ? got : 0);
    close(e);
}

/* ---- /dev/zero and /dev/null --------------------------------------- */

static void dev_cases(void)
{
    int z = open("/dev/zero", O_RDWR);
    memset(base, 'x', 2 * PG);
    long r = rd(z, edge, 16);
    long r2 = rd(z, edge - 8, 16);
    int zeroed = edge[-8] == 0 && edge[-1] == 0;
    long r3 = rd(z, edge - 300, 4096);
    printf("t: zero read unmapped %s, across the edge by 8 %s (zeroed %d), by 300 %s\n", ans(r),
           ans(r2), zeroed, ans(r3));
    r = wr(z, edge, 16);
    printf("n: zero write unmapped %s\n", ans(r));
    close(z);
    int n = open("/dev/null", O_RDWR);
    r = rd(n, edge, 16);
    r2 = wr(n, edge, 16);
    printf("t: null read unmapped %s\n", ans(r));
    printf("n: null write unmapped %s\n", ans(r2));
    close(n);
}

/* ---- a regular file ------------------------------------------------- */

static void file_cases(void)
{
    int f = open("/bin/t_rdfault", O_RDONLY);
    long r = rd(f, edge, 16);
    long pos = lseek(f, 0, SEEK_CUR);
    printf("t: file read unmapped %s, position %ld\n", ans(r), pos);
    r = rd(f, ro, 16);
    pos = lseek(f, 0, SEEK_CUR);
    printf("t: file read read-only %s, position %ld\n", ans(r), pos);
    r = rd(f, edge - 8, 16);
    pos = lseek(f, 0, SEEK_CUR);
    printf("t: file read across the edge by 8 %s, position %ld\n", ans(r), pos);
    r = rd(f, edge - 300, 4096);
    pos = lseek(f, 0, SEEK_CUR);
    printf("t: file read 4096 300 below the edge %s, position %ld\n", ans(r), pos);
    struct iovec v[2] = { { base, 8 }, { edge, 8 } };
    r = sc(syscall(SYS_readv, f, v, 2));
    pos = lseek(f, 0, SEEK_CUR);
    printf("t: file readv good then unmapped %s, position %ld\n", ans(r), pos);
    lseek(f, 0, SEEK_END);
    r = rd(f, edge, 16);
    printf("t: file read unmapped at end of file %s\n", ans(r));
    close(f);
}

int main(void)
{
    /* the edge is unmapped last, so no later mapping fills its hole */
    ro = mmap(NULL, PG, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    fresh = mmap(NULL, PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    base = mmap(NULL, 3 * PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    edge = base + 2 * PG;
    munmap(edge, PG);
    memset(base, 0, 2 * PG);

    struct termios tio;
    tcgetattr(0, &tio);
    struct termios quiet = tio;
    quiet.c_lflag &= ~ECHO;
    tcsetattr(0, TCSANOW, &quiet);
    printf("t: ready\n");
    fflush(stdout);
    /* the results are held until the typed lines are read, as
     * user/t_tty.c holds them */
    static char held[16384];
    setvbuf(stdout, held, _IOFBF, sizeof held);
    printf("\n");
    tty_reads(&quiet);

    pipe_reads();
    pipe_keeps();
    pipe_buffers();
    pipe_writes();
    pipe_eof();
    eventfd_cases();
    dev_cases();
    file_cases();
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
