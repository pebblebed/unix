/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md) of eventfd2
 * (PLAN.md, n1d). Hosted C against musl 1.2.5, run as init on the
 * reference kernel and on this one; it needs no typed input. The
 * descriptor is made by the system call itself (eventfd2, 290), so
 * no fallback of the library's hides a refusal. The counter: writes
 * add, a read takes the sum and zeroes it, a read of zero is EAGAIN
 * when the descriptor does not block and otherwise waits for a
 * write (another thread's, after a pause); the 8-byte rule on both
 * calls; the two values a write refuses (all ones: EINVAL; a sum
 * past all-ones-but-one: EAGAIN, or a wait for a read); the flags
 * (EFD_CLOEXEC, EFD_NONBLOCK, unknown bits); and what poll says of
 * it. EFD_SEMAPHORE is last: Linux's reads take one each and this
 * kernel refuses the flag, so its line says whether the kernel it
 * runs on (uname) answers as it documents; likewise a read or a
 * write of no bytes. One "t: " line per fact; each
 * line computes its facts before printing them. It ends by
 * sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <unistd.h>

#define EFD_SEMAPHORE_ 1
#define EFD_NONBLOCK_ 04000
#define EFD_CLOEXEC_ 02000000

static const char *en(int e)
{
    static char other[4][24];
    static int k;
    switch (e) {
    case 0: return "0";
    case EAGAIN: return "EAGAIN";
    case EINVAL: return "EINVAL";
    case EBADF: return "EBADF";
    case EFAULT: return "EFAULT";
    case ENOSYS: return "ENOSYS";
    case EINTR: return "EINTR";
    }
    k = (k + 1) % 4;
    snprintf(other[k], sizeof other[k], "errno %d", e);
    return other[k];
}

static int efd(unsigned initval, int flags)
{
    return (int)syscall(SYS_eventfd2, initval, flags);
}

/* A call's answer as text: the count, or the error's name. */
static const char *ans(long r)
{
    static char buf[4][24];
    static int k;
    if (r < 0)
        return en(errno);
    k = (k + 1) % 4;
    snprintf(buf[k], sizeof buf[k], "%ld", r);
    return buf[k];
}

static long put(int fd, uint64_t v)
{
    return write(fd, &v, sizeof v);
}

/* A read's answer and the value it brought. */
static const char *get(int fd)
{
    static char buf[4][48];
    static int k;
    uint64_t v = 0x5a5a5a5a5a5a5a5aull;
    long r = read(fd, &v, sizeof v);
    if (r < 0)
        return en(errno);
    k = (k + 1) % 4;
    snprintf(buf[k], sizeof buf[k], "%ld value 0x%llx", r, (unsigned long long)v);
    return buf[k];
}

/* poll's answer for one descriptor with a zero timeout. */
static const char *pl(int fd, short want)
{
    static char buf[4][32];
    static int k;
    struct pollfd p = { fd, want, 0 };
    int n = poll(&p, 1, 0);
    k = (k + 1) % 4;
    snprintf(buf[k], sizeof buf[k], "%d revents 0x%x", n, (unsigned)p.revents);
    return buf[k];
}

static int th_fd;

static void *write_later(void *arg)
{
    usleep(50000);
    return (void *)put(th_fd, (uint64_t)(long)arg);
}

static void *read_later(void *arg)
{
    (void)arg;
    uint64_t v = 0;
    usleep(50000);
    if (read(th_fd, &v, sizeof v) != 8)
        return (void *)-1L;
    return (void *)(long)(v == 0xfffffffffffffffeull);
}

int main(void)
{
    struct utsname u;
    setvbuf(stdout, NULL, _IOLBF, 0);
    uname(&u);
    int here = strcmp(u.sysname, "Punix") == 0;     /* running on this kernel */
    printf("t: hello from eventfd\n");

    /* the flags */
    int e = efd(0, 0);
    int fdfl = e < 0 ? -1 : fcntl(e, F_GETFD);
    int fl = e < 0 ? -1 : fcntl(e, F_GETFL);
    printf("t: efd flags 0: made %d, cloexec %d, nonblock %d, rdwr %d\n", e >= 0, fdfl & FD_CLOEXEC,
           (fl & O_NONBLOCK) != 0, (fl & O_ACCMODE) == O_RDWR);
    int c = efd(0, EFD_CLOEXEC_);
    fdfl = c < 0 ? -1 : fcntl(c, F_GETFD);
    fl = c < 0 ? -1 : fcntl(c, F_GETFL);
    printf("t: efd EFD_CLOEXEC: made %d, cloexec %d, nonblock %d\n", c >= 0, fdfl & FD_CLOEXEC,
           (fl & O_NONBLOCK) != 0);
    int n = efd(0, EFD_NONBLOCK_);
    fdfl = n < 0 ? -1 : fcntl(n, F_GETFD);
    fl = n < 0 ? -1 : fcntl(n, F_GETFL);
    printf("t: efd EFD_NONBLOCK: made %d, cloexec %d, nonblock %d\n", n >= 0, fdfl & FD_CLOEXEC,
           (fl & O_NONBLOCK) != 0);
    int b = efd(0, EFD_CLOEXEC_ | EFD_NONBLOCK_);
    fdfl = b < 0 ? -1 : fcntl(b, F_GETFD);
    fl = b < 0 ? -1 : fcntl(b, F_GETFL);
    printf("t: efd both flags: made %d, cloexec %d, nonblock %d\n", b >= 0, fdfl & FD_CLOEXEC,
           (fl & O_NONBLOCK) != 0);
    close(b);
    close(c);
    printf("t: efd flag 0x4: %s\n", ans(efd(0, 4)));
    printf("t: efd flag 0x2: %s\n", ans(efd(0, 2)));
    printf("t: efd flag O_APPEND: %s\n", ans(efd(0, O_APPEND)));
    printf("t: efd flags all ones: %s\n", ans(efd(0, -1)));

    /* the counter (n does not block) */
    printf("t: efd read of zero, nonblocking: %s\n", get(n));
    long w1 = put(n, 3), w2 = put(n, 4);
    printf("t: efd writes of 3 and 4: %s %s\n", ans(w1), ans(w2));
    printf("t: efd read after them: %s\n", get(n));
    printf("t: efd read again: %s\n", get(n));
    long w0 = put(n, 0);
    printf("t: efd write of 0: %s\n", ans(w0));
    printf("t: efd read after a write of 0: %s\n", get(n));
    int iv = efd(0x80000001u, EFD_NONBLOCK_);
    printf("t: efd initial value 0x80000001: read %s\n", get(iv));
    close(iv);

    /* the 8-byte rule */
    uint64_t two[2] = { 2, 0x1111 };
    put(n, 9);
    long r7 = read(n, two, 7);
    int r7e = errno;
    long r4 = read(n, two, 4);
    int r4e = errno;
    long r0 = read(n, two, 0);
    int r0e = errno;
    /* A read or a write of no bytes: EINVAL on Linux; 0 here, where
     * the file layer answers before the file is asked
     * (syscall/ABI.md). */
    printf("t: efd read of 7 bytes: %s, of 4: %s, of 0 as documented: %d\n", r7 < 0 ? en(r7e) : "read",
           r4 < 0 ? en(r4e) : "read", here ? r0 == 0 : (r0 < 0 && r0e == EINVAL));
    printf("t: efd counter after the short reads: %s\n", get(n));
    two[0] = 2;
    long w7 = write(n, two, 7);
    int w7e = errno;
    long w4 = write(n, two, 4);
    int w4e = errno;
    long wz = write(n, two, 0);
    int wze = errno;
    printf("t: efd write of 7 bytes: %s, of 4: %s, of 0 as documented: %d\n", w7 < 0 ? en(w7e) : "written",
           w4 < 0 ? en(w4e) : "written", here ? wz == 0 : (wz < 0 && wze == EINVAL));
    printf("t: efd counter after the short writes: %s\n", get(n));
    long w16 = write(n, two, 16);
    printf("t: efd write of 16 bytes: %s\n", ans(w16));
    printf("t: efd counter after the write of 16: %s\n", get(n));
    put(n, 0xb);
    two[0] = two[1] = 0x7777;
    long r16 = read(n, two, 16);
    printf("t: efd read of 16 bytes, counter 0xb: %s, first word 0x%llx, second word %s\n", ans(r16),
           (unsigned long long)two[0], two[1] == 0x7777 ? "untouched" : "written");
    printf("t: efd counter after the read of 16: %s\n", get(n));

    /* what a write refuses */
    long wm = put(n, 0xffffffffffffffffull);
    printf("t: efd write of all ones: %s\n", ans(wm));
    printf("t: efd counter after it: %s\n", get(n));
    long wbig = put(n, 0xfffffffffffffffeull);
    printf("t: efd write of all ones but one: %s\n", ans(wbig));
    printf("t: efd poll at the maximum: %s\n", pl(n, POLLIN | POLLOUT));
    long wover = put(n, 1);
    printf("t: efd write of 1 at the maximum: %s\n", ans(wover));
    printf("t: efd read at the maximum: %s\n", get(n));
    put(n, 0xfffffffffffffff0ull);
    long wfit = put(n, 0xe), wnot = put(n, 1);
    printf("t: efd write that just fits: %s, one more: %s\n", ans(wfit), ans(wnot));
    long wbig2 = put(n, 0xfffffffffffffffeull);
    printf("t: efd write of all ones but one onto a full counter: %s\n", ans(wbig2));
    printf("t: efd read of the full counter: %s\n", get(n));

    /* poll */
    printf("t: efd poll, counter zero: %s\n", pl(n, POLLIN | POLLOUT));
    printf("t: efd poll for POLLIN only, counter zero: %s\n", pl(n, POLLIN));
    put(n, 1);
    printf("t: efd poll, counter one: %s\n", pl(n, POLLIN | POLLOUT));
    printf("t: efd poll for POLLIN only, counter one: %s\n", pl(n, POLLIN));
    printf("t: efd poll for POLLOUT only, counter one: %s\n", pl(n, POLLOUT));
    printf("t: efd poll for nothing, counter one: %s\n", pl(n, 0));
    get(n);
    printf("t: efd poll after the read: %s\n", pl(n, POLLIN | POLLOUT));

    /* a poll that waits: another thread writes after a pause */
    pthread_t th;
    void *tr;
    th_fd = n;
    pthread_create(&th, NULL, write_later, (void *)6L);
    struct pollfd pf = { n, POLLIN, 0 };
    int pn = poll(&pf, 1, -1);
    unsigned prev = (unsigned)pf.revents;
    pthread_join(th, &tr);
    printf("t: efd poll woken by a thread's write: %d revents 0x%x, its write %ld\n", pn, prev, (long)tr);
    printf("t: efd read after that: %s\n", get(n));

    /* the blocking descriptor (e): a read of zero waits for a write */
    th_fd = e;
    pthread_create(&th, NULL, write_later, (void *)5L);
    const char *br = get(e);
    pthread_join(th, &tr);
    printf("t: efd blocking read woken by a thread's write: %s, its write %ld\n", br, (long)tr);
    /* and a write at the maximum waits for a read */
    put(e, 0xfffffffffffffffeull);
    pthread_create(&th, NULL, read_later, NULL);
    long bw = put(e, 2);
    pthread_join(th, &tr);
    printf("t: efd blocking write woken by a thread's read: %s, the reader saw the maximum %ld\n", ans(bw), (long)tr);
    fcntl(e, F_SETFL, O_RDWR | O_NONBLOCK);
    printf("t: efd counter after the blocked write: %s\n", get(e));
    printf("t: efd made nonblocking by F_SETFL, read of zero: %s\n", get(e));
    close(e);
    close(n);
    uint64_t v = 1;
    long wc = write(n, &v, 8);
    printf("t: efd write to the closed descriptor: %s\n", ans(wc));

    /* EFD_SEMAPHORE: Linux's reads take one each; this kernel
     * refuses the flag, EINVAL (syscall/ABI.md). One line, true on
     * each kernel when it answers as documented. */
    int s = efd(3, EFD_SEMAPHORE_ | EFD_NONBLOCK_);
    int se = errno;
    int sem_ok;
    if (here) {
        sem_ok = s < 0 && se == EINVAL;
    } else {
        sem_ok = s >= 0;
        for (int i = 0; sem_ok && i < 3; i++)
            sem_ok = strcmp(get(s), "8 value 0x1") == 0;
        sem_ok = sem_ok && strcmp(get(s), "EAGAIN") == 0;
        sem_ok = sem_ok && put(s, 2) == 8 && strcmp(get(s), "8 value 0x1") == 0
            && strcmp(get(s), "8 value 0x1") == 0 && strcmp(get(s), "EAGAIN") == 0;
    }
    if (s >= 0)
        close(s);
    printf("t: efd semaphore, as each kernel documents: %d\n", sem_ok);

    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
