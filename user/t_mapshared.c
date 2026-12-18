/* Copyright 2026 Pebblebed Management Company, LLC. */
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#include "frame_words.h"

#define P 4096
#define RW (PROT_READ | PROT_WRITE)
#define DIR "/mnt/a"
#define PATH DIR "/shared"
#define WAIT 0L
#define WAKE 1L
#define REQUEUE 3L
#define CMP_REQUEUE 4L
#define PRIVATE 128L

static int status(int pid)
{
    int s;
    return pid > 0 && waitpid(pid, &s, 0) == pid && WIFEXITED(s) ? WEXITSTATUS(s) : -1;
}

static volatile char *address;
static void bus(int sig, siginfo_t *info, void *ctx)
{
    (void)ctx;
    _exit(sig == SIGBUS && info->si_addr == address && info->si_code == BUS_ADRERR);
}

static int probe(char *p, int store)
{
    int pid = fork();
    if (!pid) {
        struct sigaction sa = { .sa_sigaction = bus, .sa_flags = SA_SIGINFO };
        sigaction(SIGBUS, &sa, NULL);
        address = p;
        if (store)
            *address = 1;
        else
            (void)*address;
        _exit(0);
    }
    return status(pid);
}

static long fut(int *p, long op, long val, long n, int *q, long cmp)
{
    long r = syscall(SYS_futex, (long)p, op, val, n, (long)q, cmp);
    return r == -1 ? -errno : r;
}

static int until_one(int *p, long op, int *q)
{
    for (int i = 0; i < 5000; i++) {
        long r = fut(p, op, op == WAKE, 1L, q, 7L);
        if (r)
            return r == 1;
        usleep(1000);
    }
    return 0;
}

static int queues(int fd, char *a, char *b, long op)
{
    int *p = (int *)(a + P + 20), *q = (int *)(a + 2 * P + 36);
    *p = 7;
    int pid = fork();
    if (!pid) {
        char *x = mmap(NULL, 2 * P, RW, MAP_SHARED, fd, P);
        if (x == MAP_FAILED || x == a + P || x == b)
            _exit(0);
        munmap(a, 3 * P);
        munmap(b, 2 * P);
        struct timespec ts = { 6, 0 };
        _exit(fut((int *)(x + 20), WAIT, 7L, (long)&ts, NULL, 0L) == 0);
    }
    /* Counting with an alias as the destination establishes that
     * the child actually sleeps before all three negative tests. */
    int ready = until_one(p, REQUEUE, (int *)(b + 20));
    int ok = ready && !fut(p, WAKE | PRIVATE, 1, 0, NULL, 0) &&
        !fut(p + 1, WAKE, 1, 0, NULL, 0) &&
        fut(p, CMP_REQUEUE, 1, 1, q, 8) == -EAGAIN;
    int woke = op == WAKE ? until_one(p, WAKE, NULL) :
        (until_one(p, op, q) && !fut(p, WAKE, 1, 0, NULL, 0) &&
         until_one((int *)(b + P + 36), WAKE, NULL));
    int child = status(pid);
    return ok && woke && child == 1;
}

static int denied(int fd)
{
    char *p = mmap(NULL, P, RW, MAP_SHARED, fd, 0);
    if (p == MAP_FAILED)
        return errno;
    munmap(p, P);
    return 0;
}

static void rights(void)
{
    int ro = open("/bin/hello", O_RDONLY);
    char *p = mmap(NULL, P, PROT_READ, MAP_SHARED, ro, 0);
    int elf = p != MAP_FAILED && !memcmp(p, "\177ELF", 4);
    int no = mprotect(p, P, RW) == -1 && errno == EACCES;
    printf("t: archive %d %d %d\n", elf, no, denied(ro));
    munmap(p, P);
    close(ro);

    int fd = open(PATH, O_CREAT | O_RDWR, 0755);
    write(fd, "X", 1);
    p = mmap(NULL, P, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    int pid = fork();
    if (!pid) {
        execl(PATH, PATH, (char *)0);
        _exit(errno);
    }
    printf("t: retained writer %d\n", status(pid));
    munmap(p, P);
    ro = open(PATH, O_RDONLY);
    int remount = mount("tmpfs", DIR, "tmpfs", MS_REMOUNT | MS_RDONLY, NULL);
    int wr = open(PATH, O_RDWR);
    int err = errno;
    printf("t: read only %d %d %d\n", remount, wr == -1 && err == EROFS, denied(ro));
    close(ro);
    if (wr >= 0)
        close(wr);
    mount("tmpfs", DIR, "tmpfs", MS_REMOUNT, NULL);
    unlink(PATH);
}

/* A resident private copy in the parent, and a child fault and
 * protection split running concurrently with truncate. Publication
 * of the completion byte makes the second access unambiguously late. */
static int racing(int fd)
{
    int to[2], from[2];
    if (pipe(to) || pipe(from))
        return 0;
    char *a = mmap(NULL, 3 * P, RW, MAP_PRIVATE, fd, 0);
    if (a == MAP_FAILED)
        return 0;
    int ok = 1;
    for (int i = 0; i < 8 && ok; i++) {
        ftruncate(fd, P * 3);
        a[P] = 'p';
        int pid = fork();
        if (!pid) {
            char ack;
            struct sigaction sa = { .sa_sigaction = bus, .sa_flags = SA_SIGINFO };
            sigaction(SIGBUS, &sa, NULL);
            address = a + P;
            write(from[1], "!", 1);
            mprotect(a + P, P, PROT_READ);
            /* This copy can lose its source, never replay bytes. */
            int nullfd = open("/dev/null", O_WRONLY);
            write(nullfd, a + 2 * P, 1);
            if (read(to[0], &ack, 1) != 1)
                _exit(0);
            (void)*address;
            _exit(0);
        }
        char ack;
        if (pid < 0 || read(from[0], &ack, 1) != 1)
            return 0;
        ftruncate(fd, 17);
        write(to[1], "!", 1);
        ok = status(pid) == 1;
    }
    close(to[0]);
    close(to[1]);
    close(from[0]);
    close(from[1]);
    munmap(a, 3 * P);
    return ok;
}

static int ledgers(void)
{
    int dev = open("/dev/null", O_RDONLY);
    unsigned long before[FRAME_WORDS] = {0}, after[FRAME_WORDS] = {0};
    int ok = 1;
    /* The slab's frames are the whole kernel's: a pass in which the
     * kernel made a thread unit is taken again (frame_words.h). */
    for (int pass = 0; pass < FRAME_TRIES; pass++) {
        for (int i = 0; i < 96; i++) {
            int fd = open(PATH, O_CREAT | O_RDWR, 0600);
            unlink(PATH);
            if (ftruncate(fd, 3 * P))
                return 0;
            char *p = mmap(NULL, 3 * P, RW, MAP_SHARED, fd, 0);
            if (p == MAP_FAILED)
                return 0;
            p[P] = 1;
            mprotect(p + P, P, PROT_READ);
            ftruncate(fd, 0);
            close(fd);
            munmap(p, 3 * P);
            /* The first sample follows one whole round after the
             * sleep. Threads the kernel makes during the sleep
             * take slab objects, and the next round can then need
             * a frame more, which the slab keeps (frame_words.h).
             * That step is no leak. A leak rises on later rounds. */
            if (i == 15)
                usleep(100000);
            if (i == 16)
                frame_words(dev, before);
        }
        if (frame_words(dev, after))
            break;                      /* the reference kernel: no count */
        ok = !units_born(before, after) && !after[14] && !after[15] && after[2] <= before[2] &&
             after[4] <= before[4] && after[6] <= before[6];
        printf("d: slab %lu/%lu pt %lu/%lu user %lu/%lu tmp %lu/%lu units %lu/%lu\n",
               before[2], after[2], before[4], after[4], before[6], after[6], after[14], after[15],
               before[8], after[8]);
        if (!units_born(before, after))
            break;
    }
    close(dev);
    return ok;
}

/* Exercise tail stores through a writable translation. Linux can
 * preserve stores past i_size. Punix explicitly clears them on
 * growth, including when the extension comes from write. */
static void extension(int fd, char *p)
{
    ftruncate(fd, 49);
    p[120] = 'X';
    pwrite(fd, "!", 1, 128);
    int write_tail = p[120];
    ftruncate(fd, 49);
    p[120] = 'Y';
    ftruncate(fd, P);
    printf("d: mapped tail %d %d\n", write_tail, p[120]);
    unsigned long words[19];
    int nullfd = open("/dev/null", O_RDONLY);
    int ours = !ioctl(nullfd, 0x89f8, words);
    close(nullfd);
    printf("t: gap %d\n", !ours || (!write_tail && !p[120]));
}

/* Let a waiter survive the last unmap of its key in the parent.
 * A replacement at the same address must not wake it. */
static int replace(int fd)
{
    int *a = mmap(NULL, P, RW, MAP_SHARED, fd, 0);
    if (a == MAP_FAILED)
        return 0;
    *a = 7;
    int pid = fork();
    if (!pid) {
        struct timespec ts = { 6, 0 };
        _exit(fut(a, WAIT, 7, (long)&ts, NULL, 0) == 0);
    }
    int ready = until_one(a, REQUEUE, a);
    int file = open(DIR "/other", O_CREAT | O_RDWR, 0600);
    ftruncate(file, P);
    unlink(DIR "/other");
    int *new = mmap(a, P, RW, MAP_FIXED | MAP_SHARED, file, 0);
    close(file);
    int ok = ready && new == a && !fut(a, WAKE, 1, 0, NULL, 0);
    int *old = mmap(NULL, P, RW, MAP_SHARED, fd, 0);
    int woke = until_one(old, WAKE, NULL);
    int child = status(pid);
    munmap(a, P);
    munmap(old, P);
    return ok && woke && child == 1;
}

static void mappings(void)
{
    int fd = open(PATH, O_CREAT | O_RDWR, 0600);
    int other = open(PATH, O_RDWR);
    int ro = open(PATH, O_RDONLY);
    ftruncate(fd, 3 * P);
    char *a = mmap(NULL, 3 * P, RW, MAP_SHARED, fd, 0);
    char *b = mmap(NULL, 2 * P, RW, MAP_SHARED, other, P);
    char *priv = mmap(NULL, 3 * P, RW, MAP_PRIVATE, fd, 0);
    char *r = mmap(NULL, P, PROT_READ, MAP_SHARED, ro, P);
    if (a == MAP_FAILED || b == MAP_FAILED || priv == MAP_FAILED || r == MAP_FAILED) {
        puts("t: failed mapping");
        return;
    }
    printf("t: rights %d %d\n", denied(ro), mprotect(r, P, RW) < 0 && errno == EACCES);
    close(ro);
    char ch = 0;
    a[P] = 'A';
    pread(other, &ch, 1, P);
    priv[P] = 'C';
    pwrite(fd, "B", 1, P);
    printf("t: io %c %c %c %c\n", ch, *b, *r, priv[P]);
    *b = 'D';
    printf("t: private %c %c\n", priv[P], a[P]);
    mprotect(a + P, P, PROT_READ);
    mprotect(a + P, P, RW);
    int pid = fork();
    if (!pid) {
        a[P] = 'F';
        _exit(1);
    }
    int child = status(pid);
    printf("t: fork %d %c\n", child, *b);
    for (int i = 0; i < 3; i++)
        printf("t: futex %d %d\n", i, queues(other, a, b, i ? i + 2 : WAKE));
    printf("t: zero counts %ld\n", fut((int *)(b + 20), CMP_REQUEUE, 0, 0, (int *)(b + P), 8));
    printf("t: replacement %d\n", replace(fd));
    a[2 * P] = 'T';
    priv[2 * P] = 'Q';
    a[P + 512] = 'H';
    mprotect(b + P, P, PROT_NONE);
    ftruncate(other, P + 64);
    mprotect(b + P, P, RW);
    printf("t: revoked %d %d %d %d %c\n", probe(a + 2 * P + 9, 0),
           probe(b + P, 1), probe(priv + 2 * P, 0), b[512], priv[P]);
    ftruncate(fd, 3 * P);
    printf("t: regrow %d %d %d\n", b[512], b[P], priv[2 * P]);
    extension(fd, a);
    ftruncate(fd, 3 * P);
    char *fixed = mmap(a, P, RW, MAP_FIXED | MAP_SHARED, fd, P);
    *b = 'M';
    printf("t: fixed %d %c\n", fixed == a, a[0]);
    printf("t: split race %d\n", racing(fd));
    ftruncate(fd, 3 * P);
    unlink(PATH);
    close(fd);
    close(other);
    *a = 'U';
    printf("t: unlinked %c %c\n", *r, *b);
    munmap(a, 3 * P);
    munmap(b, 2 * P);
    munmap(priv, 3 * P);
    munmap(r, P);
}

int main(void)
{
    mount("tmpfs", DIR, "tmpfs", 0, "size=64k");
    rights();
    mappings();
    printf("t: ledger %d\n", ledgers());
    umount(DIR);
    mount("tmpfs", DIR, "tmpfs", 0, "size=4k");
    int fd = open(PATH, O_CREAT | O_RDWR, 0600);
    ftruncate(fd, 2 * P);
    char *p = mmap(NULL, 2 * P, RW, MAP_SHARED, fd, 0);
    if (p != MAP_FAILED) {
        p[0] = 1;
        printf("t: quota %d\n", probe(p + P + 8, 1));
        ftruncate(fd, 0);
        ftruncate(fd, 2 * P);
        p[P] = 9;
        printf("t: refund %d\n", p[P]);
        munmap(p, 2 * P);
    }
    close(fd);
    printf("t: released %d\n", umount(DIR));
    puts("t: done");
    fflush(stdout);
    for (;;)
        pause();
}
