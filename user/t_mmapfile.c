/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Private file pages. Only fault an absent page after a shrink.
 * Resident private copies need reverse mappings for revocation. */
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/uio.h>
#include <sys/utsname.h>
#include <unistd.h>

#define P 4096
#define RW (PROT_READ | PROT_WRITE)
static volatile char *where;

static void fault(int sig, siginfo_t *si, void *ctx)
{
    (void)ctx;
    _exit(si->si_addr == where ? sig * 10 + si->si_code : 1);
}

static int status(pid_t pid)
{
    int s;
    return pid > 0 && waitpid(pid, &s, 0) == pid && WIFEXITED(s) ? WEXITSTATUS(s) : -1;
}

static int probe(char *p, int wr)
{
    pid_t pid = fork();
    if (!pid) {
        struct sigaction sa = { .sa_sigaction = fault, .sa_flags = SA_SIGINFO };
        sigaction(SIGSEGV, &sa, NULL);
        sigaction(SIGBUS, &sa, NULL);
        where = p;
        if (wr)
            *where = 1;
        else
            (void)*where;
        _exit(0);
    }
    return status(pid);
}

static int bad(int fd, long len, long prot, long flags, long off)
{
    long r = syscall(SYS_mmap, 0L, len, prot, flags, (long)fd, off);
    if (r == -1)
        return errno;
    munmap((void *)r, len);
    return 0;
}

static void buffers(int fd, char *p)
{
    char c = 0;
    int q[2];
    pipe2(q, O_NONBLOCK);
    madvise(p, P, MADV_DONTNEED);
    lseek(fd, P, SEEK_SET);
    printf("t: self read %zd ", read(fd, p, 1));
    printf("%c\n", *p);
    madvise(p, P, MADV_DONTNEED);
    printf("t: self write %zd\n", write(fd, p, 1));
    madvise(p, P, MADV_DONTNEED);
    printf("t: self pread %zd ", pread(fd, p, 1, P));
    printf("%c\n", *p);
    madvise(p, P, MADV_DONTNEED);
    printf("t: self pwrite %zd\n", pwrite(fd, p, 1, P + 2));
    madvise(p, P, MADV_DONTNEED);
    ssize_t w = write(q[1], p, 1);
    read(q[0], &c, 1);
    write(q[1], "X", 1);
    madvise(p, P, MADV_DONTNEED);
    ssize_t r = read(q[0], p, 1);
    printf("t: pipe %zd %c %zd %c\n", w, c, r, *p);
    close(q[0]);
    close(q[1]);
    /* Do not replay the first vector on a miss in the next. */
    struct iovec vec[] = {{ &c, 1 }, { p + 4 * P, 1 }};
    lseek(fd, 0, SEEK_SET);
    ssize_t kept = readv(fd, vec, 2);
    printf("t: short vector %zd position %ld\n", kept, (long)lseek(fd, 0, SEEK_CUR));
    int d = open("/tmp", O_DIRECTORY | O_RDONLY);
    madvise(p, P, MADV_DONTNEED);
    long miss = syscall(SYS_getdents64, (long)d, p + 4 * P, (long)P);
    printf("t: directory miss %ld position %ld\n", miss, (long)lseek(d, 0, SEEK_CUR));
    printf("t: directory %d\n", syscall(SYS_getdents64, (long)d, p, (long)P) > 0);
    close(d);
}

/* Kernel policy checks run in children. Linux has a different
 * map limit and charges sparse tmpfs faults to its cache. */
static int limits(int fd)
{
    pid_t pid = fork();
    if (!pid) {
        int n = 0;
        for (; n <= 65536; n++) {
            if (mmap(NULL, P, PROT_NONE, MAP_PRIVATE, fd, 0) == MAP_FAILED)
                break;  /* same offset keeps adjacent records distinct */
        }
        _exit(n > 65500 && n <= 65536 && errno == ENOMEM);
    }
    if (status(pid) != 1 || ftruncate(fd, 256L << 20))
        return 0;
    pid = fork();
    if (!pid) {
        volatile char *q = mmap(NULL, 256L << 20, PROT_READ, MAP_PRIVATE, fd, 0);
        if (q != MAP_FAILED)
            for (long i = 0; i < (256L << 20); i += P)
                (void)q[i];
        _exit(1);
    }
    int s;
    return pid > 0 && waitpid(pid, &s, 0) == pid && WIFSIGNALED(s) && WTERMSIG(s) == SIGKILL;
}

int main(void)
{
    struct utsname u;
    uname(&u);
    int ours = !strcmp(u.sysname, "Punix");
    int ro = open("/bin/hello", O_RDONLY);
    char *a = mmap(NULL, P, RW, MAP_PRIVATE, ro, 0);
    close(ro);
    printf("t: archive %d\n", a != MAP_FAILED && !memcmp(a, "\177ELF", 4));
    if (a != MAP_FAILED) {
        *a = 'z';
        madvise(a, P, MADV_DONTNEED);
        printf("t: archive reset %d\n", *a == 127);
        munmap(a, P);
    }
    int fd = open("/tmp/private", O_CREAT | O_RDWR, 0600);
    int wo = open("/tmp/private", O_WRONLY);
    int path = open("/tmp/private", O_PATH);
    int dir = open("/tmp", O_RDONLY);
    printf("t: fd errors %d %d %d %d\n", bad(-1, P, 1, 2, 0), bad(path, P, 1, 2, 0),
           bad(wo, P, 1, 2, 0), bad(dir, P, 1, 2, 0));
    printf("t: invalid %d %d %d %d %d\n", bad(fd, 0, 1, 2, 0), bad(fd, P, 1, 2, 1),
           bad(fd, P, 1, 0, 0), bad(-1, 0, 1, 2, 0), bad(-1, P, 1, 2, 1));
    int wx = bad(fd, P, 6, 2, 0), shared = bad(fd, P, 1, 1, 0);
    printf("d: W+X %d shared %d\n", wx, shared);
    printf("t: mapping policy %d\n", ours ? (wx == EPERM && shared == ENODEV) : (!wx && !shared));
    printf("t: offset bounds %d %d\n", bad(fd, P, 1, 2, -P), bad(fd, P, 1, 2, INT64_MIN));
    close(wo);
    close(path);
    close(dir);
    pwrite(fd, "A", 1, 0);
    pwrite(fd, "B", 1, P);
    pwrite(fd, "Z", 1, 3 * P);
    char *p = mmap(NULL, 5 * P, RW, MAP_PRIVATE, fd, 0);
    printf("t: mapped %d\n", p != MAP_FAILED);
    if (p == MAP_FAILED)
        goto done;
    printf("t: tail %c %d hole %d bus %d\n", p[3 * P], p[4 * P - 1], p[2 * P], probe(p + 4 * P+23, 0));
    *p = 'C';
    char c;
    pread(fd, &c, 1, 0);
    printf("t: backing %c\n", c);
    pid_t pid = fork();
    if (!pid) {
        int ok = *p == 'C' && p[P] == 'B';
        *p = 'D';
        p[P] = 'E';
        _exit(ok);
    }
    int child = status(pid);
    printf("t: fork %d %c %c\n", child, *p, p[P]);
    mprotect(p, 2 * P, PROT_NONE);
    printf("t: none %d\n", probe(p, 0));
    mprotect(p, 2 * P, PROT_READ);
    printf("t: kept %c denied %d\n", *p, probe(p, 1));
    pid = fork();
    if (!pid) {
        if (mprotect(p, P, PROT_WRITE))
            _exit(0);
        *p = 'X';
        _exit(*p == 'X');
    }
    child = status(pid);
    printf("t: widen after fork %d %c\n", child, *p);
    mprotect(p, 2 * P, RW);
    pwrite(fd, "Y", 1, 0);
    madvise(p, P, MADV_DONTNEED);
    printf("t: refetch %c\n", *p);
    buffers(fd, p);
    munmap(p + P, P);
    printf("t: hole %d protect %d\n", probe(p + P, 0), mprotect(p, 2 * P, RW));
    char *x = mmap(p + 2 * P, P, PROT_NONE, MAP_FIXED | MAP_PRIVATE, fd, P);
    printf("t: replace %d none %d\n", x == p + 2 * P, probe(x, 0));
    mprotect(x, P, PROT_READ);
    printf("t: offset %c\n", *x);
    madvise(p + 3 * P, P, MADV_DONTNEED);
    ftruncate(fd, 2 * P);
    printf("t: shrink %d\n", probe(p + 3 * P, 0));
    lseek(fd, 0, SEEK_SET);
    printf("t: copy past EOF %zd ", read(fd, p + 3 * P, 1));
    printf("%d\n", errno);
    munmap(p, 5 * P);
    pwrite(fd, "\xb8\x2a\0\0\0\xc3", 6, 0);
    x = mmap(NULL, P, PROT_EXEC | PROT_READ, MAP_PRIVATE, fd, 0);
    printf("t: cap and frame exhaustion %d\n", !ours || limits(fd));
    unlink("/tmp/private");
    close(fd);
    printf("t: exec after unlink %d\n", x == MAP_FAILED ? -1 : ((int (*)(void))x)());
    munmap(x, P);
done:
    puts("t: done");
    fflush(stdout);
    for (;;)
        pause();
}
