/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The tmpfs stress (PLAN.md, w2b; doc/tmpfs-survey.md): four threads
 * make, write, read, look up and unlink files drawn from the same
 * eight names in /tmp, so every operation races the others on one
 * directory and on the files' pages. Hosted C against musl 1.2.5,
 * run as init: the boot test's case, not in test/diff's list (its
 * lines are the same on the reference kernel, where it was written).
 *
 * A round picks a name and one of: create and write (O_CREAT, one
 * time in four with O_EXCL, one in four with O_TRUNC; one to four
 * pages, each page one write of one byte value, the worker's own),
 * read (every page to the end), stat, a page appended (O_APPEND,
 * to a file of less than two pages), unlink, and write then unlink
 * then read back through the descriptor. Only
 * the errors a race allows are taken: EEXIST from O_EXCL, ENOENT
 * from an open with no O_CREAT, a stat or an unlink of a name
 * another worker removed. Any other errno fails, and so does a
 * page read back that no writer wrote: a page is good when every
 * byte of it is one worker's value, or zero (a hole left when
 * another worker's O_TRUNC came between two of a writer's pages).
 * A byte that is no worker's fails on either kernel. A page of two
 * workers' values mixed fails on this kernel, whose read and write
 * of a file each hold its lock; the reference kernel's read takes
 * no lock a write holds, so there it is counted and not failed.
 *
 * Then (PLAN.md, w2f) four workers race links on six names and one
 * file: a hard link of the file or of one of the names to another
 * name, a symbolic link to the file, an unlink, a stat through a
 * name, the file unlinked and made again; EEXIST and ENOENT are what
 * a race allows, and a stat's answer is the file or a link to it.
 *
 * At the end every name is unlinked (ENOENT allowed) and the lines
 * are: "t: stress names 0", the entries left in /tmp; "t: stress
 * nodes back", the free nodes statfs reports (f_ffree: nr_inodes'
 * count, a node each and a name more for each hard link) as they
 * were before the workers started, else "t: stress nodes lost N";
 * "t: stress
 * frames back" when this kernel's count of free frames (/dev/null's
 * MEM_GETFRAMES, files/mem.h) is within TOLERANCE of the count
 * before the workers started, else "t: stress frames lost N" (the
 * reference kernel has no count, ENOTTY: "back"); "t: stress tmpfs
 * frames 0", the frames a tmpfs owns by the same census, exactly
 * none; "t: stress done".
 * A failure prints "t: stress FAIL ..." first, the first eight.
 * The count before is taken after four idle threads have lived at
 * once and been joined, so the kernel's thread cache, which keeps
 * its units, has the four the workers will use. It ends by
 * sleeping. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define WORKERS 4
#define NAMES 8
#define ROUNDS 600
#define PG 4096
#define MAXPAGES 4
#define TOLERANCE 32
#define TMPFS_MAGIC 0x01021994l

static const char *const name[NAMES] = {
    "/tmp/s0", "/tmp/s1", "/tmp/s2", "/tmp/s3", "/tmp/s4", "/tmp/s5", "/tmp/s6", "/tmp/s7",
};
/* The workers' byte values. */
static const unsigned char value[WORKERS] = { 'A', 'B', 'C', 'D' };

static int fails, torn;                 /* counted by the builtins: -nostdinc has no stdatomic.h */
static int here;                        /* this kernel: it has the frames' count */
static pthread_barrier_t gate;

static void fail(int w, const char *what, const char *path, int e)
{
    if (__atomic_fetch_add(&fails, 1, __ATOMIC_SEQ_CST) < 8)
        printf("t: stress FAIL worker %d %s %s errno %d\n", w, what, path, e);
}

/* 1 a good page (or part of one), 0 two workers' values mixed, -1 a
 * byte no worker wrote. */
static int page_ok(const unsigned char *p, long n)
{
    int mixed = 0;
    for (long i = 0; i < n; i++) {
        int known = p[i] == 0;
        for (int k = 0; k < WORKERS; k++)
            known |= p[i] == value[k];
        if (!known)
            return -1;
        mixed |= p[i] != p[0];
    }
    return !mixed;
}

/* The descriptor's file read from the start to its end, a page a
 * read, each judged. */
static void read_all(int w, int fd, const char *path)
{
    unsigned char buf[PG];
    if (lseek(fd, 0, SEEK_SET) != 0) {
        fail(w, "lseek", path, errno);
        return;
    }
    for (int i = 0; i < 4 * MAXPAGES; i++) {
        long n = read(fd, buf, PG);
        if (n < 0) {
            fail(w, "read", path, errno);
            return;
        }
        if (n == 0)
            return;
        int ok = page_ok(buf, n);
        if (ok < 0)
            fail(w, "read a byte nobody wrote", path, 0);
        else if (ok == 0) {
            __atomic_fetch_add(&torn, 1, __ATOMIC_SEQ_CST);
            if (here)
                fail(w, "read a page of two writers", path, 0);
        }
    }
    fail(w, "read past any size written", path, 0);
}

/* pages pages of the worker's value, a write a page. */
static void write_pages(int w, int fd, const char *path, int pages)
{
    unsigned char buf[PG];
    memset(buf, value[w], PG);
    for (int i = 0; i < pages; i++) {
        long n = write(fd, buf, PG);
        if (n != PG) {
            fail(w, n < 0 ? "write" : "short write", path, n < 0 ? errno : 0);
            return;
        }
    }
}

static void *worker(void *arg)
{
    int w = (int)(long)arg;
    uint32_t x = 2463534242u + (uint32_t)w * 7919u;
    pthread_barrier_wait(&gate);
    for (int r = 0; r < ROUNDS; r++) {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        const char *path = name[x % NAMES];
        unsigned how = (x >> 8) % 16, pages = 1 + (x >> 16) % MAXPAGES;
        struct stat s;
        int fd;
        if (how < 6) {                              /* create and write, then read back */
            int flags = O_RDWR | O_CREAT | (how == 0 ? O_EXCL : 0) | (how == 1 ? O_TRUNC : 0);
            fd = open(path, flags, 0644);
            if (fd < 0) {
                if (!(how == 0 && errno == EEXIST))
                    fail(w, "open O_CREAT", path, errno);
                continue;
            }
            write_pages(w, fd, path, (int)pages);
            read_all(w, fd, path);
            if (fstat(fd, &s) != 0 || !S_ISREG(s.st_mode) || s.st_size % PG != 0 || s.st_size > 4 * MAXPAGES * PG || s.st_nlink > 1)
                fail(w, "fstat", path, errno);
            close(fd);
        } else if (how < 9) {                       /* read */
            fd = open(path, O_RDONLY);
            if (fd < 0) {
                if (errno != ENOENT)
                    fail(w, "open O_RDONLY", path, errno);
                continue;
            }
            read_all(w, fd, path);
            close(fd);
        } else if (how < 11) {                      /* look up */
            if (stat(path, &s) != 0) {
                if (errno != ENOENT)
                    fail(w, "stat", path, errno);
            } else if (!S_ISREG(s.st_mode) || s.st_size % PG != 0 || s.st_size > 4 * MAXPAGES * PG || s.st_nlink > 1)
                /* nlink 0 is a race's answer: unlinked between the walk and the attributes */
                fail(w, "stat's answer", path, 0);
        } else if (how < 12) {                      /* append a page */
            fd = open(path, O_WRONLY | O_APPEND);
            if (fd < 0) {
                if (errno != ENOENT)
                    fail(w, "open O_APPEND", path, errno);
                continue;
            }
            if (fstat(fd, &s) == 0 && s.st_size < MAXPAGES * PG / 2)
                write_pages(w, fd, path, 1);
            close(fd);
        } else if (how < 13) {                      /* write, unlink, read back while open */
            fd = open(path, O_RDWR | O_CREAT, 0644);
            if (fd < 0) {
                fail(w, "open O_CREAT", path, errno);
                continue;
            }
            write_pages(w, fd, path, (int)pages);
            if (unlink(path) != 0 && errno != ENOENT)
                fail(w, "unlink", path, errno);
            read_all(w, fd, path);
            if (fstat(fd, &s) != 0 || s.st_nlink > 1)
                fail(w, "fstat after unlink", path, errno);
            close(fd);
        } else {                                    /* unlink */
            if (unlink(path) != 0 && errno != ENOENT)
                fail(w, "unlink", path, errno);
        }
    }
    return NULL;
}

/* Links on six names and one file (w2f). */
static const char *const lname[6] = { "/tmp/l0", "/tmp/l1", "/tmp/l2", "/tmp/l3", "/tmp/l4", "/tmp/l5" };

static void *linkworker(void *arg)
{
    int w = (int)(long)arg;
    uint32_t x = 88172645u + (uint32_t)w * 104729u;
    pthread_barrier_wait(&gate);
    for (int r = 0; r < ROUNDS; r++) {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        const char *a = lname[x % 6], *b = lname[(x >> 4) % 6];
        unsigned how = (x >> 12) % 8;
        struct stat s;
        if (how < 2) {                              /* a hard link of the file, or of a name */
            const char *from = how == 0 ? "/tmp/lsrc" : a;
            if (syscall(SYS_link, from, b) != 0 && errno != EEXIST && errno != ENOENT)
                fail(w, "link", b, errno);
        } else if (how < 3) {                       /* a symbolic link to the file */
            if (syscall(SYS_symlink, "lsrc", b) != 0 && errno != EEXIST)
                fail(w, "symlink", b, errno);
        } else if (how < 5) {
            if (unlink(b) != 0 && errno != ENOENT)
                fail(w, "unlink", b, errno);
        } else if (how < 7) {                       /* through a name: the file, a link to it, or none */
            if (stat(a, &s) != 0) {
                if (errno != ENOENT)
                    fail(w, "stat", a, errno);
            } else if (!S_ISREG(s.st_mode))
                fail(w, "stat's answer", a, 0);
            if (lstat(a, &s) == 0 && !S_ISREG(s.st_mode) && !S_ISLNK(s.st_mode))
                fail(w, "lstat's answer", a, 0);
        } else {                                    /* the file's own name gone and made again */
            if (unlink("/tmp/lsrc") != 0 && errno != ENOENT)
                fail(w, "unlink", "/tmp/lsrc", errno);
            int fd = open("/tmp/lsrc", O_RDWR | O_CREAT, 0644);
            if (fd < 0)
                fail(w, "open O_CREAT", "/tmp/lsrc", errno);
            else
                close(fd);
        }
    }
    return NULL;
}

/* The free nodes statfs reports of /tmp, -1 for none. */
static long free_nodes(void)
{
    struct statfs f;
    return statfs("/tmp", &f) == 0 ? (long)f.f_ffree : -1;
}

static void *idle(void *arg)
{
    (void)arg;
    pthread_barrier_wait(&gate);
    return NULL;
}

/* Race a directory's removal against insertion through an open dirfd.
 * A held old directory must reject new names after its removal, even
 * while another worker creates a new directory at the same path. */
static void *dirworker(void *arg)
{
    int w = (int)(long)arg;
    char child[16];
    snprintf(child, sizeof child, "worker%d", w);
    pthread_barrier_wait(&gate);
    for (int i = 0; i < 200; i++) {
        if (mkdir("/tmp/race", 0700) != 0 && errno != EEXIST)
            fail(w, "mkdir", "/tmp/race", errno);
        int d = open("/tmp/race", O_RDONLY | O_DIRECTORY);
        if (d < 0) {
            if (errno != ENOENT)
                fail(w, "open directory", "/tmp/race", errno);
            continue;
        }
        int fd = openat(d, child, O_CREAT | O_RDWR | O_EXCL, 0600);
        if (fd < 0) {
            if (errno != ENOENT)
                fail(w, "create in directory", child, errno);
        } else {
            write_pages(w, fd, child, 1);
            if (unlinkat(d, child, 0) != 0)
                fail(w, "unlink in directory", child, errno);
            read_all(w, fd, child);
            close(fd);
        }
        if (rmdir("/tmp/race") != 0 && errno != ENOENT && errno != ENOTEMPTY)
            fail(w, "rmdir", "/tmp/race", errno);
        struct stat s;
        if (fstatat(d, "..", &s, 0) != 0 || !S_ISDIR(s.st_mode))
            fail(w, "held directory parent", "..", errno);
        close(d);
    }
    return NULL;
}

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: this kernel's count of its frames */
#define MEM_FRAMES_WORDS 19
/* This kernel's free frames at a quiet moment, or -1 on the
 * reference kernel (ENOTTY). Free means free: frame_nfree with the
 * frames the boot exercise's threads hold for an instant given back
 * (user/t_frames.c). Quiet: past the reaper's period, which frees
 * what an exited thread held, and two counts that agree, or the
 * eighth. */
static long free_frames(void)
{
    unsigned long w[MEM_FRAMES_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    long r = -1, before = -2;
    for (int i = 0; fd >= 0 && i < 8 && r != before; i++) {
        struct timespec ts = { 0, 300000000 };
        before = r;
        if (ioctl(fd, MEM_GETFRAMES, w) != 0) {
            r = -1;
            break;
        }
        r = (long)(w[0] + w[3]);
        if (r != before)
            nanosleep(&ts, NULL);
    }
    if (fd >= 0)
        close(fd);
    return r;
}

struct ent {                            /* getdents64's record */
    uint64_t d_ino;
    int64_t d_off;
    unsigned short d_reclen;
    unsigned char d_type;
    char d_name[];
};

/* How many names /tmp holds besides "." and "..". */
static int names_in_tmp(void)
{
    static char buf[4096];
    int fd = open("/tmp", O_RDONLY | O_DIRECTORY), c = 0;
    long n;
    if (fd < 0)
        return -1;
    while ((n = syscall(SYS_getdents64, fd, buf, sizeof buf)) > 0)
        for (long o = 0; o < n;) {
            struct ent *d = (struct ent *)(buf + o);
            if (strcmp(d->d_name, ".") != 0 && strcmp(d->d_name, "..") != 0)
                c++;
            o += d->d_reclen;
        }
    close(fd);
    return c;
}

/* Four threads of fn alive at once, all joined. */
static int four(void *(*fn)(void *))
{
    pthread_t t[WORKERS];
    int made = 0;
    pthread_barrier_init(&gate, NULL, WORKERS);
    for (long i = 0; i < WORKERS; i++)
        made += pthread_create(&t[i], NULL, fn, (void *)i) == 0;
    if (made != WORKERS)
        return -1;                      /* the others wait at the gate for good: said by the caller */
    for (int i = 0; i < WORKERS; i++)
        pthread_join(t[i], NULL);
    pthread_barrier_destroy(&gate);
    return 0;
}

/* The frames a tmpfs owns at this instant, bytes' and indexes' (the
 * census's words 14 and 15: memory_management/page_alloc/frame.h);
 * 0 where there is no census, the reference kernel. With every name
 * unlinked and every descriptor closed it is 0 exactly. */
static long tmpfs_frames(void)
{
    unsigned long w[MEM_FRAMES_WORDS];
    int fd = open("/dev/null", O_RDONLY);
    long r = 0;
    if (fd >= 0 && ioctl(fd, MEM_GETFRAMES, w) == 0)
        r = (long)(w[14] + w[15]);
    if (fd >= 0)
        close(fd);
    return r;
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    struct statfs sf;
    if (statfs("/tmp", &sf) == 0 && (long)sf.f_type != TMPFS_MAGIC)
        mount("tmpfs", "/tmp", "tmpfs", 0, 0);

    if (four(idle) != 0)
        printf("t: stress FAIL no threads\n");
    long before = free_frames();
    long nodes0 = free_nodes();
    here = before >= 0;
    if (four(worker) != 0)
        printf("t: stress FAIL no threads\n");
    for (int i = 0; i < NAMES; i++)
        if (unlink(name[i]) != 0 && errno != ENOENT)
            fail(-1, "last unlink", name[i], errno);
    if (four(dirworker) != 0)
        printf("t: stress FAIL no directory threads\n");
    if (rmdir("/tmp/race") != 0 && errno != ENOENT)
        fail(-1, "last rmdir", "/tmp/race", errno);
    {
        int fd = open("/tmp/lsrc", O_RDWR | O_CREAT, 0644);
        if (fd >= 0)
            close(fd);
    }
    if (four(linkworker) != 0)
        printf("t: stress FAIL no link threads\n");
    for (int i = 0; i < 6; i++)
        if (unlink(lname[i]) != 0 && errno != ENOENT)
            fail(-1, "last unlink", lname[i], errno);
    if (unlink("/tmp/lsrc") != 0 && errno != ENOENT)
        fail(-1, "last unlink", "/tmp/lsrc", errno);
    if (torn != 0)
        printf("m: stress pages of two writers %d\n", torn);
    if (fails != 0)
        printf("t: stress FAIL %d in all\n", fails);
    printf("t: stress names %d\n", names_in_tmp());
    long nodes1 = free_nodes();
    if (nodes1 == nodes0)
        printf("t: stress nodes back\n");
    else
        printf("t: stress nodes lost %ld\n", nodes0 - nodes1);
    long after = free_frames();
    if (!here || (after >= before - TOLERANCE && after <= before + TOLERANCE))
        printf("t: stress frames back\n");
    else
        printf("t: stress frames lost %ld\n", before - after);
    printf("t: stress tmpfs frames %ld\n", tmpfs_frames());
    printf("t: stress done\n");
    fflush(stdout);
    for (;;)
        pause();
}
