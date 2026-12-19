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
 * "t: stress frames back" when this kernel's accounted frames
 * (/dev/null's MEM_GETFRAMES, files/mem.h, read quietly in m2's
 * sense: user/t_frames.c) hold every non-slab, non-unit tag exact
 * and move within the symbolic slab bound (SLAB_SLACK = SLAB_CLASSES
 * empty-frame slack + BUSY_SLAB_FRAMES for kthread_busy, plus the
 * slab share of any new thread units), else "t: stress frames not
 * quiet" or "t: stress frames lost N" (with an m: diagnostic line
 * naming the failing tag/bound; the reference kernel has no count,
 * ENOTTY: "back"); "t: stress tmpfs frames 0",
 * the frames a tmpfs owns by the same census, exactly none; "t:
 * stress done".
 * A failure prints "t: stress FAIL ..." first, the first eight.
 * The count before is taken after four idle threads have lived at
 * once and been joined, so the kernel's thread cache, which keeps
 * its units, has the four the workers will use; any additional units
 * made under load while zombies await the reaper are accounted for
 * by w[8] (fpu, one per unit) and w[16] (kstack_nfree). It ends by
 * sleeping. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include "warm_image.h"

#define WORKERS 4
#define NAMES 8
#define ROUNDS 600
#define PG 4096
#define MAXPAGES 4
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
#define QUIET_MAX_TRIES 50              /* user/t_frames.c: 300 ms + 50 * 100 ms */
/* Kernel constants copied here (user programs cannot include kernel
 * headers); verified at build time by tools/stressconst.py against
 * the kernel headers/sources and threads/thread_alloc_unit.c's
 * _Static_asserts on struct thread and struct turnstile. */
#define KSTACK_PAGES 4                  /* vm/kstack.h: KSTACK_SIZE / PAGE_SIZE */
#define THREAD_UNIT_FRAMES (KSTACK_PAGES + 2)  /* threads/thread.h: kstack + exec + fpu */
#define SLAB_CLASSES 8                  /* memory_management/slab_alloc/slab_prims.h: 16..2048 B */
#define THREAD_SLAB_BYTES 1024          /* sizeof(struct thread) in 1024-B class (thread_alloc_unit.c) */
#define TURNSTILE_SLAB_BYTES 128        /* sizeof(struct turnstile) in 128-B class (thread_alloc_unit.c) */
#define BUSY_THREADS 6                  /* arch/x86_64/boot/start.c: RQX_BUSY (kthread_busy A..F) */
#define BUSY_SLAB_BYTES 256             /* start.c: frame_round's kmalloc(200) -> 256-B class */
#define SENDER_SLAB_BYTES 512
#define SENDERS_PER_FRAME (PG / SENDER_SLAB_BYTES)
#define THREADS_PER_FRAME (PG / THREAD_SLAB_BYTES)
#define TURNSTILES_PER_FRAME (PG / TURNSTILE_SLAB_BYTES)
#define BUSY_PER_FRAME (PG / BUSY_SLAB_BYTES)
#define BUSY_SLAB_FRAMES ((BUSY_THREADS + BUSY_PER_FRAME - 1) / BUSY_PER_FRAME)
#define SLAB_SLACK (SLAB_CLASSES + BUSY_SLAB_FRAMES)

static const char *const tag_name[16] = {
    "free", "boot", "slab", "test", "pt", "kstack", "user", "exec",
    "fpu", "pipe", "stage", "fdt", "epoll/virtio", "zero", "tmpfs", "tmpfs_index",
};

struct count { unsigned long w[MEM_FRAMES_WORDS]; };

struct frame_fail {
    int kind;                           /* 0 none, 1 exact tag moved, 2 fpu shrank, 3 exec!=fpu, 4 kstack, 5 slab bound */
    int tag;
    long lost;
    long lo, hi;
    long new_units;
    unsigned long a1, a2, b1, b2;
};

static void nap_ms(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, NULL);
}

static unsigned long quiet_free(const struct count *c) { return c->w[0] + c->w[3]; }

/* Accounted free-plus-unit frames: free frames, passing test frames,
 * every permanent frame of a thread unit (kstack + exec + fpu =
 * THREAD_UNIT_FRAMES per fpu frame w[8]), and the cached kernel
 * stacks sitting in kstack_nfree (w[16], KSTACK_PAGES each). When a
 * new unit pops a cached stack, THREAD_UNIT_FRAMES * w[8] +
 * KSTACK_PAGES * w[16] rises by 2 (exec + fpu), matching the 2 free
 * frames taken; when kstack_nfree is 0 it rises by 6, matching the 6
 * free frames taken. Computing from w[8] and w[16] (and verifying
 * w[5] and w[7] against them) prevents a leaked standalone kstack or
 * exec frame from hiding in the sum. */
static unsigned long accounted_frames(const struct count *c)
{
    return quiet_free(c) + THREAD_UNIT_FRAMES * c->w[8] + KSTACK_PAGES * c->w[16];
}

/* The same frames held, by every owner and the stack cache; the
 * thread cache's count and the live threads move with the boot
 * exercise's spawner (user/t_frames.c). */
static int same(const struct count *a, const struct count *b)
{
    for (int i = 1; i <= 16; i++)
        if (i != 3 && a->w[i] != b->w[i])
            return 0;
    return quiet_free(a) == quiet_free(b);
}

/* m2's quiet wait (user/t_frames.c): 300 ms, then two reads 100 ms
 * apart agreeing on every word but 3, 17, 18. Returns tries (0..49)
 * on agreement, QUIET_MAX_TRIES if it never agreed, -1 on ENOTTY. */
static int quiet_count(struct count *c)
{
    struct count prev;
    int fd = open("/dev/null", O_RDONLY);
    if (fd < 0)
        return -1;
    nap_ms(300);
    if (ioctl(fd, MEM_GETFRAMES, prev.w) != 0) {
        close(fd);
        return -1;
    }
    for (int tries = 0; tries < QUIET_MAX_TRIES; tries++) {
        nap_ms(100);
        if (ioctl(fd, MEM_GETFRAMES, c->w) != 0) {
            close(fd);
            return -1;
        }
        if (same(&prev, c)) {
            close(fd);
            return tries;
        }
        prev = *c;
    }
    close(fd);
    return QUIET_MAX_TRIES;
}

/* Judge quiet census b against quiet baseline a.
 * 1. Every owner tag outside slab (2), test (3), and thread units
 *    (kstack 5, exec 7, fpu 8) must be unchanged.
 * 2. Thread-unit invariants: units never shrink (b.w[8] >= a.w[8]),
 *    exec == fpu (w[7] == w[8]), and kstack == KSTACK_PAGES * (fpu +
 *    kstack_nfree) (w[5] == 4 * (w[8] + w[16])) on both samples.
 *    Basis: threads/INVARIANTS.md ("A unit is never given back",
 *    KSTACK_PAGES + 2 frames per unit), threads/thread_alloc_unit.c
 *    (thread_unit_new allocates 1 kstack + 1 exec + 1 fpu), and
 *    vm/INVARIANTS.md ("Kernel stacks", vm/kstack.c). The exact
 *    frame-table sum equalities are read from those files (no other
 *    caller holds kstack or exec frames while t_tmpstress runs, as it
 *    never execs) and observed in 240 of 240 measured rounds, not
 *    proved as Lean theorems.
 * 3. Accounted delta lost = accounted(a) - accounted(b) must lie in
 *    [-SLAB_SLACK, SLAB_SLACK + unit_slab], where SLAB_SLACK =
 *    SLAB_CLASSES + BUSY_SLAB_FRAMES (8 + 1 = 9) and unit_slab =
 *    ceil(k / THREADS_PER_FRAME) + ceil(k / TURNSTILES_PER_FRAME)
 *    + ceil(k / SENDERS_PER_FRAME) for
 *    k = b.w[8] - a.w[8] new thread units.
 *    Premise (argued, not proved): PEB-1160 (user/t_storm.c) showed
 *    the slab's frame count is not a function of its live object
 *    count in general (a frame stays while any old object sits in it).
 *    "At most one empty frame per class" (slab.c, slab_free) bounds
 *    the delta only when the live objects after are the same live
 *    objects as before plus the k new records, sender arrays and
 *    turnstiles
 *    (each opening at most ceil(k / M) frames in an M-per-frame
 *    class). That premise holds here because t_tmpstress frees every
 *    slab object it allocates (tmpfs_node, tmpfs_ent, file, symlink
 *    text) synchronously before `after`, never migrating preexisting
 *    live objects; the only concurrent background slab churn is the
 *    BUSY_THREADS = 6 kthread_busy threads (start.c, frame_round),
 *    each holding at most one transient 200-byte (256-B class, 16 per
 *    frame) object — a class t_tmpstress does not allocate from —
 *    which can add at most BUSY_SLAB_FRAMES = ceil(6 / 16) = 1 extra
 *    frame.
 * Returns 1 on pass, 0 on fail with *fi populated for diagnosis. */
static int frames_ok(const struct count *a, const struct count *b, struct frame_fail *fi)
{
    long lost = (long)accounted_frames(a) - (long)accounted_frames(b);
    memset(fi, 0, sizeof *fi);
    fi->lost = lost;
    for (int t = 1; t <= 15; t++) {
        if (t == 2 || t == 3 || t == 5 || t == 7 || t == 8)
            continue;
        if (b->w[t] != a->w[t]) {
            fi->kind = 1;
            fi->tag = t;
            fi->a1 = a->w[t];
            fi->b1 = b->w[t];
            return 0;
        }
    }
    if (b->w[8] < a->w[8]) {
        fi->kind = 2;
        fi->tag = 8;
        fi->a1 = a->w[8];
        fi->b1 = b->w[8];
        return 0;
    }
    if (a->w[7] != a->w[8] || b->w[7] != b->w[8]) {
        fi->kind = 3;
        fi->tag = 7;
        fi->a1 = a->w[7];
        fi->a2 = a->w[8];
        fi->b1 = b->w[7];
        fi->b2 = b->w[8];
        return 0;
    }
    unsigned long exp_a = KSTACK_PAGES * (a->w[8] + a->w[16]);
    unsigned long exp_b = KSTACK_PAGES * (b->w[8] + b->w[16]);
    if (a->w[5] != exp_a || b->w[5] != exp_b) {
        fi->kind = 4;
        fi->tag = 5;
        fi->a1 = a->w[5];
        fi->a2 = exp_a;
        fi->b1 = b->w[5];
        fi->b2 = exp_b;
        return 0;
    }
    long k = (long)(b->w[8] - a->w[8]);
    long unit_slab = k > 0
        ? (k + THREADS_PER_FRAME - 1) / THREADS_PER_FRAME
          + (k + SENDERS_PER_FRAME - 1) / SENDERS_PER_FRAME
          + (k + TURNSTILES_PER_FRAME - 1) / TURNSTILES_PER_FRAME
        : 0;
    long lo = -SLAB_SLACK;
    long hi = SLAB_SLACK + unit_slab;
    if (lost < lo || lost > hi) {
        fi->kind = 5;
        fi->tag = 2;
        fi->lo = lo;
        fi->hi = hi;
        fi->new_units = k;
        fi->a1 = a->w[2];
        fi->b1 = b->w[2];
        return 0;
    }
    return 1;
}

static void print_frame_fail(const struct frame_fail *fi)
{
    if (fi->kind == 1)
        printf("m: stress frames tag %d (%s) moved: before %lu after %lu\n",
               fi->tag, tag_name[fi->tag], fi->a1, fi->b1);
    else if (fi->kind == 2)
        printf("m: stress frames tag 8 (fpu) shrank: before %lu after %lu\n", fi->a1, fi->b1);
    else if (fi->kind == 3)
        printf("m: stress frames tag 7 (exec) != tag 8 (fpu): before %lu/%lu after %lu/%lu\n",
               fi->a1, fi->a2, fi->b1, fi->b2);
    else if (fi->kind == 4)
        printf("m: stress frames tag 5 (kstack) mismatch: before %lu (expect %lu) after %lu (expect %lu)\n",
               fi->a1, fi->a2, fi->b1, fi->b2);
    else if (fi->kind == 5)
        printf("m: stress frames slab bound: lost %ld outside [%ld, %ld] "
               "(slab before %lu after %lu, new_units %ld)\n",
               fi->lost, fi->lo, fi->hi, fi->a1, fi->b1, fi->new_units);
}

static void print_census(const char *tag, const char *when, int tries, const struct count *c)
{
    printf("m: stress %s %s tries=%d %s w", tag, when, tries,
           tries >= 0 && tries < QUIET_MAX_TRIES ? "ok" : "NOT QUIET");
    for (int i = 0; i < MEM_FRAMES_WORDS; i++)
        printf(" %lu", c->w[i]);
    printf("\n");
}

static int parse_rounds(int argc, char **argv)
{
    const char *s = NULL;
    if (argc >= 2 && argv[1][0] != '\0')
        s = argv[1];
    else if (getenv("TMPSTRESS_ROUNDS") != NULL)
        s = getenv("TMPSTRESS_ROUNDS");
    else if (argc >= 1 && argv[0] != NULL) {
        const char *u = strrchr(argv[0], '_');
        if (u != NULL && u - argv[0] >= 11 && strncmp(u - 11, "t_tmpstress", 11) == 0)
            s = u + 1;
    }
    if (s == NULL)
        return 1;
    int n = atoi(s);
    return n > 0 ? n : 1;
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

int main(int argc, char **argv)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    int nrounds = parse_rounds(argc, argv);
    struct statfs sf;
    if (statfs("/tmp", &sf) == 0 && (long)sf.f_type != TMPFS_MAGIC)
        mount("tmpfs", "/tmp", "tmpfs", 0, 0);

    if (four(idle) != 0)
        printf("t: stress FAIL no threads\n");
    (void)names_in_tmp();                   /* touch static getdents buffer before baseline */
    warm_image();
    struct count c_first_before, c_before, c_after;
    memset(&c_first_before, 0, sizeof c_first_before);
    memset(&c_before, 0, sizeof c_before);
    memset(&c_after, 0, sizeof c_after);
    int btries = quiet_count(&c_before);
    here = btries >= 0;
    c_first_before = c_before;
    int not_quiet = here && btries >= QUIET_MAX_TRIES;
    if (not_quiet)
        fail(-1, "frames not quiet before", "/tmp", 0);
    long nodes0 = free_nodes();
    int all_frames_ok = 1;
    struct frame_fail first_fail;
    memset(&first_fail, 0, sizeof first_fail);

    for (int round = 1; round <= nrounds; round++) {
        if (round > 1) {
            c_before = c_after;
            btries = 0;
        }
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
        if (here) {
            int atries = quiet_count(&c_after);
            if (atries < 0 || atries >= QUIET_MAX_TRIES) {
                not_quiet = 1;
                fail(-1, "frames not quiet after", "/tmp", 0);
            } else {
                struct frame_fail rfi;
                if (!frames_ok(&c_before, &c_after, &rfi) && all_frames_ok) {
                    all_frames_ok = 0;
                    first_fail = rfi;
                }
            }
            char tag[16];
            snprintf(tag, sizeof tag, "r%d", round);
            print_census(tag, "before", btries, &c_before);
            print_census(tag, "after", atries, &c_after);
        }
    }
    if (here && !not_quiet && nrounds > 1) {
        struct frame_fail tfi;
        if (!frames_ok(&c_first_before, &c_after, &tfi) && all_frames_ok) {
            all_frames_ok = 0;
            first_fail = tfi;
        }
    }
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
    if (!here)
        printf("t: stress frames back\n");
    else if (not_quiet)
        printf("t: stress frames not quiet\n");
    else if (all_frames_ok)
        printf("t: stress frames back\n");
    else {
        print_frame_fail(&first_fail);
        printf("t: stress frames lost %ld\n", first_fail.lost);
    }
    printf("t: stress tmpfs frames %ld\n", tmpfs_frames());
    printf("t: stress done\n");
    fflush(stdout);
    for (;;)
        pause();
}
