/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Differential test for mremap(2) (syscall 25; PEB-1209):
 *   1. Shrink in-place (data preserved, truncated tail faults SIGSEGV).
 *   2. Grow in-place when trailing gap is free (old data preserved, new zeroed).
 *   3. Grow without MREMAP_MAYMOVE when neighbor blocks -> ENOMEM, unchanged.
 *   4. Grow with MREMAP_MAYMOVE across > SPACE_RUN_MAX (24 -> 32 pages).
 *   5. MREMAP_FIXED into a free range.
 *   6. MREMAP_FIXED replacing an existing mapping + MREMAP_FIXED shrink.
 *   7. Argument/flag validation (EINVAL / EFAULT / overlap / old_size==0).
 *   8. COW preservation across fork() + child mremap(MREMAP_MAYMOVE).
 *   9. File-backed MAP_SHARED mremap + pread + ftruncate SIGBUS + old_size==0 dup.
 *  10. MREMAP_DONTUNMAP, PROT_NONE (PTE_KEPT) preservation, and SMP TLB shootdown.
 *  11. Frame-census recovery (MEM_GETFRAMES on Punix; no-op on Linux).
 *
 * Hosted C against musl 1.2.5; runs identically on Linux 6.12 and Punix. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef MREMAP_DONTUNMAP
#define MREMAP_DONTUNMAP 4
#endif

#define PG 4096ul
#define WORDS (PG / sizeof(uint64_t))

#define MEM_GETFRAMES 0x89f8
#define MEM_FRAMES_WORDS 19
#define OWNER_PT 4
#define OWNER_USER 6
#define FRAME_SLACK 16

static int frames_fd = -1;

static __thread sigjmp_buf fault_jmp;
static __thread volatile int fault_catch;
static __thread volatile int fault_sig;

static void on_sig(int sig)
{
    if (!fault_catch)
        _exit(10 + sig);
    fault_sig = sig;
    siglongjmp(fault_jmp, 1);
}

/* Probe reading a byte at p: returns 0 if readable, or the signal number (SIGSEGV/SIGBUS). */
static int probe_read(const void *p)
{
    fault_sig = 0;
    fault_catch = 1;
    if (sigsetjmp(fault_jmp, 1) == 0) {
        volatile uint8_t v = *(const volatile uint8_t *)p;
        (void)v;
        fault_catch = 0;
        return 0;
    }
    fault_catch = 0;
    return fault_sig;
}

static void *raw_mremap(void *old_addr, size_t old_size, size_t new_size,
                        int flags, void *new_addr)
{
    long r = syscall(SYS_mremap, (long)old_addr, (long)old_size,
                     (long)new_size, (long)flags, (long)new_addr);
    if (r == -1)
        return MAP_FAILED;
    return (void *)r;
}

static void fill_pages(uint8_t *base, size_t npages, uint64_t tag)
{
    for (size_t i = 0; i < npages; i++) {
        uint64_t *w = (uint64_t *)(base + i * PG);
        w[0] = (tag << 32) | (uint64_t)i;
        w[WORDS - 1] = ((tag << 32) | (uint64_t)i) ^ 0x55aa55aa55aa55aaull;
    }
}

static int check_pages(const uint8_t *base, size_t npages, uint64_t tag)
{
    for (size_t i = 0; i < npages; i++) {
        const uint64_t *w = (const uint64_t *)(base + i * PG);
        uint64_t exp = (tag << 32) | (uint64_t)i;
        if (w[0] != exp || w[WORDS - 1] != (exp ^ 0x55aa55aa55aa55aaull))
            return 0;
    }
    return 1;
}

static int check_zero_pages(const uint8_t *base, size_t npages)
{
    for (size_t i = 0; i < npages; i++) {
        const uint64_t *w = (const uint64_t *)(base + i * PG);
        for (size_t j = 0; j < WORDS; j++)
            if (w[j] != 0)
                return 0;
    }
    return 1;
}

static void read_frames(unsigned long *user_out, unsigned long *pt_out)
{
    unsigned long a[MEM_FRAMES_WORDS], b[MEM_FRAMES_WORDS];
    struct timespec ts = { 0, 20000000L };
    *user_out = 0;
    *pt_out = 0;
    if (frames_fd < 0)
        return;
    memset(a, 0, sizeof a);
    memset(b, 0, sizeof b);
    ioctl(frames_fd, MEM_GETFRAMES, a);
    for (int i = 0; i < 40; i++) {
        nanosleep(&ts, 0);
        ioctl(frames_fd, MEM_GETFRAMES, b);
        if (b[OWNER_USER] == a[OWNER_USER] && b[OWNER_PT] == a[OWNER_PT])
            break;
        a[OWNER_USER] = b[OWNER_USER];
        a[OWNER_PT] = b[OWNER_PT];
    }
    *user_out = b[OWNER_USER];
    *pt_out = b[OWNER_PT];
}

/* 1. Shrink in-place */
static void test_shrink(void)
{
    uint8_t *p = mmap(NULL, 6 * PG, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok = (p != MAP_FAILED);
    if (ok) {
        fill_pages(p, 6, 0x11);
        void *q = raw_mremap(p, 6 * PG, 2 * PG, 0, NULL);
        ok = (q == p) && check_pages(p, 2, 0x11) &&
             (probe_read(p + 2 * PG) == SIGSEGV) &&
             (probe_read(p + 5 * PG) == SIGSEGV);
        munmap(p, 2 * PG);
    }
    printf("t: shrink %d\n", ok);
}

/* 2. Grow in-place when trailing space is free */
static void test_grow_inplace(void)
{
    uint8_t *p = mmap(NULL, 6 * PG, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok = (p != MAP_FAILED);
    if (ok) {
        fill_pages(p, 2, 0x22);
        munmap(p + 2 * PG, 4 * PG);
        void *q = raw_mremap(p, 2 * PG, 6 * PG, 0, NULL);
        ok = (q == p) && check_pages(p, 2, 0x22) && check_zero_pages(p + 2 * PG, 4);
        if (ok) {
            fill_pages(p + 2 * PG, 4, 0x23);
            ok = check_pages(p, 2, 0x22) && check_pages(p + 2 * PG, 4, 0x23);
        }
        munmap(p, 6 * PG);
    }
    printf("t: grow_inplace %d\n", ok);
}

/* 3. Grow without MREMAP_MAYMOVE when neighbor blocks -> ENOMEM */
static void test_grow_blocked(void)
{
    uint8_t *p = mmap(NULL, 4 * PG, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok = (p != MAP_FAILED);
    if (ok) {
        fill_pages(p, 4, 0x33);
        /* Split VMA so [p+2P, p+4P) blocks in-place growth of [p, p+2P) */
        mprotect(p + 2 * PG, 2 * PG, PROT_READ);
        errno = 0;
        void *q = raw_mremap(p, 2 * PG, 3 * PG, 0, NULL);
        ok = (q == MAP_FAILED) && (errno == ENOMEM) && check_pages(p, 4, 0x33);
        munmap(p, 4 * PG);
    }
    printf("t: grow_blocked %d\n", ok);
}

/* 4. Grow with MREMAP_MAYMOVE across > SPACE_RUN_MAX (24 -> 32 pages) */
static void test_maymove_multibatch(void)
{
    uint8_t *p = mmap(NULL, 28 * PG, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok = (p != MAP_FAILED);
    if (ok) {
        fill_pages(p, 24, 0x44);
        /* Block in-place growth with an adjacent RO VMA */
        mprotect(p + 24 * PG, 4 * PG, PROT_READ);
        uint8_t *q = raw_mremap(p, 24 * PG, 32 * PG, MREMAP_MAYMOVE, NULL);
        ok = (q != MAP_FAILED) && (q != p) &&
             check_pages(q, 24, 0x44) &&
             check_zero_pages(q + 24 * PG, 8) &&
             (probe_read(p) == SIGSEGV) &&
             (probe_read(p + 23 * PG) == SIGSEGV);
        if (ok) {
            fill_pages(q + 24 * PG, 8, 0x45);
            ok = check_pages(q, 24, 0x44) && check_pages(q + 24 * PG, 8, 0x45);
        }
        if (q != MAP_FAILED)
            munmap(q, 32 * PG);
        munmap(p + 24 * PG, 4 * PG);
    }
    printf("t: maymove_multibatch %d\n", ok);
}

/* 5. MREMAP_FIXED into a free range */
static void test_fixed_free(void)
{
    uint8_t *src = mmap(NULL, 4 * PG, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *dst = mmap(NULL, 6 * PG, PROT_NONE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok = (src != MAP_FAILED && dst != MAP_FAILED);
    if (ok) {
        munmap(dst, 6 * PG);
        fill_pages(src, 4, 0x55);
        uint8_t *q = raw_mremap(src, 4 * PG, 6 * PG, MREMAP_MAYMOVE | MREMAP_FIXED, dst);
        ok = (q == dst) && check_pages(dst, 4, 0x55) &&
             check_zero_pages(dst + 4 * PG, 2) &&
             (probe_read(src) == SIGSEGV) &&
             (probe_read(src + 3 * PG) == SIGSEGV);
        munmap(dst, 6 * PG);
    }
    printf("t: fixed_free %d\n", ok);
}

/* 6. MREMAP_FIXED replacing an existing mapping + MREMAP_FIXED shrink */
static void test_fixed_overwrite_and_shrink(void)
{
    uint8_t *src = mmap(NULL, 4 * PG, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *dst = mmap(NULL, 4 * PG, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok = (src != MAP_FAILED && dst != MAP_FAILED);
    if (ok) {
        fill_pages(src, 4, 0x61);
        fill_pages(dst, 4, 0x62);
        /* Replace existing mapping at dst */
        uint8_t *q = raw_mremap(src, 4 * PG, 4 * PG, MREMAP_MAYMOVE | MREMAP_FIXED, dst);
        ok = (q == dst) && check_pages(dst, 4, 0x61) && (probe_read(src) == SIGSEGV);
        /* Now test fixed-shrink: move 4 pages to 2 pages at a third mapping */
        uint8_t *dst2 = mmap(NULL, 2 * PG, PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (ok && dst2 != MAP_FAILED) {
            fill_pages(dst2, 2, 0x63);
            uint8_t *q2 = raw_mremap(dst, 4 * PG, 2 * PG, MREMAP_MAYMOVE | MREMAP_FIXED, dst2);
            ok = (q2 == dst2) && check_pages(dst2, 2, 0x61) &&
                 (probe_read(dst) == SIGSEGV) &&
                 (probe_read(dst + 3 * PG) == SIGSEGV);
            munmap(dst2, 2 * PG);
        } else {
            ok = 0;
            munmap(dst, 4 * PG);
        }
    }
    printf("t: fixed_overwrite_shrink %d\n", ok);
}

/* 7. Argument/flag validation */
static void test_errors(void)
{
    uint8_t *p = mmap(NULL, 4 * PG, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *hole = mmap(NULL, 4 * PG, PROT_NONE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok = (p != MAP_FAILED && hole != MAP_FAILED);
    if (ok) {
        munmap(hole, 4 * PG);
        int e1, e2, e3, e4, e5, e6, e7, e8, e9;

        errno = 0;
        e1 = (raw_mremap(p + 1, PG, PG, 0, NULL) == MAP_FAILED && errno == EINVAL);
        errno = 0;
        e2 = (raw_mremap(p, PG, 0, 0, NULL) == MAP_FAILED && errno == EINVAL);
        errno = 0;
        e3 = (raw_mremap(p, PG, PG, 0x8, NULL) == MAP_FAILED && errno == EINVAL);
        errno = 0;
        e4 = (raw_mremap(p, PG, PG, MREMAP_FIXED, hole) == MAP_FAILED && errno == EINVAL);
        errno = 0;
        e5 = (raw_mremap(p, PG, PG, MREMAP_DONTUNMAP, NULL) == MAP_FAILED && errno == EINVAL);
        errno = 0;
        e6 = (raw_mremap(hole, PG, 2 * PG, MREMAP_MAYMOVE, NULL) == MAP_FAILED && errno == EFAULT);
        errno = 0;
        e7 = (raw_mremap(p, 2 * PG, 2 * PG, MREMAP_MAYMOVE | MREMAP_FIXED, p + PG) == MAP_FAILED && errno == EINVAL);
        errno = 0;
        e8 = (raw_mremap(p, PG, 2 * PG, MREMAP_MAYMOVE | MREMAP_DONTUNMAP, NULL) == MAP_FAILED && errno == EINVAL);
        errno = 0;
        e9 = (raw_mremap(p, 0, PG, MREMAP_MAYMOVE, NULL) == MAP_FAILED && errno == EINVAL);

        printf("t: errors %d %d %d %d %d %d %d %d %d\n", e1, e2, e3, e4, e5, e6, e7, e8, e9);
        munmap(p, 4 * PG);
    } else {
        printf("t: errors 0 0 0 0 0 0 0 0 0\n");
    }
}

/* 8. COW preservation across fork() + child mremap(MREMAP_MAYMOVE) */
static void test_cow_fork(void)
{
    uint8_t *p = mmap(NULL, 8 * PG, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok = (p != MAP_FAILED);
    if (ok) {
        fill_pages(p, 6, 0x88);
        mprotect(p + 6 * PG, 2 * PG, PROT_READ);
        pid_t pid = fork();
        if (pid == 0) {
            uint8_t *q = raw_mremap(p, 6 * PG, 8 * PG, MREMAP_MAYMOVE, NULL);
            if (q == MAP_FAILED || q == p)
                _exit(2);
            if (!check_pages(q, 6, 0x88) || !check_zero_pages(q + 6 * PG, 2))
                _exit(3);
            /* Mutate COW pages in child */
            fill_pages(q, 6, 0x99);
            if (!check_pages(q, 6, 0x99))
                _exit(4);
            _exit(0);
        }
        int st = 0;
        waitpid(pid, &st, 0);
        ok = WIFEXITED(st) && WEXITSTATUS(st) == 0 && check_pages(p, 6, 0x88);
        munmap(p, 8 * PG);
    }
    printf("t: cow_fork %d\n", ok);
}

/* 9. File-backed MAP_SHARED mremap + pread + ftruncate SIGBUS + old_size==0 dup */
static void test_file_shared(void)
{
    mkdir("/tmp", 0777);
    const char *path = "/tmp/t_mremap_shared";
    unlink(path);
    int fd = open(path, O_CREAT | O_RDWR | O_TRUNC, 0600);
    int ok = (fd >= 0);
    if (ok) {
        uint8_t page[PG];
        for (size_t i = 0; i < 6; i++) {
            memset(page, 0, sizeof page);
            uint64_t *w = (uint64_t *)page;
            w[0] = (0xaaull << 32) | (uint64_t)i;
            w[WORDS - 1] = w[0] ^ 0x55aa55aa55aa55aaull;
            if (write(fd, page, PG) != (ssize_t)PG)
                ok = 0;
        }
    }
    if (ok) {
        uint8_t *p = mmap(NULL, 6 * PG, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
        uint8_t *dst = mmap(NULL, 6 * PG, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        ok = (p != MAP_FAILED && dst != MAP_FAILED);
        if (ok) {
            munmap(dst, 6 * PG);
            ok = check_pages(p, 6, 0xaa);
            uint8_t *q = raw_mremap(p, 6 * PG, 6 * PG, MREMAP_MAYMOVE | MREMAP_FIXED, dst);
            ok = ok && (q == dst) && check_pages(q, 6, 0xaa) && (probe_read(p) == SIGSEGV);
            /* Write through moved MAP_SHARED and verify via pread */
            uint64_t marker = 0xfeedfacecafebeefull;
            ((uint64_t *)(q + PG))[1] = marker;
            uint64_t readback = 0;
            ok = ok && (pread(fd, &readback, sizeof readback, PG + 8) == (ssize_t)sizeof readback) &&
                 (readback == marker);
            /* old_size == 0 duplicates MAP_SHARED without unmapping source */
            uint8_t *dup = raw_mremap(q, 0, 2 * PG, MREMAP_MAYMOVE, NULL);
            ok = ok && (dup != MAP_FAILED) && (dup != q) &&
                 (((uint64_t *)(dup + PG))[1] == marker);
            /* Truncate file to 2 pages -> rmap sweep must revoke page 4 on moved VMA */
            ok = ok && (ftruncate(fd, 2 * PG) == 0);
            ok = ok && (probe_read(q + PG) == 0) && (probe_read(q + 4 * PG) == SIGBUS);
            if (dup != MAP_FAILED)
                munmap(dup, 2 * PG);
            munmap(q, 6 * PG);
        }
    }
    if (fd >= 0)
        close(fd);
    unlink(path);
    printf("t: file_shared %d\n", ok);
}

/* 10. MREMAP_DONTUNMAP, PROT_NONE (PTE_KEPT) preservation, and SMP TLB shootdown */
static uint8_t * volatile smp_slot_a;
static uint8_t * volatile smp_slot_b;
static volatile int smp_phase;
static volatile int smp_faulted_old;
static volatile int smp_bad_read;

static void *smp_worker(void *arg)
{
    (void)arg;
    /* Warm TLB on slot_a */
    while (smp_phase == 0)
        ;
    for (int i = 0; i < 4; i++) {
        uint64_t v = *(const volatile uint64_t *)(smp_slot_a + i * PG);
        if (v != ((0xd1ull << 32) | (uint64_t)i))
            smp_bad_read++;
    }
    __atomic_store_n(&smp_phase, 2, __ATOMIC_RELEASE);
    /* Wait until main moves slot_a -> slot_b */
    while (__atomic_load_n(&smp_phase, __ATOMIC_ACQUIRE) < 3)
        ;
    /* Accessing vacated slot_a on this CPU MUST fault (TLB shootdown!) */
    int all_segv = 1;
    for (int i = 0; i < 4; i++)
        if (probe_read(smp_slot_a + i * PG) != SIGSEGV)
            all_segv = 0;
    /* Accessing slot_b MUST see the moved data */
    for (int i = 0; i < 4; i++) {
        uint64_t v = *(const volatile uint64_t *)(smp_slot_b + i * PG);
        if (v != ((0xd1ull << 32) | (uint64_t)i))
            smp_bad_read++;
    }
    smp_faulted_old = all_segv;
    return NULL;
}

static void test_dontunmap_protnone_smp(void)
{
    /* 10a. MREMAP_DONTUNMAP */
    uint8_t *p = mmap(NULL, 4 * PG, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok_du = (p != MAP_FAILED);
    if (ok_du) {
        fill_pages(p, 4, 0xc1);
        uint8_t *q = raw_mremap(p, 4 * PG, 4 * PG, MREMAP_MAYMOVE | MREMAP_DONTUNMAP, NULL);
        ok_du = (q != MAP_FAILED) && (q != p) &&
                check_pages(q, 4, 0xc1) &&
                check_zero_pages(p, 4);
        if (q != MAP_FAILED)
            munmap(q, 4 * PG);
        munmap(p, 4 * PG);
    }

    /* 10b. PROT_NONE (PTE_KEPT) preservation across move */
    uint8_t *pn = mmap(NULL, 4 * PG, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *dst = mmap(NULL, 4 * PG, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok_pn = (pn != MAP_FAILED && dst != MAP_FAILED);
    if (ok_pn) {
        munmap(dst, 4 * PG);
        fill_pages(pn, 4, 0xc2);
        mprotect(pn, 4 * PG, PROT_NONE);
        uint8_t *q = raw_mremap(pn, 4 * PG, 4 * PG, MREMAP_MAYMOVE | MREMAP_FIXED, dst);
        ok_pn = (q == dst) && (probe_read(dst) == SIGSEGV) && (probe_read(pn) == SIGSEGV);
        if (ok_pn) {
            mprotect(dst, 4 * PG, PROT_READ);
            ok_pn = check_pages(dst, 4, 0xc2);
        }
        munmap(dst, 4 * PG);
    }

    /* 10c. SMP multi-thread TLB shootdown */
    uint8_t *a = mmap(NULL, 4 * PG, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *b = mmap(NULL, 4 * PG, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int ok_smp = (a != MAP_FAILED && b != MAP_FAILED);
    if (ok_smp) {
        fill_pages(a, 4, 0xd1);
        smp_slot_a = a;
        smp_slot_b = b;
        smp_phase = 0;
        smp_faulted_old = 0;
        smp_bad_read = 0;
        pthread_t th;
        ok_smp = (pthread_create(&th, NULL, smp_worker, NULL) == 0);
        if (ok_smp) {
            __atomic_store_n(&smp_phase, 1, __ATOMIC_RELEASE);
            while (__atomic_load_n(&smp_phase, __ATOMIC_ACQUIRE) < 2)
                ;
            uint8_t *q = raw_mremap(a, 4 * PG, 4 * PG, MREMAP_MAYMOVE | MREMAP_FIXED, b);
            __atomic_store_n(&smp_phase, 3, __ATOMIC_RELEASE);
            pthread_join(th, NULL);
            ok_smp = (q == b) && smp_faulted_old && (smp_bad_read == 0);
            munmap(b, 4 * PG);
        } else {
            munmap(a, 4 * PG);
            munmap(b, 4 * PG);
        }
    }

    printf("t: dontunmap_protnone_smp %d %d %d\n", ok_du, ok_pn, ok_smp);
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_sig;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);

    int nfd = open("/dev/null", O_RDONLY);
    if (nfd >= 0) {
        unsigned long probe[MEM_FRAMES_WORDS];
        if (ioctl(nfd, MEM_GETFRAMES, probe) == 0)
            frames_fd = nfd;
        else
            close(nfd);
    }

    /* Warm up thread/stdio allocations before taking baseline frame census. */
    unsigned long u0 = 0, pt0 = 0, u1 = 0, pt1 = 0;
    test_shrink();
    read_frames(&u0, &pt0);

    test_grow_inplace();
    test_grow_blocked();
    test_maymove_multibatch();
    test_fixed_free();
    test_fixed_overwrite_and_shrink();
    test_errors();
    test_cow_fork();
    test_file_shared();
    test_dontunmap_protnone_smp();

    read_frames(&u1, &pt1);
    int frames_ok = (frames_fd < 0) || (u1 <= u0 + FRAME_SLACK && pt1 <= pt0 + FRAME_SLACK);
    if (frames_fd >= 0)
        printf("note: frames user %lu->%lu pt %lu->%lu\n", u0, u1, pt0, pt1);
    printf("t: frames_recovered %d\n", frames_ok);
    printf("t: done\n");
    fflush(stdout);
    if (getpid() == 1) {
        for (;;)
            pause();
    }
    return frames_ok ? 0 : 1;
}
