/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Two thread groups on one address space (test/diff/run.sh,
 * syscall/ABI.md; PLAN.md, m6): clone with CLONE_VM and without
 * CLONE_THREAD makes a second group, with a pid of its own, whose
 * memory is the first's. Hosted C against musl 1.2.5, run as init on
 * the reference kernel and on this one; no typed input.
 *
 * On the reference kernel the two share one mm: one lock, one break,
 * one map of what is where. Until m6 this kernel gave each group a
 * lock and a copy of the bookkeeping of its own, so the two groups'
 * memory calls ran side by side on the same pages, each trusting a
 * lookup the other could undo before the call that relied on it, and
 * each handing out addresses the other had given already. Three
 * parts, the parent one group and the child the other.
 *   The protect race. The child turns one page into a reservation
 *     and back into memory (mmap of PROT_NONE over it, mprotect, a
 *     write by the kernel so it has a frame) while the parent
 *     changes its permission, PROTECT_ROUNDS times. Every mprotect
 *     of the parent's answers 0: the page is always the program's.
 *   The unmap race. The child grows the break over HEAP_PAGES pages
 *     and one, has the kernel write each of the HEAP_PAGES, and
 *     shrinks it again, while the parent unmaps those pages,
 *     UNMAP_ROUNDS times. Every munmap answers 0.
 *   The facts. The child moves the break and the parent reads it
 *     moved; the parent reserves a page (PROT_NONE) and the child's
 *     mprotect turns it into memory; each maps a page and the two
 *     are apart; the child's store is the parent's read.
 * The child prints nothing and calls the kernel bare: it runs on the
 * parent's thread pointer, so musl's locks and errno are not its to
 * use. How often the two met depends on the interleaving and goes to
 * "note: " lines, which the harness shows and does not compare.
 * Every "t: " line is a fact both kernels agree on. It ends by
 * sleeping. */
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define PG 4096ul
#define HEAP_PAGES 16
#define PROTECT_ROUNDS 20000
#define UNMAP_ROUNDS 4000
#define CHILD_STACK (16 * PG)

enum { JOB_IDLE, JOB_PROTECT, JOB_UNMAP, JOB_FACTS, JOB_EXIT };

/* Words both groups read and write: the parent's orders and the
 * child's answers. */
static int job;                          /* what the child is to do now */
static int doing;                        /* what the child says it is doing */
static int facts_done;
static unsigned long child_rounds;
static uint8_t *race_page;               /* the protect race's page */
static uint8_t *heap_base;               /* the break, page-aligned, before the races */
static uint8_t *resv_page;               /* the parent's reservation */
static long child_brk, child_resv, child_map;
static char child_stack[CHILD_STACK] __attribute__((aligned(16)));

static long sc(long n, long a, long b, long c, long d, long e, long f)
{
    long r;
    register long r10 __asm__("r10") = d, r8 __asm__("r8") = e, r9 __asm__("r9") = f;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                     : "rcx", "r11", "memory");
    return r;
}

static int get(const int *p) { return __atomic_load_n(p, __ATOMIC_ACQUIRE); }
static void put(int *p, int v) { __atomic_store_n(p, v, __ATOMIC_RELEASE); }

/* The kernel writes at p: a frame for the page if it is there, an
 * error and no signal if it is not. */
static void kernel_write(uint8_t *p)
{
    struct timespec *ts = (struct timespec *)p;
    sc(SYS_clock_gettime, CLOCK_MONOTONIC, (long)ts, 0, 0, 0, 0);
}

/* The break moved, or asked for: musl's brk refuses and its malloc
 * maps, so the break is this program's alone. */
static uint8_t *set_brk(uint8_t *to)
{
    return (uint8_t *)sc(SYS_brk, (long)to, 0, 0, 0, 0, 0);
}

static void child_protect(void)
{
    const long anon = MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED;
    while (get(&job) == JOB_PROTECT) {
        sc(SYS_mmap, (long)race_page, PG, PROT_NONE, anon, -1, 0);
        sc(SYS_mprotect, (long)race_page, PG, PROT_READ | PROT_WRITE, 0, 0, 0);
        kernel_write(race_page);
        child_rounds++;
    }
}

static void child_unmap(void)
{
    /* The parent leaves the page at lo alone: the reference kernel
     * shrinks the break only where it finds a mapping above the new
     * one, and that page is always there. */
    uint8_t *lo = heap_base + PG, *hi = lo + (1 + HEAP_PAGES) * PG;
    while (get(&job) == JOB_UNMAP) {
        sc(SYS_brk, (long)hi, 0, 0, 0, 0, 0);
        for (uint8_t *p = lo + PG; p < hi; p += PG)
            kernel_write(p);
        sc(SYS_brk, (long)lo, 0, 0, 0, 0, 0);
        child_rounds++;
    }
}

static void child_facts(void)
{
    child_brk = sc(SYS_brk, (long)(heap_base + 4 * PG), 0, 0, 0, 0, 0);
    child_resv = sc(SYS_mprotect, (long)resv_page, PG, PROT_READ | PROT_WRITE, 0, 0, 0);
    if (child_resv == 0)
        resv_page[0] = 0x5a;
    child_map = sc(SYS_mmap, 0, PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (child_map > 0)
        *(uint8_t *)child_map = 0xc3;
}

void vmshare_child(void)
{
    for (;;) {
        int j = get(&job);
        put(&doing, j);
        if (j == JOB_PROTECT)
            child_protect();
        else if (j == JOB_UNMAP)
            child_unmap();
        else if (j == JOB_FACTS) {
            child_facts();
            put(&facts_done, 1);
            while (get(&job) == JOB_FACTS)
                sc(SYS_sched_yield, 0, 0, 0, 0, 0, 0);
        } else if (j == JOB_EXIT)
            sc(SYS_exit, 7, 0, 0, 0, 0, 0);
        else
            sc(SYS_sched_yield, 0, 0, 0, 0, 0, 0);
    }
}

/* vmshare_clone(flags, stack top): clone; the child runs
 * vmshare_child on its stack and never returns. */
long vmshare_clone(unsigned long flags, void *stack);
__asm__(
    ".text\n"
    ".globl vmshare_clone\n"
    "vmshare_clone:\n"
    "    xorl %edx, %edx\n"
    "    xorl %r10d, %r10d\n"
    "    xorl %r8d, %r8d\n"
    "    movl $56, %eax\n"              /* clone */
    "    syscall\n"
    "    testq %rax, %rax\n"
    "    jz 1f\n"
    "    ret\n"
    "1:  xorl %ebp, %ebp\n"
    "    call vmshare_child\n"
    "    hlt\n");

/* Tell the child what to do and wait until it says it is at it. */
static void order(int j)
{
    put(&job, j);
    while (get(&doing) != j)
        sched_yield();
}

int main(void)
{
    setvbuf(stdout, NULL, _IONBF, 0);
    printf("t: ready\n");

    race_page = mmap(NULL, PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    heap_base = (uint8_t *)(((uintptr_t)set_brk(NULL) + PG - 1) & ~(PG - 1));
    if (race_page == MAP_FAILED || set_brk(heap_base + PG) != heap_base + PG) {
        printf("t: setup failed\n");
        for (;;)
            pause();
    }
    race_page[0] = 1;
    heap_base[0] = 1;

    long pid = vmshare_clone(CLONE_VM | SIGCHLD, child_stack + CHILD_STACK);
    printf("t: a second group on the space %d\n", pid > 1);

    /* The protect race. */
    unsigned long refused = 0;
    child_rounds = 0;
    order(JOB_PROTECT);
    for (int i = 0; i < PROTECT_ROUNDS; i++) {
        if (mprotect(race_page, PG, PROT_READ) != 0)
            refused++;
        if (mprotect(race_page, PG, PROT_READ | PROT_WRITE) != 0)
            refused++;
    }
    order(JOB_IDLE);
    printf("note: protect race: the child's rounds %lu\n", child_rounds);
    printf("t: protect race: %d rounds, refused %lu\n", PROTECT_ROUNDS, refused);

    /* The unmap race. */
    refused = 0;
    child_rounds = 0;
    order(JOB_UNMAP);
    for (int i = 0; i < UNMAP_ROUNDS; i++)
        if (munmap(heap_base + 2 * PG, HEAP_PAGES * PG) != 0)
            refused++;
    order(JOB_IDLE);
    printf("note: unmap race: the child's rounds %lu\n", child_rounds);
    printf("t: unmap race: %d rounds, refused %lu\n", UNMAP_ROUNDS, refused);

    /* The facts. */
    set_brk(heap_base + PG);
    resv_page = mmap(NULL, PG, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    put(&job, JOB_FACTS);
    while (get(&facts_done) == 0)
        sched_yield();
    printf("t: the child's break is the parent's %d\n",
           child_brk == (long)(heap_base + 4 * PG) && set_brk(NULL) == heap_base + 4 * PG);
    printf("t: the child's mprotect of the parent's reservation %ld\n", child_resv);
    printf("t: the reserved page reads the child's store %d\n", child_resv == 0 && resv_page[0] == 0x5a);
    uint8_t *mine = mmap(NULL, PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    printf("t: the two groups' maps are apart %d\n",
           mine != MAP_FAILED && child_map > 0 && (long)mine != child_map && (uint8_t *)child_map != resv_page);
    if (mine != MAP_FAILED)
        mine[0] = 0x11;
    printf("t: each page keeps its own store %d\n",
           child_map > 0 && mine != MAP_FAILED && *(uint8_t *)child_map == 0xc3 && mine[0] == 0x11);

    order(JOB_EXIT);
    int status = 0;
    long w = waitpid(pid, &status, 0);
    printf("t: the child reaped %d status %d\n", w == pid, WIFEXITED(status) ? WEXITSTATUS(status) : -1);
    printf("t: done\n");
    for (;;)
        pause();
}
