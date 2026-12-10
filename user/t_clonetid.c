/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of clone's tid word (proc/INVARIANTS.md, "The tid word
 * before the child"; PEB-1163): with CLONE_PARENT_SETTID the kernel writes the
 * new thread's id at the caller's word BEFORE the new thread can
 * run, as the reference kernel does (its kernel_clone stores the
 * word and only then wakes the new task). musl's pthread_create
 * passes &new->tid as that word, and a thread that uses its own tid
 * at once (raise, pthread_kill of itself, an error-checking,
 * recursive or robust mutex) reads it. A differential test
 * (test/diff/run.sh, syscall/ABI.md): hosted C against musl 1.2.5,
 * run as init on the reference kernel and on this one; no typed
 * input.
 *
 * A round makes one thread by the system call alone, with the flags
 * pthread_create uses less CLONE_SETTLS, and the thread's first
 * instruction loads the word; then it asks the kernel who it is. A line is the count of
 * rounds in which what it read was its own id. Two places for the
 * word: a page the caller has written, and a page fresh from mmap
 * that no one has touched, where the kernel's store takes a fault
 * of its own and so takes longest. And the other side of the same
 * promise: the maker, whose first act with clone's answer is to
 * probe the new thread by that id (tkill, signal 0), finds it there
 * every time; the thread does not exit before the probe.
 *
 * Then a clone that copies the caller's memory (no CLONE_VM): the
 * word is the caller's, written with the child's pid, and the
 * child's own copy of it, made when its memory was, is not.
 *
 * Then CLONE_CHILD_SETTID (PEB-1164), which the reference kernel's
 * schedule_tail stores at the new task's first run, before it
 * returns to user mode: a CLONE_VM thread whose word holds its tid
 * at its first instruction; a clone that copies the memory, whose
 * child's copy holds the tid and the caller's word is unchanged;
 * and the three settid flags together, as a threading library
 * passes them, with the maker's word and the child's word apart so
 * the child's own store is judged by itself (musl passes them as
 * one word, where the maker's store alone would satisfy the
 * child's read).
 *
 * Last, the word where the kernel cannot write it (a read-only
 * page, an address with nothing mapped): what clone answers, and
 * how many children there are to collect afterwards. The reference
 * kernel ignores a store that cannot land and makes the clone. A
 * word in the kernel's half is not asked: this kernel answers
 * EFAULT there with nothing made (syscall/ABI.md, clone). */
#include <errno.h>
#include <sched.h>
#include <stddef.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define ROUNDS 256
#define FUTEX_WAIT 0
#define FORKS 32
#define THREAD_FLAGS (CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD | CLONE_SYSVSEM | \
                      CLONE_PARENT_SETTID | CLONE_CHILD_CLEARTID)
#define SETTID_FLAGS (CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD | CLONE_SYSVSEM | \
                      CLONE_CHILD_SETTID)
#define ALL_SETTID_FLAGS (CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD | CLONE_SYSVSEM | \
                          CLONE_PARENT_SETTID | CLONE_CHILD_SETTID | CLONE_CHILD_CLEARTID)
#define MARK 0x5a5a                /* the caller's word before a fork-like clone with CLONE_CHILD_SETTID */

static volatile int seen, self;            /* what the thread read, and who it is */
static volatile int gone;                  /* cleared, and woken, at the thread's exit */
static volatile int go;                    /* the thread may exit */
static int there, probes;                  /* the maker's probes of a new thread, and those answered 0 */
static char stack[4096] __attribute__((aligned(16)));

/* The system call alone, and the new thread in the instructions
 * after it: it loads the word, the first thing it does, stores what
 * it loaded, asks who it is, stores that, waits for `go` and exits
 * (the thread alone). It never returns to C and never touches its
 * stack. The caller gets clone's own answer. */
static long bare_clone(volatile int *w)
{
    long ret;
    register long r10 __asm__("r10") = (long)&gone;
    register long r8 __asm__("r8") = 0;
    register long r12 __asm__("r12") = (long)&seen;
    register long r13 __asm__("r13") = (long)&self;
    register long r14 __asm__("r14") = (long)&go;
    __asm__ volatile(
        "syscall\n"
        "test %%rax, %%rax\n"
        "jnz 2f\n"
        "movl (%%rbx), %%ecx\n"              /* the word */
        "movl %%ecx, (%%r12)\n"
        "mov $186, %%eax\n"                  /* gettid */
        "syscall\n"
        "movl %%eax, (%%r13)\n"
        "1: pause\n"
        "cmpl $0, (%%r14)\n"                 /* until the maker has probed */
        "je 1b\n"
        "mov $60, %%eax\n"                   /* exit */
        "xor %%edi, %%edi\n"
        "syscall\n"
        "2:\n"
        : "=a"(ret)
        : "a"(56L), "D"((long)THREAD_FLAGS), "S"((long)(stack + sizeof stack)), "d"((long)w), "r"(r10), "r"(r8),
          "b"((long)w), "r"(r12), "r"(r13), "r"(r14)
        : "rcx", "r11", "memory");
    return ret;
}

static int round_thread(volatile int *w)
{
    seen = self = -1;
    gone = 1;
    go = 0;
    long tid = bare_clone(w);
    if (tid <= 0)
        return 0;
    probes++;
    there += syscall(SYS_tkill, tid, 0) == 0;        /* the maker's first act with the id: is it there */
    go = 1;
    while (gone != 0)
        syscall(SYS_futex, &gone, FUTEX_WAIT, 1, NULL, NULL, 0);
    return seen == tid && self == tid && *w == tid;
}

/* A clone that copies the memory: 1 for the caller's word written
 * with the child's pid, 2 for the child's copy left as it was. */
static int round_fork(void)
{
    static volatile int w;
    w = 0;
    long pid = syscall(SYS_clone, CLONE_PARENT_SETTID | SIGCHLD, 0, &w, 0, 0);
    if (pid == 0)
        _exit(w == 0 ? 7 : 8);
    if (pid < 0)
        return 0;
    int st = 0, r = w == pid;
    waitpid((pid_t)pid, &st, 0);
    return r | (WIFEXITED(st) && WEXITSTATUS(st) == 7 ? 2 : 0);
}

/* --- CLONE_CHILD_SETTID (PEB-1164) ----------------------------------- */

static volatile int st_seen, st_self, st_ready; /* what the thread read, who it is, that it has read */
static char sstack[4096] __attribute__((aligned(16)));

/* A CLONE_VM thread with CLONE_CHILD_SETTID alone among the settid
 * flags and no maker's word: only the child's own store can put the
 * id there. The thread's first instruction loads the word, then it
 * asks who it is, says both, and exits (the thread alone). Like
 * bare_clone it never returns to C and never touches its stack; the
 * maker waits for st_ready, which the stores to st_seen and st_self
 * precede, x86-TSO showing one CPU's stores in order. */
static long bare_clone_settid(volatile int *w)
{
    long ret;
    register long r10 __asm__("r10") = (long)w;         /* ctid */
    register long r8 __asm__("r8") = 0;                 /* tls */
    register long r12 __asm__("r12") = (long)&st_seen;
    register long r13 __asm__("r13") = (long)&st_self;
    register long r14 __asm__("r14") = (long)&st_ready;
    __asm__ volatile(
        "syscall\n"
        "test %%rax, %%rax\n"
        "jnz 2f\n"
        "movl (%%r10), %%ecx\n"              /* the word, the first thing loaded */
        "movl %%ecx, (%%r12)\n"
        "mov $186, %%eax\n"                  /* gettid */
        "syscall\n"
        "movl %%eax, (%%r13)\n"
        "movl $1, (%%r14)\n"
        "mov $60, %%eax\n"                   /* exit */
        "xor %%edi, %%edi\n"
        "syscall\n"
        "2:\n"
        : "=a"(ret)
        : "a"(56L), "D"((long)SETTID_FLAGS), "S"((long)(sstack + sizeof sstack)), "d"((long)0),
          "r"(r10), "r"(r8), "r"(r12), "r"(r13), "r"(r14)
        : "rcx", "r11", "memory");
    return ret;
}

static int round_settid_thread(volatile int *w)
{
    st_seen = st_self = -1;
    st_ready = 0;
    long tid = bare_clone_settid(w);
    if (tid <= 0)
        return 0;
    while (st_ready == 0)
        __asm__ volatile("pause");
    return st_seen == tid && st_self == tid;
}

/* A clone that copies the memory (no CLONE_VM) with
 * CLONE_CHILD_SETTID: the child's copy of the word holds the
 * child's tid, and the caller's word is the marker it was given and
 * unchanged. The word is on a page the caller writes once, before
 * the clone, and never writes again, so it is still shared when the
 * child's store to it takes its copy-on-write fault; the fresh form
 * takes the page anew each round, so nothing else lives on it. */
static int round_settid_fork(int fresh)
{
    static volatile int w;
    volatile int *pw = &w;
    void *pg = NULL;
    if (fresh) {
        pg = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (pg == MAP_FAILED)
            return 0;
        pw = pg;
    }
    *pw = MARK;
    long pid = syscall(SYS_clone, CLONE_CHILD_SETTID | SIGCHLD, 0, 0, (long)pw, 0);
    if (pid == 0) {
        long tid = syscall(SYS_gettid);
        _exit(*pw == tid ? 7 : 8);
    }
    if (pid < 0)
        return 0;
    int st = 0;
    waitpid((pid_t)pid, &st, 0);
    int r = (WIFEXITED(st) && WEXITSTATUS(st) == 7 ? 1 : 0) | (*pw == MARK ? 2 : 0);
    if (pg != NULL)
        munmap(pg, 4096);
    return r;
}

static volatile int cb_seen, cb_self, cb_ready;
static char cstack[4096] __attribute__((aligned(16)));

/* The three settid flags together, as a threading library passes
 * them, with the maker's word and the child's word apart. The
 * child's first instruction loads its word, then it says who it is
 * and exits at once; the maker's word holds the id before the child
 * can run; at the child's exit the child's word is zeroed and
 * futex-woken (CLONE_CHILD_CLEARTID), which is how the maker knows
 * the child is gone before it makes the next. The child does not
 * wait on the maker: a shared "go" word the maker reset each round,
 * with a child of the round before still spinning on it, let the
 * children pile up and each spin against the next (60 s of 256
 * rounds on TCG); exiting at once, and the maker's futex on the
 * clear, keeps one child at a time on every kernel. */
static long bare_clone_all(volatile int *pw, volatile int *cw)
{
    long ret;
    register long r10 __asm__("r10") = (long)cw;         /* ctid */
    register long r8 __asm__("r8") = 0;                  /* tls */
    register long r12 __asm__("r12") = (long)&cb_seen;
    register long r13 __asm__("r13") = (long)&cb_self;
    register long r14 __asm__("r14") = (long)&cb_ready;
    __asm__ volatile(
        "syscall\n"
        "test %%rax, %%rax\n"
        "jnz 2f\n"
        "movl (%%r10), %%ecx\n"              /* the word, the first thing loaded */
        "movl %%ecx, (%%r12)\n"
        "mov $186, %%eax\n"                  /* gettid */
        "syscall\n"
        "movl %%eax, (%%r13)\n"
        "movl $1, (%%r14)\n"
        "mov $60, %%eax\n"                   /* exit: clears the word, wakes */
        "xor %%edi, %%edi\n"
        "syscall\n"
        "2:\n"
        : "=a"(ret)
        : "a"(56L), "D"((long)ALL_SETTID_FLAGS), "S"((long)(cstack + sizeof cstack)), "d"((long)pw),
          "r"(r10), "r"(r8), "r"(r12), "r"(r13), "r"(r14)
        : "rcx", "r11", "memory");
    return ret;
}

static int round_settid_combo(volatile int *pw, volatile int *cw)
{
    cb_seen = cb_self = -1;
    cb_ready = 0;
    long tid = bare_clone_all(pw, cw);
    if (tid <= 0)
        return 0;
    while (cb_ready == 0)
        __asm__ volatile("pause");
    int r = (cb_seen == tid && cb_self == tid ? 1 : 0) | (*pw == tid ? 2 : 0);
    /* The child's exit clears its word and wakes this futex; on a
     * kernel that honours CLONE_CHILD_SETTID the word is the id
     * until then, so this waits the child out. On one that does not,
     * the word was never written and stays 0, and the child, which
     * exits at once, is gone or going. The expected value is read
     * once into v and handed to the syscall, which checks the word
     * under the sleep queue's lock and answers EAGAIN if it has
     * moved: reading it twice (once here, once as the argument) let
     * the child's clear land between the two, so the wait could ask
     * to sleep on the value the clear had already left and sleep
     * past its own wake. */
    for (;;) {
        int v = *cw;
        if (v == 0)
            break;
        syscall(SYS_futex, cw, FUTEX_WAIT, v, NULL, NULL, 0);
    }
    return r | (*cw == 0 ? 4 : 0);
}

/* The word where no store can land: clone's answer, and the
 * children there are to collect. */
static void unwritable(const char *what, void *w)
{
    errno = 0;
    long pid = syscall(SYS_clone, CLONE_PARENT_SETTID | SIGCHLD, 0, w, 0, 0);
    int e = errno;
    if (pid == 0)
        _exit(0);
    int n = 0;
    while (waitpid(-1, NULL, 0) > 0)
        n++;
    printf("t: the tid word %s: clone answered %s, %d to collect\n", what,
           pid > 0 ? "a pid" : e == EFAULT ? "EFAULT" : e == EINVAL ? "EINVAL" : "another error", n);
}

int main(void)
{
    int n;
    setvbuf(stdout, NULL, _IOLBF, 0);

    static volatile int used;
    used = 1;
    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_thread(&used);
    printf("t: a new thread read its tid word at once, a page in use: its id in %d of %d\n", n, ROUNDS);

    n = 0;
    for (int i = 0; i < ROUNDS; i++) {
        void *pg = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (pg == MAP_FAILED)
            continue;
        n += round_thread(pg);
        munmap(pg, 4096);
    }
    printf("t: a new thread read its tid word at once, a fresh page: its id in %d of %d\n", n, ROUNDS);

    printf("t: the maker probed each new thread at once by its id: there in %d of %d\n", there, probes);

    int mine = 0, its = 0;
    for (int i = 0; i < FORKS; i++) {
        int r = round_fork();
        mine += r & 1;
        its += (r >> 1) & 1;
    }
    printf("t: a clone that copies memory: the caller's word is the pid in %d of %d, the child's copy unset in %d of %d\n",
           mine, FORKS, its, FORKS);

    static volatile int sw;
    sw = 1;
    n = 0;
    for (int i = 0; i < ROUNDS; i++)
        n += round_settid_thread(&sw);
    printf("t: a new thread with CLONE_CHILD_SETTID read its word at once: its id in %d of %d\n", n, ROUNDS);

    n = 0;
    int un = 0;
    for (int i = 0; i < FORKS; i++) {
        int r = round_settid_fork(0);
        n += (r >> 0) & 1;
        un += (r >> 1) & 1;
    }
    printf("t: a clone that copies memory with CLONE_CHILD_SETTID: the child's copy holds its tid in %d of %d, "
           "the caller's word unchanged in %d of %d\n", n, FORKS, un, FORKS);

    n = 0;
    un = 0;
    for (int i = 0; i < FORKS; i++) {
        int r = round_settid_fork(1);
        n += r & 1;
        un += (r >> 1) & 1;
    }
    printf("t: the same on a page fresh from mmap: the child's copy holds its tid in %d of %d, "
           "the caller's word unchanged in %d of %d\n", n, FORKS, un, FORKS);

    static volatile int pw2, cw2;
    int rd = 0, mk = 0, cl = 0;
    for (int i = 0; i < ROUNDS; i++) {
        int r = round_settid_combo(&pw2, &cw2);
        rd += r & 1;
        mk += (r >> 1) & 1;
        cl += (r >> 2) & 1;
    }
    printf("t: the three settid flags together: the child read its word at once in %d of %d, "
           "the maker's word the id in %d of %d, the child's word cleared at its exit in %d of %d\n",
           rd, ROUNDS, mk, ROUNDS, cl, ROUNDS);

    void *ro = mmap(NULL, 4096, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    unwritable("on a read-only page", ro);
    void *none = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    munmap(none, 4096);
    unwritable("where nothing is mapped", none);

    printf("t: done\n");
    for (;;)
        pause();
}
