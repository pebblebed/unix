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

    void *ro = mmap(NULL, 4096, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    unwritable("on a read-only page", ro);
    void *none = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    munmap(none, 4096);
    unwritable("where nothing is mapped", none);

    printf("t: done\n");
    for (;;)
        pause();
}
