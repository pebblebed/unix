/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Linux 6.12 range hints, copies and versioned clone arguments. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static long answer(long r) { return r == -1 ? -errno : r; }

#define SHOW(x) printf("t: " #x " %ld\n", answer(x))
#define A(...) syscall(SYS_fadvise64, __VA_ARGS__)
#define S(...) syscall(SYS_sync_file_range, __VA_ARGS__)
#define C(...) syscall(SYS_copy_file_range, __VA_ARGS__)
#define HIGH (1UL << 32)

static void ranges(void)
{
    int p[2], s[2];
    pipe(p);
    socketpair(AF_UNIX, SOCK_STREAM, 0, s);
    mount("tmpfs", "/mnt/a", "tmpfs", 0, NULL);
    mount("tmpfs", "/mnt/b", "tmpfs", 0, NULL);
    chdir("/mnt/a");
    mkfifo("fifo", 0600);
    int fifo = open("fifo", O_RDWR | O_NONBLOCK);
    int a = open("a", O_RDWR | O_CREAT, 0600);
    int b = open("b", O_RDWR | O_CREAT, 0600);
    int d = open(".", O_RDONLY);
    int rd = open("a", O_RDONLY), wr = open("a", O_WRONLY);
    int ap = open("b", O_WRONLY | O_APPEND);
    int dev = open("/dev/null", O_RDWR);
    int other = open("/mnt/b/x", O_RDWR | O_CREAT, 0600);
    int root = open("/bin/hello", O_RDONLY);
    int path = open("a", O_PATH);
    int fds[] = {a, d, p[0], fifo, s[0], dev, path, -1};
    for (unsigned i = 0; i < sizeof fds / sizeof *fds; i++) {
        int f = fds[i];
        printf("t: kind %u advice %ld %ld sync %ld %ld copy %ld %ld\n", i,
               answer(A(f, 0, 1, 0)), answer(A(f, 0, -1L, 7)),
               answer(S(f, 0, 1, 7)), answer(S(f, -1L, 1, 8)),
               answer(C(f, 0, b, 0, 0, 0)), answer(C(a, 0, f, 0, 0, 0)));
    }
    for (int i = 0; i <= 8; i++)
        printf("t: %d advice %ld sync %ld\n", i, answer(A(a, 0, 0, i)), answer(S(b, 0, 0, i)));
    SHOW(A(a, -1L, 1, 1));
    SHOW(A(a, 0, -1L, 1));
    SHOW(A(a | HIGH, 0, 0, HIGH | 5));
    SHOW(S(a | HIGH, 1, 1, HIGH | 7));
    SHOW(S(a, -1L, 2, 0));
    SHOW(S(a, 10, -1L, 0));
    SHOW(S(a, LONG_MAX, 1, 2));
    SHOW(S(-1, 0, 0, 8));
    SHOW(C(a, 0, b, 0, 1, 1));
    SHOW(C(-1, 1, b, 0, 1, 1));
    SHOW(C(a, 1, -1, 0, 1, 0));
    SHOW(C(a, 1, b, 0, 1, 0));
    SHOW(C(a, 1, b, 0, 1, 1));
    SHOW(C(wr, 1, b, 0, 1, 0));
    SHOW(C(d, 0, b, 0, 0, 1));
    SHOW(C(a, 0, b, 1, 1, 0));
    SHOW(C(wr, 0, b, 0, 1, 0));
    SHOW(C(a, 0, rd, 0, 1, 0));
    SHOW(C(a, 0, ap, 0, 1, 0));
    SHOW(C(root, 0, b, 0, 1, 0));
    char buf[1300], got[1300] = {0};
    for (unsigned i = 0; i < sizeof buf; i++)
        buf[i] = 'a' + i % 23;
    SHOW(write(a, buf, sizeof buf));
    off_t x = -1, y = 2;
    SHOW(C(a, &x, b, 0, 1, 0));
    SHOW(C(a, 0, b, &x, 1, 0));
    x = -2;
    SHOW(C(a, &x, b, 0, 1, 0));
    SHOW(C(a, 0, b, &x, 1, 0));
    SHOW(C(a, &x, b, 0, 0, 0));
    x = 1;
    SHOW(C(a, &x, a, &y, 4, 0));
    SHOW(C(a, &x, a, &y, 0, 0));
    SHOW(C(a, &x, other, 0, 1, 0));
    SHOW(C(a, &x, b, &y, 2000, 0));
    printf("t: offsets %ld %ld pos %ld %ld\n", x, y, lseek(a, 0, SEEK_CUR), lseek(b, 0, SEEK_CUR));
    SHOW(pread(b, got, sizeof got, 2));
    SHOW(!!memcmp(got, buf + 1, sizeof buf - 1));
    lseek(a, 0, SEEK_SET);
    SHOW(C(a | HIGH, 0, b | HIGH, 0, 500, HIGH));
    x = 100;
    SHOW(C(a, &x, b, 0, 4, 0));
    SHOW(C(a, 0, b, &x, 7, 0));
    printf("t: mixed %ld %ld %ld\n", x, lseek(a, 0, SEEK_CUR), lseek(b, 0, SEEK_CUR));
    y = 800;
    SHOW(C(a, &x, a, &y, 20, 0));
    /* The input word can be read, but updating it must fault. */
    static const off_t readonly = 0;
    SHOW(C(a, &readonly, b, 0, 2, 0));
    SHOW(C(a, 0, b, &readonly, 2, 0));
    SHOW(C(a, &readonly, b, 0, 0, 0));
    SHOW(C(a, 0, other, 0, 0, 0));
    SHOW(C(a, 0, d, 0, 1, 0));
    SHOW(C(a, 0, b, 0, -1L, 0));
    x = 1290;
    y = 1300;
    SHOW(C(a, &x, a, &y, 30, 0));
    printf("t: adjacent %ld %ld\n", x, y);
}

static unsigned long args[512];

static void attempt(const char *label, unsigned long *p, size_t n)
{
    long r = syscall(SYS_clone3, p, n);
    if (!r)
        _exit(42);
    long v = answer(r);
    if (r > 0) {
        int st;
        v = waitpid(r, &st, 0) == r ? WEXITSTATUS(st) : -errno;
    }
    printf("t: clone %s %ld\n", label, v);
}

#define TRY(i, val) do { args[i] = (val); attempt(#i "/" #val, args, 88); args[i] = 0; } while (0)

/* A child on a fresh stack cannot return through libc. Check its
 * initial RSP and FS base before any stack or libc access. */
static void stack_tls(void)
{
    static _Alignas(16) char stack[4096];
    static unsigned long tls = 123;
    unsigned long a[8] = {
        [0] = CLONE_VM | CLONE_VFORK | CLONE_SETTLS, [4] = SIGCHLD,
        [5] = (unsigned long)stack, [6] = sizeof stack, [7] = (unsigned long)&tls
    };
    long r;
    __asm__ volatile(
        "syscall\n"
        "test %%rax, %%rax\n"
        "jnz 2f\n"
        "xor %%edi, %%edi\n"
        "cmp %%rdx, %%rsp\n"
        "jne 1f\n"
        "cmpq $123, %%fs:0\n"
        "sete %%dil\n"
        "1: mov $60, %%eax\n"
        "syscall\n"
        "2:\n"
        : "=a"(r)
        : "a"(SYS_clone3), "D"(a), "S"(sizeof a), "d"(stack + sizeof stack)
        : "rcx", "r11", "cc", "memory");
    int st = 0;
    if (r > 0)
        waitpid(r, &st, 0);
    printf("t: stack and tls %d\n", WIFEXITED(st) && WEXITSTATUS(st) == 1);
}

static void caught(int sig) { (void)sig; }

static void dispositions(void)
{
    /* CLEAR_SIGHAND resets a caught signal and preserves SIG_IGN. */
    unsigned long a[8] = { [0] = HIGH, [4] = SIGCHLD };
    signal(SIGUSR1, caught);
    signal(SIGUSR2, SIG_IGN);
    long r = syscall(SYS_clone3, a, sizeof a);
    if (!r)
        _exit(signal(SIGUSR1, SIG_DFL) == SIG_DFL &&
              signal(SIGUSR2, SIG_DFL) == SIG_IGN);
    int st = 0;
    if (r > 0)
        waitpid(r, &st, 0);
    printf("t: dispositions %d %d\n", WEXITSTATUS(st), signal(SIGUSR1, SIG_DFL) == caught);
}

static void clones(void)
{
    args[4] = SIGCHLD;
    attempt("short", args, 63);
    attempt("long", args, 4097);
    attempt("bad", NULL, 64);
    attempt("v0", args, 64);
    attempt("v1", args, 80);
    attempt("extended", args, 4096);
    args[100] = 1;
    attempt("tail", args, 4096);
    args[100] = 0;
    TRY(0, 1UL << 63);
    TRY(0, 17);
    TRY(0, CLONE_NEWNS | CLONE_FS);
    TRY(0, 0x1000 | CLONE_DETACHED);
    TRY(0, 0x200000000UL | 0x8000000000000000UL);
    TRY(0, CLONE_THREAD | CLONE_SIGHAND | CLONE_VM);
    TRY(0, CLONE_SIGHAND);
    TRY(0, HIGH | CLONE_SIGHAND | CLONE_VM);
    TRY(5, 4096);
    TRY(6, 4096);
    TRY(9, 1);
    int tid = 0;
    args[8] = (unsigned long)&tid;
    attempt("tid pointer alone", args, 88);
    TRY(9, 1);
    TRY(9, 33);
    args[8] = 0;
    TRY(4, 65);
    args[4] = SIGCHLD;
    args[0] = CLONE_PARENT_SETTID | CLONE_CHILD_SETTID;
    args[2] = args[3] = (unsigned long)&tid;
    long r = syscall(SYS_clone3, args, 88);
    if (!r)
        _exit(tid == getpid());
    int st = 0;
    if (r > 0)
        waitpid(r, &st, 0);
    printf("t: parent %d child %d\n", r > 0 && tid == r, WEXITSTATUS(st));
}

int main(void)
{
    ranges();
    clones();
    stack_tls();
    dispositions();
    puts("t: done");
    fflush(stdout);
    pause();
}
