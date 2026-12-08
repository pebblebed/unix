/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Copy-on-write (PLAN.md, item 9), for the differential harness
 * (test/diff): fork shares the parent's pages and a write on either
 * side is private to it. Data, bss, heap, an anonymous mapping and
 * the stack are written on both sides and read back, with and without
 * an exec in the child; a page is written by the kernel (a read into
 * it) while shared; a shared page is protected read-only and writable
 * again; a grandchild makes three sharers; and a run of forks whose
 * children write and exit leaves the parent's pages its own. Every
 * line is computed before it is printed, and a child's lines are out
 * before its parent, which waits for it, prints. */
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

#define PAGE 4096

static int data = 1;                    /* .data */
static char bss[3 * PAGE];              /* .bss, three pages */

static int wait_for(pid_t c)
{
    int st = -1;
    pid_t r = waitpid(c, &st, 0);
    return r == c && WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

/* The exec'd child: a new image, so its data is the file's again. */
static int exec_child(void)
{
    int d = data, b = bss[PAGE];
    printf("t: after exec: data %d bss %d\n", d, b);
    return 7;
}

int main(int argc, char **argv)
{
    if (argc > 1 && strcmp(argv[1], "child") == 0)
        return exec_child();
    setvbuf(stdout, NULL, _IOLBF, 0);

    int stack = 2;
    char *heap = malloc(2 * PAGE);
    char *map = mmap(NULL, 4 * PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    heap[0] = 3; heap[PAGE + 7] = 4;
    map[0] = 5; map[PAGE] = 6;
    bss[0] = 7; bss[2 * PAGE] = 8;

    /* both sides write, each reads its own back */
    pid_t c = fork();
    if (c == 0) {
        int a = data, b = stack, h0 = heap[0], h1 = heap[PAGE + 7], m0 = map[0], m1 = map[PAGE], b0 = bss[0],
            b2 = bss[2 * PAGE];
        printf("t: child sees %d %d %d %d %d %d %d %d\n", a, b, h0, h1, m0, m1, b0, b2);
        data = 11; stack = 12; heap[0] = 13; heap[PAGE + 7] = 14; map[0] = 15; map[PAGE] = 16; bss[0] = 17;
        bss[2 * PAGE] = 18;
        a = data; b = stack; h0 = heap[0]; h1 = heap[PAGE + 7]; m0 = map[0]; m1 = map[PAGE]; b0 = bss[0];
        b2 = bss[2 * PAGE];
        printf("t: child wrote %d %d %d %d %d %d %d %d\n", a, b, h0, h1, m0, m1, b0, b2);
        _exit(stack == 12 ? 3 : 1);
    }
    data = 21; stack = 22; heap[0] = 23; heap[PAGE + 7] = 24; map[0] = 25; map[PAGE] = 26; bss[0] = 27;
    bss[2 * PAGE] = 28;
    int code = wait_for(c);
    {
        int a = data, b = stack, h0 = heap[0], h1 = heap[PAGE + 7], m0 = map[0], m1 = map[PAGE], b0 = bss[0],
            b2 = bss[2 * PAGE];
        printf("t: parent kept %d %d %d %d %d %d %d %d child %d\n", a, b, h0, h1, m0, m1, b0, b2, code);
    }

    /* the child writes while the parent only waits: the parent's pages
     * are untouched, and its next write is to a page it alone holds */
    c = fork();
    if (c == 0) {
        memset(map, 31, 4 * PAGE);
        memset(bss, 32, sizeof bss);
        int m3 = map[3 * PAGE + 5], b1 = bss[PAGE + 9];
        printf("t: child filled %d %d\n", m3, b1);
        _exit(4);
    }
    code = wait_for(c);
    {
        int m0 = map[0], m3 = map[3 * PAGE + 5], b1 = bss[PAGE + 9];
        map[3 * PAGE + 5] = 33;
        int m3b = map[3 * PAGE + 5];
        printf("t: parent after the child's fill %d %d %d then %d child %d\n", m0, m3, b1, m3b, code);
    }

    /* fork and exec: the child's image is new, the parent's pages stay */
    c = fork();
    if (c == 0) {
        execl("/bin/t_cow", "t_cow", "child", (char *)0);
        _exit(9);
    }
    code = wait_for(c);
    {
        int a = data, h0 = heap[0];
        data = 41;
        int a2 = data;
        printf("t: parent after the exec %d %d then %d child %d\n", a, h0, a2, code);
    }

    /* the kernel writes a shared page: a read into it, on both sides */
    int pfd[2], back[2];
    int pr = pipe(pfd), br = pipe(back);
    memset(map + 2 * PAGE, 50, PAGE);
    c = fork();
    if (c == 0) {
        char got = 0;
        long n = read(pfd[0], map + 2 * PAGE + 100, 4);       /* the kernel's write, to a page still shared */
        int k0 = map[2 * PAGE + 100], k3 = map[2 * PAGE + 103], k4 = map[2 * PAGE + 104];
        printf("t: child read %ld into a shared page: %d %d %d\n", n, k0, k3, k4);
        n = write(back[1], "k", 1);
        (void)got;
        _exit(n == 1 ? 5 : 1);
    }
    long wn = write(pfd[1], "\x3c\x3d\x3e\x3f", 4);
    char ack = 0;
    long rn = read(back[0], &ack, 1);
    long sn = write(pfd[1], "\x46\x47", 2);
    long pn = read(pfd[0], map + 2 * PAGE + 200, 2);          /* the same page, the parent's side */
    code = wait_for(c);
    {
        int k0 = map[2 * PAGE + 100], p0 = map[2 * PAGE + 200], p1 = map[2 * PAGE + 201];
        printf("t: pipes %d %d wrote %ld %ld read %ld %ld: parent's page %d %d %d child %d\n", pr, br, wn, sn, rn, pn,
               k0, p0, p1, code);
    }

    /* a shared page made read-only and writable again is still private on a write */
    map[PAGE] = 60;
    c = fork();
    if (c == 0) {
        int r1 = mprotect(map + PAGE, PAGE, PROT_READ);
        int r2 = mprotect(map + PAGE, PAGE, PROT_READ | PROT_WRITE);
        map[PAGE] = 61;
        int v = map[PAGE];
        printf("t: child mprotect %d %d wrote %d\n", r1, r2, v);
        _exit(6);
    }
    code = wait_for(c);
    {
        int r1 = mprotect(map + PAGE, PAGE, PROT_READ);
        int v0 = map[PAGE];
        int r2 = mprotect(map + PAGE, PAGE, PROT_READ | PROT_WRITE);
        map[PAGE] = 62;
        int v1 = map[PAGE];
        printf("t: parent mprotect %d %d kept %d wrote %d child %d\n", r1, r2, v0, v1, code);
    }

    /* three sharers: a grandchild */
    bss[PAGE] = 70;
    c = fork();
    if (c == 0) {
        pid_t g = fork();
        if (g == 0) {
            int v = bss[PAGE];
            bss[PAGE] = 72;
            int w = bss[PAGE];
            printf("t: grandchild saw %d wrote %d\n", v, w);
            _exit(8);
        }
        int gc = wait_for(g);
        int v = bss[PAGE];
        bss[PAGE] = 71;
        int w = bss[PAGE];
        printf("t: child saw %d wrote %d grandchild %d\n", v, w, gc);
        _exit(7);
    }
    code = wait_for(c);
    {
        int v = bss[PAGE];
        printf("t: parent saw %d child %d\n", v, code);
    }

    /* a run of forks: each child writes every page it shares and exits */
    int sum = 0;
    for (int i = 0; i < 12; i++) {
        heap[0] = (char)i;
        c = fork();
        if (c == 0) {
            int v = heap[0];
            memset(map, 80 + i, 4 * PAGE);
            memset(bss, 80 + i, sizeof bss);
            heap[0] = 99;
            _exit(v == i ? 20 + i : 1);
        }
        sum += wait_for(c);
    }
    {
        int h0 = heap[0], m0 = map[0], b1 = bss[PAGE];
        printf("t: twelve forks: codes sum %d parent kept %d %d %d\n", sum, h0, m0, b1);
    }

    /* a write to a page the program made read-only is still refused */
    c = fork();
    if (c == 0) {
        int r = mprotect(map, PAGE, PROT_READ);
        (void)r;
        map[0] = 1;                                           /* SIGSEGV */
        _exit(0);
    }
    {
        int st = -1;
        pid_t r = waitpid(c, &st, 0);
        int sig = r == c && WIFSIGNALED(st) ? WTERMSIG(st) : -1;
        int m0 = map[0];
        printf("t: write to a read-only shared page: signal %d is SIGSEGV %d parent kept %d\n", sig, sig == SIGSEGV,
               m0);
    }
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
