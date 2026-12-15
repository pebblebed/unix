/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of a running program holding its executable's vnode
 * (Linear PEB-1121 and PEB-1198, syscall/ABI.md, umount2 and execve). Hosted C
 * against musl 1.2.5, run as init on the reference kernel and on this
 * one; no typed input.
 *
 * Copies itself onto a fresh tmpfs at /mnt/a and execs that copy in
 * helper modes (no open descriptor on /mnt/a, cwd is "/"):
 *   1. Running program: umount2 answers EBUSY; ETXTBSY probes
 *      (O_WRONLY, O_RDWR, O_RDONLY|O_TRUNC, truncate, and execve while
 *      open for writing) are compared. O_RDONLY succeeds. After
 *      exit, write-open/truncate and umount2 answer 0.
 *   2. Unlinked while running: unlink succeeds, umount2 stays EBUSY
 *      until the program exits, then 0.
 *   3. Exec away from the mount: running on /mnt/a is EBUSY; once the
 *      program execs /bin/t_execimg (initramfs) and stays alive,
 *      umount2 answers 0.
 *   4. Forked child outliving its parent: parent running from /mnt/a
 *      forks and exits (reaped); while child runs, umount2 is EBUSY;
 *      after child exits (reaped by init), 0.
 *   5. vfork child exec'ing from the mount while parent is from
 *      initramfs: EBUSY while child runs, 0 after it exits.
 *   6. CLONE_VM sibling group (without CLONE_THREAD) outliving the
 *      first group: first exits and is reaped while sibling runs on
 *      the shared mm -> EBUSY; after sibling exits, 0.
 *   7. Unmount straight after wait4 returns for the last holder:
 *      WAIT_ROUNDS rounds (half blocking wait4, half WNOHANG polling
 *      for cross-CPU races), must be 0 every time. */
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define D "/mnt/a"
#define PROG D "/prog"
#define FD_READY 10
#define FD_GO    11
#define WAIT_ROUNDS 200

static const char *en(int e)
{
    static char other[24];
    switch (e) {
    case 0: return "0";
    case ENOENT: return "ENOENT";
    case EEXIST: return "EEXIST";
    case ENOTDIR: return "ENOTDIR";
    case EINVAL: return "EINVAL";
    case EBUSY: return "EBUSY";
    case ENOEXEC: return "ENOEXEC";
    case ETXTBSY: return "ETXTBSY";
    case ENOSPC: return "ENOSPC";
    case EAGAIN: return "EAGAIN";
    case EROFS: return "EROFS";
    case ENOMEM: return "ENOMEM";
    case EISDIR: return "EISDIR";
    case EBADF: return "EBADF";
    case EACCES: return "EACCES";
    case EPERM: return "EPERM";
    default:
        snprintf(other, sizeof other, "errno %d", e);
        return other;
    }
}

static const char *res(long r) { return r < 0 ? en(errno) : "0"; }

static const char *op(const char *path, int flags)
{
    int fd = open(path, flags, 0755);
    if (fd < 0)
        return en(errno);
    close(fd);
    return "0";
}

/* Raw syscall for the CLONE_VM sibling (shares TLS with its maker). */
static long sc(long n, long a, long b, long c, long d, long e, long f)
{
    long r;
    register long r10 __asm__("r10") = d, r8 __asm__("r8") = e, r9 __asm__("r9") = f;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                     : "rcx", "r11", "memory");
    return r;
}

static int vm_child_ready;
static char vm_stack[16384] __attribute__((aligned(16)));

void execimg_vm_child(void)
{
    char b = 0;
    __atomic_store_n(&vm_child_ready, 1, __ATOMIC_RELEASE);
    sc(SYS_read, FD_GO, (long)&b, 1, 0, 0, 0);
    sc(SYS_exit_group, 0, 0, 0, 0, 0, 0);
}

long execimg_clone(unsigned long flags, void *stack);
__asm__(
    ".text\n"
    ".globl execimg_clone\n"
    "execimg_clone:\n"
    "    xorl %edx, %edx\n"
    "    xorl %r10d, %r10d\n"
    "    xorl %r8d, %r8d\n"
    "    movl $56, %eax\n"
    "    syscall\n"
    "    testq %rax, %rax\n"
    "    jz 1f\n"
    "    ret\n"
    "1:  xorl %ebp, %ebp\n"
    "    call execimg_vm_child\n"
    "    hlt\n");

static void read_exact(int fd, void *buf, size_t n)
{
    uint8_t *p = buf;
    size_t got = 0;
    while (got < n) {
        ssize_t k = read(fd, p + got, n - got);
        if (k <= 0)
            break;
        got += (size_t)k;
    }
}

static void write_exact(int fd, const void *buf, size_t n)
{
    const uint8_t *p = buf;
    size_t sent = 0;
    while (sent < n) {
        ssize_t k = write(fd, p + sent, n - sent);
        if (k <= 0)
            break;
        sent += (size_t)k;
    }
}

/* --- Helper modes (run as /mnt/a/prog or /bin/t_execimg) ------------ */

static int run_helper(const char *mode)
{
    char b = 'R';
    if (strcmp(mode, "exit") == 0)
        return 0;
    if (strcmp(mode, "hold") == 0) {
        write_exact(FD_READY, &b, 1);
        read_exact(FD_GO, &b, 1);
        return 0;
    }
    if (strcmp(mode, "execaway") == 0) {
        write_exact(FD_READY, &b, 1);
        read_exact(FD_GO, &b, 1);
        execl("/bin/t_execimg", "t_execimg", "hold", (char *)NULL);
        _exit(127);
    }
    if (strcmp(mode, "forkchild") == 0) {
        int syncp[2];
        if (pipe(syncp) != 0)
            _exit(2);
        pid_t child = fork();
        if (child < 0)
            _exit(3);
        if (child == 0) {
            close(syncp[0]);
            write_exact(syncp[1], &b, 1);
            close(syncp[1]);
            close(FD_READY);
            read_exact(FD_GO, &b, 1);
            _exit(0);
        }
        close(syncp[1]);
        read_exact(syncp[0], &b, 1);
        close(syncp[0]);
        int32_t cpid = (int32_t)child;
        write_exact(FD_READY, &cpid, sizeof cpid);
        close(FD_READY);
        close(FD_GO);
        _exit(0);
    }
    if (strcmp(mode, "clonevm") == 0) {
        long sib = execimg_clone(CLONE_VM | SIGCHLD, vm_stack + sizeof vm_stack);
        if (sib <= 0)
            sc(SYS_exit_group, 4, 0, 0, 0, 0, 0);
        while (__atomic_load_n(&vm_child_ready, __ATOMIC_ACQUIRE) == 0)
            sc(SYS_sched_yield, 0, 0, 0, 0, 0, 0);
        int32_t spid = (int32_t)sib;
        sc(SYS_write, FD_READY, (long)&spid, (long)sizeof spid, 0, 0, 0);
        sc(SYS_exit_group, 0, 0, 0, 0, 0, 0);
    }
    return 126;
}

/* --- Init test harness ---------------------------------------------- */

static uint8_t self_buf[262144];
static size_t self_len;
static uint8_t hello_buf[65536];
static size_t hello_len;

static size_t load_file(const char *path, uint8_t *dst, size_t cap)
{
    int fd = open(path, O_RDONLY);
    if (fd < 0)
        return 0;
    size_t n = 0;
    while (n < cap) {
        ssize_t k = read(fd, dst + n, cap - n);
        if (k <= 0)
            break;
        n += (size_t)k;
    }
    close(fd);
    return n;
}

static int mount_with(const char *dst, const uint8_t *data, size_t len)
{
    if (mount("tmpfs", D, "tmpfs", 0, "size=4m") != 0)
        return -1;
    int fd = open(dst, O_WRONLY | O_CREAT | O_TRUNC, 0755);
    if (fd < 0)
        return -1;
    write_exact(fd, data, len);
    close(fd);
    return 0;
}

static pid_t spawn_helper(const char *path, const char *mode, int ready[2], int go[2])
{
    pipe(ready);
    pipe(go);
    pid_t pid = fork();
    if (pid == 0) {
        dup2(ready[1], FD_READY);
        dup2(go[0], FD_GO);
        close(ready[0]);
        close(ready[1]);
        close(go[0]);
        close(go[1]);
        execl(path, "prog", mode, (char *)NULL);
        _exit(127);
    }
    close(ready[1]);
    close(go[0]);
    return pid;
}

static const char *try_exec(int inherited)
{
    int errp[2];
    pipe(errp);
    pid_t ep = fork();
    if (ep == 0) {
        close(errp[0]);
        if (inherited >= 0)
            close(inherited);
        execl(PROG, "prog", "exit", (char *)NULL);
        int e = errno;
        write_exact(errp[1], &e, sizeof e);
        _exit(127);
    }
    close(errp[1]);
    int exec_err = 0;
    ssize_t ek = read(errp[0], &exec_err, sizeof exec_err);
    close(errp[0]);
    waitpid(ep, NULL, 0);
    return ek == (ssize_t)sizeof exec_err ? en(exec_err) : "0";
}

static void case_running_and_etxtbsy(void)
{
    mount_with(PROG, self_buf, self_len);

    int wfd = open(PROG, O_WRONLY);
    int alias = dup(wfd);
    int other = open(PROG, O_RDWR);
    printf("t: two writers: ftruncate %s\n", res(ftruncate(other, self_len)));
    close(other);
    close(wfd);
    printf("t: writer open: execve %s\n", try_exec(alias));
    chmod(PROG, 0644);
    printf("t: writer open, no execute bits: execve %s\n", try_exec(alias));
    chmod(PROG, 0755);
    close(alias);

    /* Keep the read-only description across a rewrite and exec. */
    int rd = open(PROG, O_RDONLY | O_TRUNC);
    printf("t: empty image: execve %s\n", try_exec(-1));
    wfd = open(PROG, O_RDWR);
    printf("t: after failed exec: rewrite %s\n", res(wfd));
    write_exact(wfd, self_buf, self_len);
    close(wfd);
    printf("t: reader after O_TRUNC: execve %s\n", try_exec(-1));
    close(rd);

    /* Start a program running from PROG. */
    int ready[2], go[2];
    pid_t pid = spawn_helper(PROG, "hold", ready, go);
    char b = 0;
    read_exact(ready[0], &b, 1);

    /* Read-only open of a running program must succeed on both kernels. */
    printf("t: running: open O_RDONLY %s\n", op(PROG, O_RDONLY));

    printf("t: running: open O_WRONLY %s\n", op(PROG, O_WRONLY));
    printf("t: running: open O_RDWR %s\n", op(PROG, O_RDWR));
    printf("t: running: open O_RDONLY|O_TRUNC %s\n", op(PROG, O_RDONLY | O_TRUNC));
    printf("t: running: truncate %s\n", res(truncate(PROG, 0)));

    printf("t: running: negative truncate %s\n", res(truncate(PROG, -1)));
    printf("t: running: O_PATH|O_TRUNC %s\n", op(PROG, O_PATH | O_TRUNC));
    rd = open(PROG, O_RDONLY);
    printf("t: running: ftruncate reader %s\n", res(ftruncate(rd, 0)));
    close(rd);
    int dir = open(D, O_RDONLY | O_DIRECTORY);
    int fd = openat(dir, "prog", O_RDONLY | O_TRUNC);
    printf("t: running: openat O_RDONLY|O_TRUNC %s\n", res(fd));
    if (fd >= 0)
        close(fd);
    close(dir);
    printf("t: running: remount ro %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    printf("t: running ro: write %s, read-trunc %s, truncate %s\n",
           op(PROG, O_WRONLY), op(PROG, O_RDONLY | O_TRUNC), res(truncate(PROG, 0)));
    printf("t: directory ro: write %s, read-trunc %s, truncate %s\n",
           op(D, O_WRONLY), op(D, O_RDONLY | O_TRUNC), res(truncate(D, 0)));
    printf("t: running: remount rw %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, 0)));

    /* Unmount under the running program: EBUSY. */
    long u1 = umount2(D, 0);
    printf("t: running: umount %s\n", res(u1));

    /* Let the program exit and reap it. */
    write_exact(go[1], &b, 1);
    int ws = 0;
    waitpid(pid, &ws, 0);
    close(ready[0]);
    close(go[1]);

    /* After exit: write-open, truncate, and unmount must all succeed.
     * Guard against u1 == 0 on unfixed kernels so the next cases start clean. */
    if (u1 != 0) {
        printf("t: after exit: open O_WRONLY %s, O_RDWR %s, O_RDONLY|O_TRUNC %s, truncate %s\n",
               op(PROG, O_WRONLY), op(PROG, O_RDWR), op(PROG, O_RDONLY | O_TRUNC), res(truncate(PROG, 0)));
        printf("t: after exit: umount %s\n", res(umount2(D, 0)));
    } else {
        printf("t: after exit: already unmounted while running\n");
    }
}

static void case_unlinked(void)
{
    mount_with(PROG, self_buf, self_len);
    int ready[2], go[2];
    pid_t pid = spawn_helper(PROG, "hold", ready, go);
    char b = 0;
    read_exact(ready[0], &b, 1);

    printf("t: running: hard link %s\n", res(link(PROG, D "/alias")));
    printf("t: hard link: write %s\n", op(D "/alias", O_WRONLY));
    unlink(D "/alias");
    printf("t: running: rename %s\n", res(rename(PROG, D "/moved")));
    printf("t: renamed running: write %s\n", op(D "/moved", O_WRONLY));
    printf("t: unlinked running: unlink %s\n", res(unlink(D "/moved")));
    printf("t: new file at old name: write %s\n", op(PROG, O_CREAT | O_WRONLY));
    long u1 = umount2(D, 0);
    printf("t: unlinked running: umount %s\n", res(u1));

    write_exact(go[1], &b, 1);
    waitpid(pid, NULL, 0);
    close(ready[0]);
    close(go[1]);
    if (u1 != 0)
        printf("t: unlinked after exit: umount %s\n", res(umount2(D, 0)));
}

static void case_exec_away(void)
{
    mount_with(PROG, self_buf, self_len);
    int ready[2], go[2];
    pid_t pid = spawn_helper(PROG, "execaway", ready, go);
    char b = 0;
    read_exact(ready[0], &b, 1);

    long u1 = umount2(D, 0);
    printf("t: before exec away: umount %s\n", res(u1));

    /* Tell child to exec /bin/t_execimg (on initramfs) and wait for it
     * to signal ready again while still running. */
    write_exact(go[1], &b, 1);
    read_exact(ready[0], &b, 1);
    printf("t: after exec away (still running): write %s\n", op(PROG, O_WRONLY));
    if (u1 != 0)
        printf("t: after exec away (still running): umount %s\n", res(umount2(D, 0)));

    write_exact(go[1], &b, 1);
    int ws = 0;
    waitpid(pid, &ws, 0);
    close(ready[0]);
    close(go[1]);
    printf("t: exec away child exited: %d\n", WIFEXITED(ws) ? WEXITSTATUS(ws) : -1);
}

static void case_fork_outlives(void)
{
    mount_with(PROG, self_buf, self_len);
    int ready[2], go[2];
    pid_t p1 = spawn_helper(PROG, "forkchild", ready, go);
    int32_t cpid = 0;
    read_exact(ready[0], &cpid, sizeof cpid);
    waitpid(p1, NULL, 0);

    printf("t: fork parent exited: write %s\n", op(PROG, O_WRONLY));
    long u1 = umount2(D, 0);
    printf("t: fork parent exited, child running: umount %s\n", res(u1));

    char b = 'G';
    write_exact(go[1], &b, 1);
    int ws = 0;
    pid_t w = waitpid((pid_t)cpid, &ws, 0);
    close(ready[0]);
    close(go[1]);
    printf("t: fork child reaped %d status %d\n", w == (pid_t)cpid, WIFEXITED(ws) ? WEXITSTATUS(ws) : -1);
    if (u1 != 0)
        printf("t: fork child exited: umount %s\n", res(umount2(D, 0)));
}

static void case_vfork_exec(void)
{
    mount_with(PROG, self_buf, self_len);
    int ready[2], go[2];
    pipe(ready);
    pipe(go);
    pid_t pid = vfork();
    if (pid == 0) {
        dup2(ready[1], FD_READY);
        dup2(go[0], FD_GO);
        close(ready[0]);
        close(ready[1]);
        close(go[0]);
        close(go[1]);
        execl(PROG, "prog", "hold", (char *)NULL);
        _exit(127);
    }
    close(ready[1]);
    close(go[0]);
    char b = 0;
    read_exact(ready[0], &b, 1);

    long u1 = umount2(D, 0);
    printf("t: vfork child on mount: umount %s\n", res(u1));

    write_exact(go[1], &b, 1);
    int ws = 0;
    waitpid(pid, &ws, 0);
    close(ready[0]);
    close(go[1]);
    if (u1 != 0)
        printf("t: vfork child exited: umount %s\n", res(umount2(D, 0)));
}

static void case_clone_vm_outlives(void)
{
    mount_with(PROG, self_buf, self_len);
    int ready[2], go[2];
    pid_t p1 = spawn_helper(PROG, "clonevm", ready, go);
    int32_t spid = 0;
    read_exact(ready[0], &spid, sizeof spid);
    waitpid(p1, NULL, 0);

    printf("t: clone_vm first exited: write %s\n", op(PROG, O_WRONLY));
    long u1 = umount2(D, 0);
    printf("t: clone_vm first exited, sibling running: umount %s\n", res(u1));

    char b = 'G';
    write_exact(go[1], &b, 1);
    int ws = 0;
    pid_t w = waitpid((pid_t)spid, &ws, 0);
    close(ready[0]);
    close(go[1]);
    printf("t: clone_vm sibling reaped %d status %d\n", w == (pid_t)spid, WIFEXITED(ws) ? WEXITSTATUS(ws) : -1);
    if (u1 != 0)
        printf("t: clone_vm sibling exited: umount %s\n", res(umount2(D, 0)));
}

static void case_wait4_race(void)
{
    int devnull = open("/dev/null", O_WRONLY);
    int ok = 0, exited7 = 0;
    for (int i = 0; i < WAIT_ROUNDS; i++) {
        mount_with(D "/h", hello_buf, hello_len);
        pid_t pid = fork();
        if (pid == 0) {
            dup2(devnull, 1);
            close(devnull);
            execl(D "/h", "h", (char *)NULL);
            _exit(127);
        }
        int ws = 0;
        if (i < WAIT_ROUNDS / 2) {
            wait4(pid, &ws, 0, NULL);
        } else {
            while (wait4(pid, &ws, WNOHANG, NULL) != pid)
                for (volatile int k = 0; k < 500; k++)
                    ;
        }
        long u = umount2(D, 0);
        if (u == 0) {
            ok++;
        } else {
            while (umount2(D, 0) != 0)
                sched_yield();
        }
        if (WIFEXITED(ws) && WEXITSTATUS(ws) == 7)
            exited7++;
    }
    close(devnull);
    printf("t: wait4 then umount: %d of %d ok, %d exited 7\n", ok, WAIT_ROUNDS, exited7);
}

int main(int argc, char **argv)
{
    if (argc > 1)
        return run_helper(argv[1]);

    setvbuf(stdout, NULL, _IONBF, 0);
    self_len = load_file("/bin/t_execimg", self_buf, sizeof self_buf);
    hello_len = load_file("/bin/hello", hello_buf, sizeof hello_buf);
    if (self_len == 0 || hello_len == 0) {
        printf("t: load failed (%zu, %zu)\n", self_len, hello_len);
        for (;;)
            pause();
    }

    case_running_and_etxtbsy();
    case_unlinked();
    case_exec_away();
    case_fork_outlives();
    case_vfork_exec();
    case_clone_vm_outlives();
    case_wait4_race();

    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
