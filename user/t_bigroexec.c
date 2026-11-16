/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md; PLAN.md,
 * n1k2): execve of user/t_bigro.c, whose read-only segment is 20 MB
 * of file bytes. Hosted C against musl 1.2.5, run as init. A child
 * execs /bin/t_bigro and the parent prints what became of it (its
 * exit status, 7 when every sum was right; the errno of an exec that
 * failed; or the signal); then the parent execs /bin/t_bigro itself,
 * which prints its own lines and sleeps. */
#include <errno.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

int main(void)
{
    char *cargv[] = { "/bin/t_bigro", "child", NULL };
    char *pargv[] = { "/bin/t_bigro", "exec", NULL };
    char *envp[] = { NULL };
    printf("t: bigroexec\n");
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        execve(cargv[0], cargv, envp);
        _exit(100 + errno);
    }
    int st = 0;
    if (pid < 0 || waitpid(pid, &st, 0) != pid)
        printf("t: fork failed\n");
    else if (WIFEXITED(st))
        printf("t: child exit %d\n", WEXITSTATUS(st));
    else
        printf("t: child signal %d\n", WIFSIGNALED(st) ? WTERMSIG(st) : -1);
    fflush(stdout);
    execve(pargv[0], pargv, envp);
    printf("t: execve failed, errno %d\n", errno);
    fflush(stdout);
    for (;;)
        pause();
}
