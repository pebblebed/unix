/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The tenth differential test (test/diff/run.sh, syscall/ABI.md):
 * exec of hostile images. Hosted C against musl 1.2.5, run as init
 * on the reference kernel and on this one; it needs no typed input.
 * /x holds copies of a small static program with one thing wrong
 * each (tools/mkhostile.py has the table): a header that is not an
 * executable's, program headers past the file's end, a segment whose
 * sizes or addresses are impossible, segments that overlap or share
 * a page. For each, in name order, a child execs it and the parent
 * prints one "t: " line with what became of the child: the exit
 * status of the program if it ran (7), the errno of an exec that
 * failed and returned, or the signal that killed it. The reference
 * kernel is the oracle for which. It ends by sleeping, so neither
 * kernel has an init exit to react to. */
#include <dirent.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define MAXIMG 64

static int by_name(const void *a, const void *b)
{
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

int main(void)
{
    static char names[MAXIMG][32];
    const char *order[MAXIMG];
    int n = 0;
    DIR *d = opendir("/x");
    if (d == NULL) {
        printf("t: no /x\n");
        return 1;
    }
    for (struct dirent *e; (e = readdir(d)) != NULL && n < MAXIMG;) {
        if (e->d_name[0] == '.')
            continue;
        strncpy(names[n], e->d_name, sizeof names[n] - 1);
        order[n] = names[n];
        n++;
    }
    closedir(d);
    qsort(order, n, sizeof order[0], by_name);
    printf("t: images %d\n", n);
    fflush(stdout);
    for (int i = 0; i < n; i++) {
        char path[48];
        snprintf(path, sizeof path, "/x/%s", order[i]);
        pid_t pid = fork();
        if (pid < 0) {
            printf("t: %s fork failed\n", order[i]);
            continue;
        }
        if (pid == 0) {
            char *argv[] = { path, NULL };
            char *envp[] = { NULL };
            execve(path, argv, envp);
            _exit(100 + errno);                       /* the exec returned: its errno, out of the program's way */
        }
        int st = 0;
        pid_t w = waitpid(pid, &st, 0);
        int exited = WIFEXITED(st), code = WEXITSTATUS(st), sig = WIFSIGNALED(st) ? WTERMSIG(st) : 0;
        if (w != pid)
            printf("t: %s wait failed\n", order[i]);
        else if (exited && code >= 100)
            printf("t: %s errno %d\n", order[i], code - 100);
        else if (exited)
            printf("t: %s exit %d\n", order[i], code);
        else
            printf("t: %s signal %d\n", order[i], sig);
        fflush(stdout);
    }
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1000);
}
