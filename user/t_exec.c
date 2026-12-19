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
#include <fcntl.h>
#include <sys/auxv.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/utsname.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "frame_words.h"

#define SELF "/bin/t_exec"
#define MAXIMG 64

static int script_child(int argc, char **argv)
{
    char name[16] = "", comm[17] = "";
    prctl(PR_GET_NAME, name);
    int fd = open("/proc/self/comm", O_RDONLY);
    if (fd >= 0) {
        read(fd, comm, 16);
        close(fd);
        comm[strcspn(comm, "\n")] = 0;
    }
    printf("t: script %s %s %s", (char *)getauxval(AT_EXECFN), name, comm);
    for (int i = 0; i < argc; i++)
        printf(" [%s]", argv[i]);
    puts("");
    fflush(stdout);
    return 0;
}

#define SCRIPT "/tmp/script"
static void script(const char *path, const char *line, size_t n)
{
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0755);

    ssize_t wrote = write(fd, line, n);
    if (close(fd) || wrote != (ssize_t)n)
        puts("t: script write failed");
}

static void run_script(char **args)
{
    fflush(stdout);
    pid_t pid = fork();
    if (!pid) {
        execve(SCRIPT, args, NULL);
        _exit(errno);
    }
    int st;
    if (pid < 0 || waitpid(pid, &st, 0) != pid || !WIFEXITED(st))
        puts("t: script child failed");
    else if (WEXITSTATUS(st))
        printf("t: script errno %d\n", WEXITSTATUS(st));
}

static char *tail[] = {"discard", "tail", NULL};

static void try_line(const char *line)
{
    script(SCRIPT, line, strlen(line));
    run_script(tail);
}

static void scripts(void)
{
    mount("proc", "/proc", "proc", MS_RDONLY, NULL);
    script("/tmp/plain", "junk", 4);
    const char *lines[] = {
        "#!" SELF "\n", "#! \t " SELF "\n", "#!" SELF " -w\n",
        "#!" SELF "   arg1   arg2  \t\n", "#!" SELF "\r\n",
        "#!" SELF, "#!" SELF " -w  ", "#!\n", "#!   \n",
        "#!/missing\n", "#!/bin\n", "#!/tmp/plain\n", "#!" SCRIPT "\n"
    };
    for (unsigned i = 0; i < sizeof lines / sizeof *lines; i++)
        try_line(lines[i]);
    script(SCRIPT, lines[0], strlen(lines[0]));
    run_script(NULL);
    run_script(tail + 2);
    static const char nul[] = "#!" SELF " aa\0bb\n";
    script(SCRIPT, nul, sizeof nul - 1);
    run_script(tail);
    char line[300];
    snprintf(line, sizeof line, "#!%0280d\n", 1);
    try_line(line);
    snprintf(line, sizeof line, "#!" SELF " %0280d\n", 1);
    try_line(line);
    for (int i = 1; i <= 6; i++) {
        char path[32];
        snprintf(path, sizeof path, "/tmp/s%d", i);
        if (i > 1)
            snprintf(line, sizeof line, "#!/tmp/s%d a%d\n", i - 1, i);
        else
            strcpy(line, "#!" SELF " a1\n");
        script(path, line, strlen(line));
        try_line(line);
    }
}

static int by_name(const void *a, const void *b)
{
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

/* Each vector fills exactly 64 KiB. A maximum-size string straddles
 * the first page boundary. Different contents catch reordered slots. */
#define NSTR 128
static char data[2][65536], over[4097];
static char *av[513], *ev[513];

static void fill(char **v, int env)
{
    char *p = data[env];
    for (int i = 0; i < NSTR; i++) {
        int n = i < 8 ? 64 : i == 8 ? 4096 : 512;
        v[i] = p;
        int k = snprintf(p, n, env ? "VAR%d=" : "arg%d:", i);
        memset(p + k, 'A' + i % 26, n - k - 1);
        p[n - 1] = 0;
        p += n;
    }
    v[NSTR] = NULL;
}

static int check_child(int argc, char **argv)
{
    const char *name = (const char *)getauxval(AT_EXECFN);
    if (argc != NSTR || !name || strcmp(name, SELF))
        return 1;
    for (int i = 0; i < NSTR; i++)
        if (!environ[i] || strcmp(av[i], argv[i]) || strcmp(ev[i], environ[i]))
            return 1;
    return argv[NSTR] || environ[NSTR];
}

static int large_exec(void)
{
    pid_t pid = fork();
    if (pid == 0) {
        execve(SELF, av, ev);
        _exit(2);
    }
    int st;
    return pid > 0 && waitpid(pid, &st, 0) == pid && WIFEXITED(st) && !WEXITSTATUS(st);
}

static int fails(const char *path, int error)
{
    return execve(path, av, ev) == -1 && errno == error;
}

static int rejected(int ours)
{
    int ok = fails("/missing-exec", ENOENT);
    char *saved = av[64];
    av[64] = (char *)1;
    ok &= fails(SELF, EFAULT);
    av[64] = saved;
    saved = ev[64];
    ev[64] = (char *)1;
    ok &= fails(SELF, EFAULT);
    ev[64] = saved;

    /* Linux accepts larger vectors. Check Punix's three limits
     * before lookup so a missed check cannot replace init. */
    if (ours) {
        /* The script replaces 64 bytes with more than 64. */
        ok &= fails("/tmp/big", E2BIG);
        ok &= fails("/tmp/plain", ENOEXEC);
        ok &= fails("/tmp/missing", ENOENT);
        ev[NSTR] = "";
        ok &= fails("/missing-exec", E2BIG);
        ev[NSTR] = NULL;
        /* Leave room in the pack to isolate the other limits. */
        char *first = ev[0];
        ev[0] = NULL;
        ok &= fails(SCRIPT, ELOOP);
        saved = av[64];
        av[64] = over;
        ok &= fails("/missing-exec", E2BIG);
        av[64] = saved;
        av[NSTR] = "";
        ok &= fails("/missing-exec", E2BIG);
        av[511] = NULL;
        ok &= fails("/tmp/big", E2BIG);
        av[511] = "";
        av[NSTR] = NULL;
        ev[0] = first;
    }
    return ok;
}

static int argmax(void)
{
    struct utsname u;
    if (uname(&u))
        return 0;
    int ours = strcmp(u.sysname, "Linux") != 0;
    int fd = open("/dev/null", O_RDWR);
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    memset(over, 'x', sizeof over - 1);
    for (int i = NSTR + 1; i < 512; i++)
        av[i] = "";
    /* Warm the caller's demand-paged text, data and stack. */
    int ok = 0;
    if (!rejected(ours) || !large_exec())
        goto out;
    for (int i = 0; i < FRAME_TRIES; i++) {
        if (ours && frame_words_quiet(fd, before))
            break;
        if (!rejected(ours) || !large_exec())
            break;
        if (!ours) {
            ok = 1;
            break;
        }
        if (frame_words_quiet(fd, after))
            break;
        if (units_born(before, after)) {
            usleep(500000);
            continue;
        }
        /* Word 7 counts all FRAME_OWNER_EXEC pages, including staging. */
        ok = before[7] == after[7] && frames_loose(before) == frames_loose(after);
        break;
    }
out:
    if (fd >= 0)
        close(fd);
    return ok;
}

int main(int argc, char **argv)
{
    if (argc > 1 && !strcmp(argv[0], SELF))
        return script_child(argc, argv);
    fill(av, 0);
    fill(ev, 1);
    if (argc > 1)
        return check_child(argc, argv);
    scripts();
    static const char big[] = "#!/missing " "123456789012345678901234567890123456789012345678901234567890\n";
    script("/tmp/big", big, sizeof big - 1);
    script("/tmp/missing", "#!/missing", 10);
    printf("t: large exec and frame recovery %d\n", argmax());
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
    pause();
}
