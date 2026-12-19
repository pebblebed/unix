/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of the read-only FUSE operations with a real daemon
 * (PLAN.md, u1e; doc/fuse-survey.md): go-fuse's hello server, the
 * survey's gohello (user/fuse/go/gohello, built into this test's
 * image as /bin/gohello), mounted on /mnt/a by its own mount(2) with
 * no helper and every INIT capability refused; then an ls, a cat and
 * a stat of its one file, a missing name, a seek, and the unmount.
 * In test/diff's list: on the reference kernel it loads /lib/fuse.ko
 * first (this kernel's finit_module is ENOSYS and nothing needs
 * loading), and the lines that begin "t: " are the same on both
 * kernels, including the daemon's answer to a write open. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static void show(const char *what, long r)
{
    if (r < 0)
        printf("t: %s: -1 %s\n", what, strerror(errno));
    else
        printf("t: %s: %ld\n", what, r);
}

static void show_stat(const char *what, const char *path)
{
    struct stat st;
    if (stat(path, &st) != 0) {
        printf("t: stat %s: -1 %s\n", what, strerror(errno));
        return;
    }
    printf("t: stat %s: mode %o, ino %lu, nlink %lu, uid %u, gid %u, size %ld\n", what, st.st_mode,
           (unsigned long)st.st_ino, (unsigned long)st.st_nlink, st.st_uid, st.st_gid, (long)st.st_size);
}

static void show_statfs(const char *what, long r, const struct statfs *f)
{
    if (r < 0) {
        printf("t: %s: -1 %s\n", what, strerror(errno));
        return;
    }
    printf("t: %s: type %#lx bsize %ld blocks %lu bfree %lu bavail %lu files %lu ffree %lu fsid %d,%d "
           "namelen %ld frsize %ld flags %#lx\n", what, (long)f->f_type, (long)f->f_bsize,
           (unsigned long)f->f_blocks, (unsigned long)f->f_bfree, (unsigned long)f->f_bavail,
           (unsigned long)f->f_files, (unsigned long)f->f_ffree, f->f_fsid.__val[0], f->f_fsid.__val[1],
           (long)f->f_namelen, (long)f->f_frsize, (long)f->f_flags);
}

/* busybox df with `arg`, its output a "t: df: " line each. */
static void df(const char *arg)
{
    int p[2];
    if (pipe(p) != 0) {
        printf("t: df %s: no pipe\n", arg);
        return;
    }
    fflush(stdout);
    pid_t c = fork();
    if (c == 0) {
        dup2(p[1], 1);
        dup2(p[1], 2);
        close(p[0]);
        close(p[1]);
        execl("/bin/df", "df", arg, (char *)NULL);
        _exit(127);
    }
    close(p[1]);
    static char out[1024];
    size_t n = 0;
    long r;
    while (n < sizeof out - 1 && (r = read(p[0], out + n, sizeof out - 1 - n)) > 0)
        n += (size_t)r;
    out[n] = 0;
    close(p[0]);
    int status = 0;
    waitpid(c, &status, 0);
    for (char *l = strtok(out, "\n"); l != NULL; l = strtok(NULL, "\n"))
        printf("t: df: %s\n", l);
    printf("t: df %s: exit %d\n", arg, WIFEXITED(status) ? WEXITSTATUS(status) : -1);
}

static int by_name(const void *a, const void *b)
{
    return strcmp((const char *)a, (const char *)b);
}

int main(void)
{
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    if (ko >= 0) {
        (void)syscall(SYS_finit_module, ko, "", 0);
        close(ko);
    }
    setvbuf(stdout, NULL, _IOLBF, 0);

    int ready[2];
    if (pipe(ready) != 0) {
        show("pipe", -1);
        goto done;
    }
    pid_t daemon = fork();
    if (daemon == 0) {
        close(ready[0]);
        char fd[16];
        snprintf(fd, sizeof fd, "%d", ready[1]);
        int nul = open("/dev/null", O_WRONLY);  /* the library's log is not the test's */
        if (nul >= 0) {
            dup2(nul, 2);
            close(nul);
        }
        execl("/bin/gohello", "gohello", "-direct", "-minimal", "-image", "/bin/hello",
              "-ready-fd", fd, "/mnt/a", (char *)NULL);
        _exit(127);
    }
    show("fork", daemon < 0 ? -1 : 0);

    /* The file is visible while WaitMount still has its poll probe
     * open. Wait for fs.Mount to return so MNT_EXPIRE cannot race it. */
    close(ready[1]);
    struct pollfd pfd = { .fd = ready[0], .events = POLLIN };
    char byte;
    int mounted = daemon > 0 && poll(&pfd, 1, 10000) > 0 &&
                  read(ready[0], &byte, 1) == 1 && byte == 'R';
    close(ready[0]);
    printf("t: mounted: %s\n", mounted ? "yes" : "no");
    if (!mounted) {
        if (daemon > 0)
            kill(daemon, SIGKILL);
        goto done;
    }

    show_stat("of the root", "/mnt/a");
    show_stat("of the file", "/mnt/a/file.txt");
    show_stat("of a missing name", "/mnt/a/none");
    show_stat("through the file", "/mnt/a/file.txt/x");

    /* ls */
    DIR *d = opendir("/mnt/a");
    show("opendir", d == NULL ? -1 : 0);
    if (d != NULL) {
        static char names[32][300];
        int n = 0;
        struct dirent *e;
        errno = 0;
        while (n < 32 && (e = readdir(d)) != NULL)
            snprintf(names[n++], sizeof names[0], "%s type %d", e->d_name, e->d_type);
        show("readdir to the end", errno != 0 ? -1 : n);
        qsort(names, (size_t)n, sizeof names[0], by_name);
        for (int i = 0; i < n; i++)
            printf("t: ls: %s\n", names[i]);
        show("closedir", closedir(d));
    }

    /* The loader drops its open before the first instruction.
     * Demand reads still need a live handle through the last VMA. */
    pid_t child = fork();
    if (!child) {
        execl("/mnt/a/hello", "hello", (char *)NULL);
        _exit(100 + errno);
    }
    int ws;
    printf("t: fuse exec %d\n", child > 0 && waitpid(child, &ws, 0) == child &&
           WIFEXITED(ws) && WEXITSTATUS(ws) == 7);

    /* cat */
    int fd = open("/mnt/a/file.txt", O_RDONLY);
    show("open", fd < 0 ? -1 : 0);
    if (fd >= 0) {
        char buf[4096];
        long r = read(fd, buf, sizeof buf);
        show("read", r);
        if (r > 0)
            printf("t: cat: %.*s\n", (int)r, buf);
        show("read at the end", read(fd, buf, sizeof buf));
        show("lseek to 2", lseek(fd, 2, SEEK_SET));
        int left = -1;
        show("FIONREAD after seek", ioctl(fd, FIONREAD, &left) ? -1 : left);
        r = read(fd, buf, 3);
        show("read 3", r);
        if (r > 0)
            printf("t: cat from 2: %.*s\n", (int)r, buf);
        show("lseek to the end", lseek(fd, 0, SEEK_END));
        struct stat fs;
        show("fstat", fstat(fd, &fs));
        char *map = mmap(NULL, 8192, PROT_READ, MAP_PRIVATE, fd, 0);
        show("close", close(fd));
        printf("t: mapped after close %d\n", map != MAP_FAILED && !memcmp(map, "file.txt", 8) && !map[8]);
        if (map != MAP_FAILED) {
            pid_t child = fork();
            if (!child) {
                (void)*(volatile char *)(map + 4096);
                _exit(1);
            }
            int s;
            printf("t: past EOF bus %d\n", waitpid(child, &s, 0) == child && WIFSIGNALED(s) &&
                   WTERMSIG(s) == SIGBUS);
            munmap(map, 8192);
        }
    }
    /* statfs, fstatfs, df: go-fuse answers STATFS with zeros. */
    {
        struct statfs f;
        show_statfs("statfs of the root", statfs("/mnt/a", &f), &f);
        show_statfs("statfs of the file", statfs("/mnt/a/file.txt", &f), &f);
        show_statfs("statfs of a missing name", statfs("/mnt/a/none", &f), &f);
        int sfd = open("/mnt/a/file.txt", O_RDONLY);
        show_statfs("fstatfs of the file", fstatfs(sfd, &f), &f);
        close(sfd);
        df("/mnt/a");
    }
    show("open of the directory for writing", open("/mnt/a", O_WRONLY));
    show("open of a missing name", open("/mnt/a/none", O_RDONLY));
    {
        int w = open("/mnt/a/file.txt", O_WRONLY);
        if (w < 0)
            printf("t: open for writing: -1 %s\n", strerror(errno));
        else
            printf("t: open for writing: 0\n");
        if (w >= 0)
            close(w);
    }

    /* The unmount: the daemon's reads answer ENODEV and it leaves. */
    show("umount2 with the cwd inside", chdir("/mnt/a") != 0 ? -2 : umount2("/mnt/a", 0));
    show("chdir out", chdir("/"));
    /* Each EAGAIN marks the mount for the next operation. */
    show("MNT_EXPIRE mark", umount2("/mnt/a", MNT_EXPIRE));
    struct stat st;
    show("stat root", stat("/mnt/a", &st));
    show("expire after stat root", umount2("/mnt/a", MNT_EXPIRE));
    show("stat file", stat("/mnt/a/file.txt", &st));
    show("expire after stat file", umount2("/mnt/a", MNT_EXPIRE));
    show("stat missing", stat("/mnt/a/none", &st));
    show("expire after missing", umount2("/mnt/a", MNT_EXPIRE));
    fd = open("/mnt/a/file.txt", O_RDONLY);
    show("open and close", fd < 0 ? -1 : close(fd));
    show("expire after open", umount2("/mnt/a", MNT_EXPIRE));
    show("expire untouched", umount2("/mnt/a", MNT_EXPIRE));
    (void)umount2("/mnt/a", 0);   /* let the daemon exit even if expiry failed */
    int status = 0;
    long w = waitpid(daemon, &status, 0);
    printf("t: the daemon: %s, exited %d, status %d\n", w == daemon ? "reaped" : "not reaped", WIFEXITED(status),
           WIFEXITED(status) ? WEXITSTATUS(status) : -1);
    show_stat("of the mount point", "/mnt/a/file.txt");
done:
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
