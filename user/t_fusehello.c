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
 * kernels. What differs by design is on lines that begin "d: ",
 * which test/diff does not compare (an open for writing: EROFS here
 * until u1f, where the daemon's file takes writes). */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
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

    pid_t daemon = fork();
    if (daemon == 0) {
        int nul = open("/dev/null", O_WRONLY);  /* the library's log is not the test's */
        if (nul >= 0) {
            dup2(nul, 2);
            close(nul);
        }
        execl("/bin/gohello", "gohello", "-direct", "-minimal", "/mnt/a", (char *)NULL);
        _exit(127);
    }
    show("fork", daemon < 0 ? -1 : 0);

    /* The mount is there when the daemon's file is. */
    struct stat st;
    int tries = 0;
    while (stat("/mnt/a/file.txt", &st) != 0 && tries < 200) {
        usleep(50000);
        tries++;
    }
    printf("t: mounted: %s\n", tries < 200 ? "yes" : "no");
    if (tries == 200) {
        kill(daemon, SIGKILL);
        printf("t: done\n");
        return 1;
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
        r = read(fd, buf, 3);
        show("read 3", r);
        if (r > 0)
            printf("t: cat from 2: %.*s\n", (int)r, buf);
        show("lseek to the end", lseek(fd, 0, SEEK_END));
        struct stat fs;
        show("fstat", fstat(fd, &fs));
        show("close", close(fd));
    }
    show("open of the directory for writing", open("/mnt/a", O_WRONLY));
    show("open of a missing name", open("/mnt/a/none", O_RDONLY));
    {
        int w = open("/mnt/a/file.txt", O_WRONLY);
        if (w < 0)
            printf("d: open for writing: -1 %s\n", strerror(errno));
        else
            printf("d: open for writing: 0\n");
        if (w >= 0)
            close(w);
    }

    /* The unmount: the daemon's reads answer ENODEV and it leaves. */
    show("umount2 with the cwd inside", chdir("/mnt/a") != 0 ? -2 : umount2("/mnt/a", 0));
    show("chdir out", chdir("/"));
    show("umount2", umount2("/mnt/a", 0));
    int status = 0;
    long w = waitpid(daemon, &status, 0);
    printf("t: the daemon: %s, exited %d, status %d\n", w == daemon ? "reaped" : "not reaped", WIFEXITED(status),
           WIFEXITED(status) ? WEXITSTATUS(status) : -1);
    show_stat("of the mount point", "/mnt/a/file.txt");
    printf("t: done\n");
    return 0;
}
