/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * t_fuse: the FUSE judge's client (PLAN.md, u1a; doc/fuse-survey.md,
 * "4. The judge"). Ordinary file calls over a FUSE mount, one line
 * each, the same lines on any kernel with the same daemon behind the
 * mount. Before each case an lstat of "MNT/.u1a-CASE", a name no
 * daemon has, puts one LOOKUP of that name into the daemon's stream,
 * so a trace of /dev/fuse splits by case. Not in the gate.
 *   t_fuse MNT FILE [-u]     FILE an existing file's name in MNT;
 *                            -u: unmount at the end (umount2)
 */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <unistd.h>

static const char *mnt;
static char path[4][256];

static void mark(const char *c)
{
    char p[300];
    struct stat st;
    snprintf(p, sizeof p, "%s/.u1a-%s", mnt, c);
    lstat(p, &st);
}

static void say(const char *c, long r)
{
    if (r < 0)
        printf("%s: -1 %s\n", c, strerror(errno));
    else
        printf("%s: %ld\n", c, r);
    fflush(stdout);
}

int main(int argc, char **argv)
{
    if (argc < 3)
        return fprintf(stderr, "usage: t_fuse MNT FILE [-u]\n"), 2;
    mnt = argv[1];
    snprintf(path[0], 256, "%s/%s", mnt, argv[2]);
    snprintf(path[1], 256, "%s/u1a.new", mnt);
    snprintf(path[2], 256, "%s/u1a.renamed", mnt);
    snprintf(path[3], 256, "%s/u1a.dir", mnt);
    struct stat st;
    char buf[4096];
    long r;

    mark("statroot");
    r = stat(mnt, &st);
    say("stat root", r);
    if (r == 0)
        printf("root: mode %o nlink %ld\n", st.st_mode, (long)st.st_nlink);
    mark("lookup");
    r = stat(path[0], &st);
    say("stat file", r);
    if (r == 0)
        printf("file: mode %o size %ld\n", st.st_mode, (long)st.st_size);
    mark("lookup-missing");
    say("stat missing", stat(path[1], &st));

    mark("open");
    int fd = open(path[0], O_RDONLY);
    say("open file", fd);
    mark("read");
    r = read(fd, buf, sizeof buf);
    say("read file", r);
    if (r > 0)
        printf("data: %.*s", (int)r, buf);
    say("read at end", read(fd, buf, sizeof buf));
    mark("close");
    say("close file", close(fd));

    mark("readdir");
    int dfd = open(mnt, O_RDONLY | O_DIRECTORY);
    say("open dir", dfd);
    while ((r = syscall(SYS_getdents64, dfd, buf, sizeof buf)) > 0)
        for (long o = 0; o < r; o += ((struct dirent *)(buf + o))->d_reclen) {
            const char *n = ((struct dirent *)(buf + o))->d_name;
            printf("entry: %s\n", n);
        }
    say("getdents64 end", r);
    mark("closedir");
    say("close dir", close(dfd));

    mark("statfs");
    struct statfs sf;
    r = statfs(mnt, &sf);
    say("statfs", r);
    if (r == 0)
        printf("statfs: type %#lx namelen %ld\n", (long)sf.f_type, (long)sf.f_namelen);

    mark("write");
    fd = open(path[0], O_WRONLY);
    say("open file for writing", fd);
    if (fd >= 0) {
        say("pwrite", pwrite(fd, "H", 1, 0));
        mark("fsync");
        say("fsync", fsync(fd));
        say("close written", close(fd));
    }
    mark("create");
    fd = open(path[1], O_CREAT | O_EXCL | O_WRONLY, 0644);
    say("create", fd);
    if (fd >= 0) {
        say("write new", write(fd, "new file\n", 9));
        mark("ftruncate");
        say("ftruncate", ftruncate(fd, 4));
        say("close new", close(fd));
    }
    mark("truncate");
    say("truncate", truncate(path[1], 2));
    mark("chmod");
    say("chmod", chmod(path[1], 0600));
    mark("utimensat");
    say("utimensat", utimensat(AT_FDCWD, path[1], NULL, 0));
    mark("rename");
    say("rename", rename(path[1], path[2]));
    mark("unlink");
    say("unlink", unlink(path[2]));
    mark("mkdir");
    say("mkdir", mkdir(path[3], 0755));
    mark("rmdir");
    say("rmdir", rmdir(path[3]));
    if (argc > 3 && !strcmp(argv[3], "-u")) {
        mark("umount");
        say("umount", umount2(mnt, 0));
    }
    return 0;
}
