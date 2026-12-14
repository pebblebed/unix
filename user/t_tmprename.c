/* Copyright 2026 Pebblebed Management Company, LLC. */
/* PEB-1060. Run on the boot tmpfs and on Linux's tmpfs. */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <unistd.h>

#define AT(a, b, f) syscall(SYS_renameat2, (long)AT_FDCWD, a, (long)AT_FDCWD, b, (long)(f))
#define check(call) do { long r = (call); printf("t: %s %ld\n", #call, r < 0 ? -errno : r); } while (0)

static struct stat info(const char *p)
{
    struct stat st = {0};
    if (lstat(p, &st))
        printf("t: stat %s error %d\n", p, errno);
    return st;
}

static void makefile(const char *name)
{
    int fd = open(name, O_CREAT | O_WRONLY, 0600);
    if (fd < 0 || write(fd, name, 1) != 1 || close(fd))
        printf("t: setup %s failed\n", name);
}

static int later(struct timespec a, struct timespec b)
{
    return a.tv_sec != b.tv_sec ? a.tv_sec > b.tv_sec : a.tv_nsec > b.tv_nsec;
}

int main(void)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    int ref = info("/").st_dev == info("/tmp").st_dev;
    if (ref)
        mount("tmpfs", "/tmp", "tmpfs", 0, NULL);
    check(chdir("/tmp"));
    check(mkdir("d", 0700));
    check(mkdir("e", 0700));
    makefile("a");
    makefile("b");
    struct stat a = info("a"), d = info("d"), top = info(".");
    usleep(100000);
    check(rename("a", "d/x"));
    struct stat x = info("d/x");
    printf("t: moved %d ctime %d mtime stable %d parents %d %d %d %d\n",
           x.st_ino == a.st_ino, later(x.st_ctim, a.st_ctim), !later(x.st_mtim, a.st_mtim),
           later(info("d").st_mtim, d.st_mtim), later(info("d").st_ctim, d.st_ctim),
           later(info(".").st_mtim, top.st_mtim), later(info(".").st_ctim, top.st_ctim));
    check(access("a", F_OK));
    check(link("d/x", "alias"));
    a = info("alias");
    usleep(100000);
    check(rename("d/x", "d/x"));
    check(rename("d/x", "alias"));
    check(AT("d/x", "alias", 1));
    check(AT("d/x", "d/x", 1));
    printf("t: aliases %d links %lu unchanged %d\n", info("d/x").st_ino == info("alias").st_ino,
           info("alias").st_nlink, !later(info("alias").st_ctim, a.st_ctim));
    int fd = open("d", O_DIRECTORY);
    int old = open("b", O_RDONLY);
    check(link("b", "other"));
    check(renameat(fd, "x", AT_FDCWD, "b"));
    printf("t: replace %d links %lu victim %lu\n", info("b").st_ino == x.st_ino,
           info("b").st_nlink, info("other").st_nlink);
    check(AT("b", "other", 0));
    struct stat victim = {0};
    char c = 0;
    check(fstat(old, &victim));
    check(read(old, &c, 1));
    printf("t: open victim %lu %c\n", victim.st_nlink, c);
    close(old);
    check(renameat(AT_FDCWD, "other", fd, "y"));
    check(renameat(-1, "other", fd, "y"));
    close(fd);
    check(rename("d", "d/child"));
    check(mkdir("d/sub", 0700));
    check(rename("d", "d/sub/below"));
    check(rename("d/sub", "d"));
    check(AT("d", "d/sub", 1));
    check(AT("d/sub", "d", 1));
    check(rename("d", "d/y"));
    check(rename("e", "d"));
    check(rename("d/y", "e"));
    check(rename("e", "d/y"));
    check(AT("e", "d/y", 1));
    check(AT("d/y", "e", 1));
    check(rename("d/y/", "z"));
    check(rename("d/y", "z/"));
    check(rename("d/y", "e/"));
    check(rename("d", "d/y/"));
    check(rename("d/y", "d"));
    check(rename("d/y", "d/y/"));
    check(AT("d/y/", "e", 1));
    check(rename("d/.", "z"));
    check(rename("d/..", "z"));
    check(rename("d", "e/."));
    check(AT("d", "e/..", 1));
    check(rename("missing", "z"));
    check(rename("missing", "."));
    check(rename("d/y/z", "z"));
    check(rename("d/y", "alias/z"));
    check(rename("", "z"));
    check(AT(-1L, "z", 0));
    check(AT("d", -1L, 0));
    check(AT(-1L, -1L, 8));
    check(AT("d", "z", 8));
    check(AT("e/", "new/", 1));
    check(rename("d/sub", "new"));
    printf("t: parent changed %d nlinks %lu %lu\n", info("new/..").st_ino == info(".").st_ino,
           info("d").st_nlink, info(".").st_nlink);
    check(rename("d", "moved"));
    check(mkdir("new/empty", 0700));
    check(rename("moved", "new/empty"));
    printf("t: dir moved %d parent %d nlinks %lu %lu\n", info("new/empty").st_ino == d.st_ino,
           info("new/empty/..").st_ino == info("new").st_ino, info("new").st_nlink, info(".").st_nlink);
    check(symlink("alias", "s"));
    check(symlink("missing", "t"));
    check(rename("s/", "t"));
    check(rename("s", "t"));
    printf("t: symlink %d follows %d\n", S_ISLNK(info("t").st_mode), access("t", F_OK) == 0);
    check(rename("new/empty/y", "t"));
    printf("t: regular %d\n", S_ISREG(info("t").st_mode));
    makefile("p");
    makefile("q");
    /* Recorded ABI differences. Linux supports both, Punix refuses both. */
    long r = AT("p", "q", 2);
    printf("t: exchange as documented %d\n", ref ? r == 0 : r == -1 && errno == EINVAL);
    r = AT("q", "white", 4);
    printf("t: whiteout as documented %d\n", ref ? r == 0 : r == -1 && errno == EINVAL);
    check(mkdir("ro", 0700));
    check(mount("tmpfs", "ro", "tmpfs", 0, NULL));
    makefile("ro/f");
    check(rename("ro", "mnt"));
    check(rename("new", "ro"));
    check(mount("tmpfs", "ro", "tmpfs", MS_REMOUNT | MS_RDONLY, NULL));
    check(rename("ro/f", "ro/f"));
    check(rename("ro/f", "ro/g"));
    check(rename("ro/missing", "ro/g"));
    check(rename("ro/f", "ro/no/g"));
    check(rename("ro/.", "ro/f"));
    check(rename("ro/f", "ro/.."));
    check(AT("ro/f", "ro/.", 1));
    check(rename("ro/f/", "ro/g"));
    check(AT("ro/f", "ro/f", 1));
    check(rename("alias", "ro/g"));
    check(rename("ro/missing", "z"));
    check(rename("ro/.", "z"));
    check(umount("ro"));

    /* Full inode quota. Replacing a hard link returns exactly one
     * name charge. Keep the displaced directory open over a move. */
    check(mount("tmpfs", "ro", "tmpfs", 0, "nr_inodes=6"));
    check(mkdir("ro/u", 0700));
    check(mkdir("ro/v", 0700));
    makefile("ro/u/a");
    makefile("ro/u/b");
    check(link("ro/u/b", "ro/u/c"));
    check(AT("ro/u/a", "ro/u/z", 1));
    check(rename("ro/u/z", "ro/u/b"));
    struct statfs fs = {0};
    check(statfs("ro", &fs));
    printf("t: returned name %lu remaining links %lu\n", (unsigned long)fs.f_ffree,
           info("ro/u/c").st_nlink);
    fd = open("ro/v", O_DIRECTORY);
    check(rename("ro/u", "ro/v"));
    check(fstat(fd, &victim));
    printf("t: displaced directory %lu\n", victim.st_nlink);
    check(renameat(AT_FDCWD, "ro/v/b", fd, "dead"));
    close(fd);
    check(umount("ro"));
    printf("t: done\n");
    for (;;)
        pause();
}
