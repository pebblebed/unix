/* Copyright 2026 Pebblebed Management Company, LLC.
 *
 * t_tmp: the semantics probe of PLAN.md's w2a (doc/tmpfs-survey.md),
 * run on the reference kernel's tmpfs at /tmp. musl's tmpfile and
 * mkstemp first (their calls are in the trace), then what a program
 * relies on: link counts, inode numbers, sizes and times, getdents's
 * order across an unlink, an unlinked file still open, holes,
 * O_APPEND, truncate, mmap MAP_SHARED and MAP_PRIVATE, rename's
 * refusals, O_TMPFILE, statfs, and a size= mount filled to ENOSPC.
 * One "t:" line a fact. Not in the gate.
 */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define R(name, call) do { long r_ = (long)(call); \
    if (r_ < 0) printf("t: %s = -1 %s\n", name, strerror(errno)); \
    else printf("t: %s = %ld\n", name, r_); } while (0)

static struct stat st(const char *p)
{
    struct stat s;
    memset(&s, 0, sizeof s);
    if (lstat(p, &s) < 0)
        printf("t: lstat %s: %s\n", p, strerror(errno));
    return s;
}

static int tsgt(struct timespec a, struct timespec b)
{
    return a.tv_sec > b.tv_sec || (a.tv_sec == b.tv_sec && a.tv_nsec > b.tv_nsec);
}

/* the file times come from a coarse clock: a pause of more than one
 * tick before a change, so a change that sets a time is seen to */
static void tick(void)
{
    struct timespec t = { 0, 30000000 };
    nanosleep(&t, 0);
}

static void put(const char *p, const char *s)
{
    int fd = open(p, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0 || write(fd, s, strlen(s)) < 0)
        printf("t: put %s: %s\n", p, strerror(errno));
    close(fd);
}

static void list(const char *tag, int fd)
{
    char buf[4096];
    long n;
    printf("t: %s:", tag);
    while ((n = syscall(SYS_getdents64, fd, buf, sizeof buf)) > 0)
        for (long o = 0; o < n;) {
            struct dirent *d = (struct dirent *)(buf + o);
            printf(" %s@%lld", d->d_name, (long long)d->d_off);
            o += d->d_reclen;
        }
    printf("\n");
}

int main(void)
{
    /* musl's two: their calls are read off the trace */
    FILE *tf = tmpfile();
    printf("t: tmpfile %s\n", tf ? "ok" : strerror(errno));
    if (tf) { fputs("tmp", tf); fclose(tf); }
    char tmpl[] = "/tmp/mksXXXXXX";
    int mfd = mkstemp(tmpl);
    printf("t: mkstemp %s\n", mfd >= 0 ? "ok" : strerror(errno));
    struct stat s = st(tmpl);
    printf("t: mkstemp mode %o nlink %lu\n", s.st_mode & 07777, (unsigned long)s.st_nlink);
    close(mfd);
    unlink(tmpl);

    /* the mount point, link counts */
    s = st("/tmp");
    printf("t: /tmp mode %o nlink %lu size %lld\n", s.st_mode & 07777,
           (unsigned long)s.st_nlink, (long long)s.st_size);
    mkdir("/tmp/d", 0755);
    s = st("/tmp/d");
    printf("t: new dir nlink %lu size %lld blksize %ld\n", (unsigned long)s.st_nlink,
           (long long)s.st_size, (long)s.st_blksize);
    mkdir("/tmp/d/sub", 0755);
    printf("t: dir after subdir nlink %lu\n", (unsigned long)st("/tmp/d").st_nlink);
    put("/tmp/d/f", "hello");
    s = st("/tmp/d/f");
    printf("t: file nlink %lu size %lld blocks %lld\n", (unsigned long)s.st_nlink,
           (long long)s.st_size, (long long)s.st_blocks);
    ino_t ino = s.st_ino;
    R("link f g", link("/tmp/d/f", "/tmp/d/g"));
    printf("t: after link nlink %lu same ino %d\n", (unsigned long)st("/tmp/d/f").st_nlink,
           st("/tmp/d/g").st_ino == ino);
    R("link dir", link("/tmp/d/sub", "/tmp/d/sub2"));
    R("rename f h", rename("/tmp/d/f", "/tmp/d/h"));
    printf("t: ino after rename same %d\n", st("/tmp/d/h").st_ino == ino);
    R("unlink g", unlink("/tmp/d/g"));
    printf("t: nlink after unlink %lu\n", (unsigned long)st("/tmp/d/h").st_nlink);
    R("rmdir nonempty", rmdir("/tmp/d"));
    R("unlink dir", unlink("/tmp/d/sub"));
    R("rmdir file", rmdir("/tmp/d/h"));
    R("mkdir exists", mkdir("/tmp/d/sub", 0755));
    R("open excl exists", open("/tmp/d/h", O_RDWR | O_CREAT | O_EXCL, 0644));
    R("open creat|directory", open("/tmp/d/new", O_RDONLY | O_CREAT | O_DIRECTORY, 0644));
    R("open trunc dir", open("/tmp/d", O_RDONLY | O_TRUNC));
    R("open wronly dir", open("/tmp/d", O_WRONLY));
    R("rename dir under itself", rename("/tmp/d", "/tmp/d/sub/d"));
    R("rename dir over nonempty", rename("/tmp/d/sub", "/tmp/d"));
    mkdir("/tmp/e", 0755);
    R("rename dir over empty dir", rename("/tmp/e", "/tmp/d/sub"));
    R("rename file over dir", rename("/tmp/d/h", "/tmp/d/sub"));
    R("rename dir over file", rename("/tmp/d/sub", "/tmp/d/h"));
    R("rename to self", rename("/tmp/d/h", "/tmp/d/h"));
    put("/tmp/d/x", "x");
    R("renameat2 NOREPLACE", syscall(SYS_renameat2, AT_FDCWD, "/tmp/d/x", AT_FDCWD, "/tmp/d/h", 1));
    R("renameat2 EXCHANGE", syscall(SYS_renameat2, AT_FDCWD, "/tmp/d/x", AT_FDCWD, "/tmp/d/h", 2));
    R("renameat2 WHITEOUT", syscall(SYS_renameat2, AT_FDCWD, "/tmp/d/x", AT_FDCWD, "/tmp/d/y", 4));

    /* symbolic links */
    R("symlink", symlink("h", "/tmp/d/l"));
    s = st("/tmp/d/l");
    printf("t: symlink mode %o size %lld nlink %lu\n", s.st_mode & 07777,
           (long long)s.st_size, (unsigned long)s.st_nlink);
    R("symlink dangling", symlink("nowhere", "/tmp/d/dl"));
    int fd = open("/tmp/d/dl", O_WRONLY | O_CREAT, 0644);
    printf("t: creat through dangling link %s, target %s\n", fd >= 0 ? "ok" : strerror(errno),
           access("/tmp/d/nowhere", F_OK) == 0 ? "made" : "absent");
    close(fd);
    R("creat excl on link", open("/tmp/d/l", O_WRONLY | O_CREAT | O_EXCL, 0644));

    /* times: set old, then change */
    char rb0[4];
    struct timespec old[2] = { { 1000, 0 }, { 1000, 0 } };
    utimensat(AT_FDCWD, "/tmp/d", old, 0);
    utimensat(AT_FDCWD, "/tmp/d/h", old, 0);
    struct stat d0 = st("/tmp/d"), f0 = st("/tmp/d/h");
    tick();
    fd = open("/tmp/d/h", O_WRONLY);
    write(fd, "more", 4);
    close(fd);
    struct stat f1 = st("/tmp/d/h");
    printf("t: write: mtime up %d ctime up %d atime same %d\n", tsgt(f1.st_mtim, f0.st_mtim),
           tsgt(f1.st_ctim, f0.st_ctim), f1.st_atim.tv_sec == f0.st_atim.tv_sec);
    printf("t: utimensat ctime > mtime %d\n", tsgt(f0.st_ctim, f0.st_mtim));
    put("/tmp/d/t1", "");
    struct stat d1 = st("/tmp/d");
    printf("t: create: dir mtime up %d ctime up %d\n", tsgt(d1.st_mtim, d0.st_mtim),
           tsgt(d1.st_ctim, d0.st_ctim));
    tick();
    unlink("/tmp/d/t1");
    struct stat d2 = st("/tmp/d");
    printf("t: unlink: dir mtime up %d ctime up %d\n", tsgt(d2.st_mtim, d1.st_mtim),
           tsgt(d2.st_ctim, d1.st_ctim));
    fd = open("/tmp/d/h", O_RDONLY);
    struct stat a0 = st("/tmp/d/h");
    tick();
    read(fd, rb0, 1);
    close(fd);
    printf("t: read: atime up %d\n", tsgt(st("/tmp/d/h").st_atim, a0.st_atim));
    fd = open("/tmp/d/h", O_WRONLY);
    a0 = st("/tmp/d/h");
    tick();
    ftruncate(fd, 2);
    close(fd);
    struct stat a1 = st("/tmp/d/h");
    printf("t: ftruncate: mtime up %d ctime up %d\n", tsgt(a1.st_mtim, a0.st_mtim),
           tsgt(a1.st_ctim, a0.st_ctim));
    utimensat(AT_FDCWD, "/tmp/d/h", old, 0);
    f0 = st("/tmp/d/h");
    tick();
    chmod("/tmp/d/h", 0600);
    f1 = st("/tmp/d/h");
    printf("t: chmod: mtime up %d ctime up %d\n", tsgt(f1.st_mtim, f0.st_mtim), tsgt(f1.st_ctim, f0.st_ctim));
    utimensat(AT_FDCWD, "/tmp/d/h", old, 0);
    f0 = st("/tmp/d/h");
    tick();
    rename("/tmp/d/h", "/tmp/d/h2");
    f1 = st("/tmp/d/h2");
    printf("t: rename: file ctime up %d mtime up %d\n", tsgt(f1.st_ctim, f0.st_ctim), tsgt(f1.st_mtim, f0.st_mtim));
    utimensat(AT_FDCWD, "/tmp/d/h2", old, 0);
    f0 = st("/tmp/d/h2");
    tick();
    link("/tmp/d/h2", "/tmp/d/h3");
    f1 = st("/tmp/d/h2");
    printf("t: link: ctime up %d\n", tsgt(f1.st_ctim, f0.st_ctim));
    unlink("/tmp/d/h3");
    printf("t: ctime nsec nonzero %d\n", f1.st_ctim.tv_nsec != 0);

    /* getdents: order, d_off, and an unlink and a create in between */
    mkdir("/tmp/g", 0755);
    const char *names[] = { "a", "b", "c", "d", "e", "f" };
    for (int i = 0; i < 6; i++) {
        char p[32];
        snprintf(p, sizeof p, "/tmp/g/%s", names[i]);
        put(p, "");
    }
    fd = open("/tmp/g", O_RDONLY | O_DIRECTORY);
    list("getdents order", fd);
    lseek(fd, 0, SEEK_SET);
    {
        char buf[4096];
        /* one entry at a time: a buffer that holds one 24-byte record */
        long n = syscall(SYS_getdents64, fd, buf, 48);
        printf("t: first small read %ld bytes\n", n);
        unlink("/tmp/g/d");
        unlink("/tmp/g/a");
        put("/tmp/g/z", "");
        list("after unlink d,a and create z", fd);
    }
    close(fd);

    /* an unlinked file still open */
    fd = open("/tmp/u", O_RDWR | O_CREAT | O_TRUNC, 0644);
    unlink("/tmp/u");
    write(fd, "still", 5);
    fstat(fd, &s);
    char rb[16] = { 0 };
    pread(fd, rb, 5, 0);
    printf("t: unlinked open: nlink %lu size %lld read %s\n", (unsigned long)s.st_nlink,
           (long long)s.st_size, rb);
    close(fd);

    /* holes */
    fd = open("/tmp/hole", O_RDWR | O_CREAT | O_TRUNC, 0644);
    R("lseek past end", lseek(fd, 1 << 20, SEEK_SET));
    write(fd, "end", 3);
    fstat(fd, &s);
    printf("t: hole: size %lld blocks %lld\n", (long long)s.st_size, (long long)s.st_blocks);
    memset(rb, 'q', sizeof rb);
    pread(fd, rb, 4, 4096);
    printf("t: hole reads zero %d\n", rb[0] == 0 && rb[3] == 0);
    R("SEEK_DATA 0", lseek(fd, 0, SEEK_DATA));
    R("SEEK_HOLE 0", lseek(fd, 0, SEEK_HOLE));
    R("SEEK_END", lseek(fd, 0, SEEK_END));
    R("ftruncate shrink 10", ftruncate(fd, 10));
    fstat(fd, &s);
    printf("t: after shrink size %lld blocks %lld\n", (long long)s.st_size, (long long)s.st_blocks);
    R("ftruncate grow 8192", ftruncate(fd, 8192));
    fstat(fd, &s);
    printf("t: after grow size %lld blocks %lld\n", (long long)s.st_size, (long long)s.st_blocks);
    R("pos after truncate", lseek(fd, 0, SEEK_CUR));
    R("fallocate", fallocate(fd, 0, 0, 65536));
    R("ftruncate negative", ftruncate(fd, -1));
    close(fd);

    /* O_APPEND */
    put("/tmp/app", "abc");
    fd = open("/tmp/app", O_WRONLY | O_APPEND);
    lseek(fd, 0, SEEK_SET);
    write(fd, "de", 2);
    R("append pos", lseek(fd, 0, SEEK_CUR));
    R("pwrite on append", pwrite(fd, "Z", 1, 0));
    close(fd);
    fd = open("/tmp/app", O_RDONLY);
    memset(rb, 0, sizeof rb);
    read(fd, rb, sizeof rb - 1);
    printf("t: append content %s\n", rb);
    close(fd);

    /* mmap */
    put("/tmp/m", "0123456789");
    fd = open("/tmp/m", O_RDWR);
    char *p = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    printf("t: mmap shared %s\n", p == MAP_FAILED ? strerror(errno) : "ok");
    if (p != MAP_FAILED) {
        p[0] = 'S';
        memset(rb, 0, sizeof rb);
        pread(fd, rb, 10, 0);
        printf("t: shared store seen by read %s\n", rb);
        pwrite(fd, "W", 1, 1);
        printf("t: write seen by shared map %c\n", p[1]);
        munmap(p, 4096);
    }
    p = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE, fd, 0);
    printf("t: mmap private %s\n", p == MAP_FAILED ? strerror(errno) : "ok");
    if (p != MAP_FAILED) {
        pwrite(fd, "X", 1, 2);
        printf("t: write before private store seen %c\n", p[2]);
        p[3] = 'P';
        memset(rb, 0, sizeof rb);
        pread(fd, rb, 10, 0);
        printf("t: private store not in file %s\n", rb);
        munmap(p, 4096);
    }
    close(fd);

    /* O_TMPFILE and linkat */
    fd = open("/tmp", O_RDWR | O_TMPFILE, 0600);
    printf("t: O_TMPFILE %s\n", fd >= 0 ? "ok" : strerror(errno));
    if (fd >= 0) {
        char pp[64];
        snprintf(pp, sizeof pp, "/proc/self/fd/%d", fd);
        R("linkat tmpfile", linkat(AT_FDCWD, pp, AT_FDCWD, "/tmp/named", AT_SYMLINK_FOLLOW));
        close(fd);
    }

    /* statfs and a size= mount filled */
    struct statfs sf;
    statfs("/tmp", &sf);
    printf("t: statfs /tmp type %lx bsize %ld namelen %ld\n", (long)sf.f_type, (long)sf.f_bsize,
           (long)sf.f_namelen);
    mkdir("/tmp/small", 0755);
    R("mount size=64k,mode=700", mount("tmpfs", "/tmp/small", "tmpfs", 0, "size=64k,mode=700"));
    statfs("/tmp/small", &sf);
    printf("t: small: blocks %ld bfree %ld files %ld\n", (long)sf.f_blocks, (long)sf.f_bfree,
           (long)sf.f_files);
    printf("t: small root mode %o\n", st("/tmp/small").st_mode & 07777);
    fd = open("/tmp/small/fill", O_WRONLY | O_CREAT, 0644);
    char page[4096];
    memset(page, 'f', sizeof page);
    long total = 0, w;
    while ((w = write(fd, page, sizeof page)) > 0)
        total += w;
    printf("t: fill wrote %ld then %s\n", total, strerror(errno));
    R("mkdir when full", mkdir("/tmp/small/dd", 0755));
    R("ftruncate when full", ftruncate(fd, 1 << 20));
    close(fd);
    R("bad option", mount("tmpfs", "/tmp/small", "tmpfs", 0, "bogus=1"));
    R("umount2", umount2("/tmp/small", 0));
    R("chown", chown("/tmp/named", 1, 1));
    R("lchown link", lchown("/tmp/d/l", 2, 2));
    printf("t: done\n");
    return 0;
}
