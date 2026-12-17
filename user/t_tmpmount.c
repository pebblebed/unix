/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of mount(2) of "tmpfs" (PLAN.md, w2g; doc/tmpfs-survey.md,
 * section 4): the differential test (test/diff/run.sh, syscall/ABI.md)
 * of the data string's options, what statfs then says, when a full
 * mount answers ENOSPC (by its pages and by its nodes), and what an
 * unmount answers. Hosted C against musl 1.2.5, run as init on the
 * reference kernel and on this one; no typed input.
 *
 * Each mount is over /mnt/a, a directory of the image, and unmounted
 * after its lines. A line prints the call's answer and, for a mount
 * taken, statfs's counts and the root's attributes. The two kernels'
 * memories differ, so a count that is the default (half of memory's
 * pages, for the pages and for the nodes alike) is printed "half",
 * a percentage's pages by their relation to 100%'s, and the nodes
 * free as the nodes made (files - ffree); never a device number, an
 * inode number or a time. Where this kernel answers otherwise by
 * design (syscall/ABI.md, mount), a "d: " line, not compared.
 *
 * A read-only mount (PLAN.md, x-tmpfs-rdonly), by MS_RDONLY and by
 * the data's ro: every writing call on its root and on a name that is
 * not in it (a fresh mount holds nothing else; the remounts below
 * fill one read-only), so that EROFS's place among EEXIST, ENOENT,
 * EISDIR and EINVAL is on the lines; the reads that still work;
 * statfs's f_flags, with the data's ro, sync and
 * mand and their opposites against mount(2)'s flags.
 *
 * The remounts (PLAN.md, x-tmpfs-remount; Linear PEB-1109): a tmpfs
 * remounted read-only and back, the writer open that answers EBUSY
 * (a reader or a directory open does not; a dup's and a forked
 * child's with it, until the last closes), the writing calls after it
 * through ro_calls, the limits a remount changes (grown, removed,
 * refused below what is used), the count of writer opens given back
 * at an open that fails after the filesystem was asked, and the shape
 * of the call: the type ignored, MS_BIND and MS_MOVE beside it
 * ignored, MS_RDONLY beside the data's ro and rw.
 *
 * A shrink (PEB-1196) down to the charged pages and names,
 * including a hard link. A mixed refusal leaves both limits
 * and the flags alone. Neither limit can be added over none.
 *
 * A line's calls are made in the order its arguments are written:
 * the tree's compiler (clang) evaluates them left to right, and both
 * kernels run the one binary. */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>

#define D "/mnt/a"
#define TMPFS_MAGIC 0x01021994l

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
    case ENOSPC: return "ENOSPC";
    case EAGAIN: return "EAGAIN";
    case ENODEV: return "ENODEV";
    case EROFS: return "EROFS";
    case ENOMEM: return "ENOMEM";
    case EISDIR: return "EISDIR";
    case EBADF: return "EBADF";
    case EACCES: return "EACCES";
    case EPERM: return "EPERM";
    case ENOTEMPTY: return "ENOTEMPTY";
    default:
        snprintf(other, sizeof other, "errno %d", e);
        return other;
    }
}

static const char *res(long r) { return r < 0 ? en(errno) : "0"; }

static long half_blocks, half_files;

/* A count: "half" where it is the default's. Four buffers, one per
 * field of a describe()'s line: describe() calls this four times in
 * one printf, and two buffers let the last two answers overwrite the
 * first two's (found 2026-12-10 with the remount lines, where blocks
 * and bavail differ; the lines before it always had them equal). */
static const char *cnt(long x, long half)
{
    static char b[4][32];
    static int k;
    k = (k + 1) & 3;
    if (x == half)
        return "half";
    snprintf(b[k], sizeof b[k], "%ld", x);
    return b[k];
}

/* The data string printed with its '\n's as "\n". */
static const char *shown(const char *s)
{
    static char b[128];
    if (s == NULL)
        return "NULL";
    size_t j = 0;
    for (; *s && j + 3 < sizeof b; s++) {
        if (*s == '\n') {
            b[j++] = '\\';
            b[j++] = 'n';
        } else
            b[j++] = *s;
    }
    b[j] = 0;
    return b;
}

/* statfs and the root of the mount over D. */
static void describe(void)
{
    struct statfs f;
    struct stat s;
    if (statfs(D, &f) != 0 || stat(D, &s) != 0) {
        printf("t:   statfs %s\n", en(errno));
        return;
    }
    printf("t:   type %d, blocks %s, bfree %s, bavail %s, files %s, made %ld, mode %o, uid %u, gid %u, "
           "nlink %ld, flags %#lx\n",
           f.f_type == TMPFS_MAGIC, cnt((long)f.f_blocks, half_blocks), cnt((long)f.f_bfree, half_blocks),
           cnt((long)f.f_bavail, half_blocks), cnt((long)f.f_files, half_files),
           (long)(f.f_files - f.f_ffree), (unsigned)s.st_mode, (unsigned)s.st_uid, (unsigned)s.st_gid,
           (long)s.st_nlink, (long)f.f_flags);
}

/* One mount over D with source "tmpfs": its answer, what statfs
 * says, and the unmount's answer. */
static void one(const char *data)
{
    long r = mount("tmpfs", D, "tmpfs", 0, data);
    printf("t: [%s] %s\n", shown(data), res(r));
    if (r == 0) {
        describe();
        r = umount2(D, 0);
        if (r != 0)
            printf("t:   umount %s\n", en(errno));
    }
}

/* A mount ours refuses by design (syscall/ABI.md): its answer on a
 * "d: " line, and unmounted where it was taken. */
static void differs(const char *data)
{
    long r = mount("tmpfs", D, "tmpfs", 0, data);
    printf("d: [%s] %s\n", shown(data), res(r));
    if (r == 0)
        umount2(D, 0);
}

static long blocks_of(const char *data)
{
    struct statfs f;
    if (mount("tmpfs", D, "tmpfs", 0, data) != 0)
        return -1;
    statfs(D, &f);
    umount2(D, 0);
    return (long)f.f_blocks;
}

static const char *accepted[] = {
    NULL, "", ",", ",,", "size=64k,mode=700", "size=64k", "size=0", "size=1", "size=4095", "size=4096",
    "size=4097", "size=1k", "size=1K", "size=1m", "size=1M", "size=1g", "size=1t", "size=1p", "size=0%",
    "size=%", "size=k", "size=k%", "size=0x10", "size=0x10k", "size=0X10", "size=010", "size=0x1e",
    "size=1,size=2m", "size=2m,size=1", "nr_blocks=16", "nr_blocks=0", "nr_blocks=1k", "nr_blocks=0x10",
    "nr_blocks=16,size=1m", "size=1m,nr_blocks=16", "nr_inodes=4", "nr_inodes=0", "nr_inodes=1",
    "nr_inodes=1k", "nr_inodes=0x10", "nr_inodes=k", "mode=700", "mode=0700", "mode=1777", "mode=0",
    "mode=00", "mode=77777", "mode=777777", "mode=37777777777", "mode=+700", "mode=700\n",
    "mode=700,mode=755", "uid=1000", "uid=0x10", "uid=010", "uid=+5", "uid=00", "uid=4294967294",
    "uid=0xfffffffe", "uid=5\n", "gid=1000", "gid=0x10", "gid=1,uid=2,gid=3",
    "uid=1,gid=2,mode=751,size=1m,nr_inodes=9", "huge=never", "huge=always", "huge=within_size",
    "huge=advise", "inode32", "inode64", "noswap", "inode32,inode64", "rw", "async", "dirsync", "nomand",
    "lazytime", "nolazytime", "rw=x", "size=1m,", ",size=1m", "size=1m,,mode=700", NULL,
};

static const char *refused[] = {
    "size=1%k", "size=abc", "size=", "size", "size=12x", "size=0x", "size=0xg", "size=08", "size=-1",
    "size=+1", "size= 1", "size=1 ", "size=1\n", "size=1kk", "size=64k,1", "size=1%%", "nr_blocks=1%",
    "nr_blocks=", "nr_blocks=1k%", "nr_inodes=1%", "nr_inodes=", "nr_inodes", "nr_inodes=4\n",
    "nr_inodes=1k%", "mode=8", "mode=778", "mode=40000000000", "mode=0x1ff", "mode=700\n\n", "mode=",
    "mode", "mode=-1", "mode=700,7", "mode=\n", "mode=0x", "uid=4294967295", "uid=4294967296", "uid=",
    "uid", "uid=-1", "uid=a", "uid=0x", "uid=0xffffffff", "uid=08", "gid=4294967295", "gid=", "bogus=1",
    "bogus", "=1", "=", "size=1m,=x", "Size=1m", "SIZE=1m", "inode64=1", "noswap=", "huge=bogus", "huge",
    "huge=deny", "huge=force", "huge=Never", "huge=", "huge=never,huge=bogus", "huge=nev", "huge=never\n",
    "mpol=default", "mpol=bind:0", "mpol=bogus", "quota", "usrquota", "grpquota",
    "usrquota_block_hardlimit=1m", "source=x", "source=", "source", "source=x,source=y", "noatime",
    "nodev", "nosuid", "noexec", "relatime", "strictatime", "defaults", "user_xattr", "ro,1", ",1",
    "size=1m,,5", "uid=1,2", "x=1,2", "size=1m,a", NULL,
};

static void pages(void)
{
    /* 1.2's case: size=64k,mode=700 filled. */
    long r = mount("tmpfs", D, "tmpfs", 0, "size=64k,mode=700");
    printf("t: small: %s\n", res(r));
    describe();
    int fd = open(D "/fill", O_WRONLY | O_CREAT, 0644);
    char page[4096];
    memset(page, 'f', sizeof page);
    long total = 0, w;
    while ((w = write(fd, page, sizeof page)) > 0)
        total += w;
    printf("t: fill wrote %ld, then %s\n", total, en(errno));
    describe();
    printf("t: when full: mkdir %s, ftruncate to 1 MB %s\n", res(mkdir(D "/dd", 0755)), res(ftruncate(fd, 1 << 20)));
    long w1 = pwrite(fd, "x", 1, 65536);
    printf("t: when full: a byte past the pages %s; one inside a page %ld\n", res(w1), (long)pwrite(fd, "x", 1, 10));
    printf("t: umount with a file open: %s\n", res(umount2(D, 0)));
    close(fd);
    printf("t: umount after its close: %s\n", res(umount2(D, 0)));

    /* A write cut short at the limit. */
    mount("tmpfs", D, "tmpfs", 0, "size=8k");
    fd = open(D "/f", O_WRONLY | O_CREAT, 0644);
    char big[10000];
    memset(big, 1, sizeof big);
    long w2 = write(fd, big, sizeof big);
    long w3 = write(fd, big, sizeof big);
    printf("t: size=8k: a write of 10000 %ld; the next %s\n", w2, res(w3));
    close(fd);
    printf("t: umount: %s\n", res(umount2(D, 0)));

    /* What charges a page and what gives it back. */
    struct statfs f;
    mount("tmpfs", D, "tmpfs", 0, "size=16k,nr_inodes=3");
    fd = open(D "/a", O_RDWR | O_CREAT, 0644);
    statfs(D, &f);
    printf("t: an empty file: bfree %ld, ffree %ld\n", (long)f.f_bfree, (long)f.f_ffree);
    pwrite(fd, "x", 1, 8192);
    statfs(D, &f);
    printf("t: a byte at 8192: bfree %ld\n", (long)f.f_bfree);
    ftruncate(fd, 0);
    statfs(D, &f);
    printf("t: truncated to 0: bfree %ld\n", (long)f.f_bfree);
    close(fd);
    unlink(D "/a");
    statfs(D, &f);
    printf("t: unlinked: ffree %ld\n", (long)f.f_ffree);
    printf("t: umount: %s\n", res(umount2(D, 0)));
}

static void nodes(void)
{
    struct statfs f;
    char p[64];
    mount("tmpfs", D, "tmpfs", 0, "nr_inodes=4");
    statfs(D, &f);
    printf("t: nr_inodes=4: files %ld, ffree %ld\n", (long)f.f_files, (long)f.f_ffree);
    for (int i = 0; i < 5; i++) {
        snprintf(p, sizeof p, D "/f%d", i);
        int r = open(p, O_WRONLY | O_CREAT, 0644);
        int e = errno;
        statfs(D, &f);
        printf("t: create %d: %s, ffree %ld\n", i, r >= 0 ? "0" : en(e), (long)f.f_ffree);
        if (r >= 0)
            close(r);
    }
    printf("t: full of nodes: mkdir %s\n", res(mkdir(D "/d", 0755)));
    int fd = open(D "/f0", O_WRONLY | O_CREAT, 0644);
    printf("t: full: O_CREAT of a name there %s\n", res(fd));
    if (fd >= 0)
        close(fd);
    printf("t: full: O_CREAT|O_EXCL of it %s, mkdir of it %s\n",
           res(open(D "/f0", O_WRONLY | O_CREAT | O_EXCL, 0644)), res(mkdir(D "/f0", 0755)));
    int keep = open(D "/f1", O_RDONLY);
    unlink(D "/f1");
    statfs(D, &f);
    printf("t: unlinked and open: ffree %ld; umount %s\n", (long)f.f_ffree, res(umount2(D, 0)));
    close(keep);
    statfs(D, &f);
    printf("t: closed: ffree %ld\n", (long)f.f_ffree);
    unlink(D "/f0");
    statfs(D, &f);
    printf("t: unlinked: ffree %ld\n", (long)f.f_ffree);
    long m1 = mkdir(D "/d", 0755), m2 = mkdir(D "/d/e", 0755);
    printf("t: mkdir %s, mkdir under it %s\n", res(m1), m1 == 0 && m2 != 0 ? en(errno) : res(m2));
    statfs(D, &f);
    printf("t: directories: ffree %ld\n", (long)f.f_ffree);
    long r1 = rmdir(D "/d/e"), r2 = rmdir(D "/d");
    statfs(D, &f);
    printf("t: rmdir %s, %s: ffree %ld\n", r1 == 0 ? "0" : "failed", res(r2), (long)f.f_ffree);
    printf("t: umount: %s\n", res(umount2(D, 0)));

    mount("tmpfs", D, "tmpfs", 0, "nr_inodes=1");
    long c = open(D "/a", O_WRONLY | O_CREAT, 0644);
    int ce = errno;
    printf("t: nr_inodes=1: create %s, mkdir %s\n", c >= 0 ? "0" : en(ce), res(mkdir(D "/a", 0755)));
    printf("t: umount: %s\n", res(umount2(D, 0)));
}

static void unmounts(void)
{
    mount("tmpfs", D, "tmpfs", 0, "nr_inodes=8,size=8k");
    mkdir(D "/a", 0755);
    mkdir(D "/a/b", 0755);
    int fd = open(D "/a/b/f", O_WRONLY | O_CREAT, 0644);
    write(fd, "hello", 5);
    printf("t: a file open two down: umount %s\n", res(umount2(D, 0)));
    close(fd);
    int dfd = open(D "/a/b", O_RDONLY | O_DIRECTORY);
    printf("t: a directory open: umount %s\n", res(umount2(D, 0)));
    close(dfd);
    dfd = open(D, O_RDONLY | O_DIRECTORY);
    printf("t: its root open: umount %s\n", res(umount2(D, 0)));
    close(dfd);
    chdir(D "/a");
    printf("t: a cwd inside: umount %s\n", res(umount2(D, 0)));
    chdir("/");
    printf("t: with its tree and nothing held: umount %s\n", res(umount2(D, 0)));
    printf("t: the tree gone: %s\n", res(access(D "/a", F_OK)));
    printf("t: again: umount %s\n", res(umount2(D, 0)));

    mount("tmpfs", D, "tmpfs", 0, 0);
    mkdir(D "/a", 0755);
    chdir(D "/a");
    rmdir(D "/a");
    printf("t: a removed cwd inside: umount %s\n", res(umount2(D, 0)));
    chdir("/");
    printf("t: released: umount %s\n", res(umount2(D, 0)));

    mount("tmpfs", D, "tmpfs", 0, 0);
    mkdir(D "/x", 0755);
    long in = mount("tmpfs", D "/x", "tmpfs", 0, "size=4k");
    printf("t: a mount inside a tmpfs: %s; rmdir of it %s; the outer's umount %s\n", res(in),
           res(rmdir(D "/x")), res(umount2(D, 0)));
    long i1 = umount2(D "/x", 0), o1 = umount2(D, 0);
    printf("t: the inner's umount %s, then the outer's %s\n", i1 == 0 ? "0" : en(errno), res(o1));

    mount("tmpfs", D, "tmpfs", 0, 0);
    mkdir(D "/y", 0755);
    printf("t: umount of a directory in it %s; of its root with a slash %s\n", res(umount2(D "/y", 0)),
           res(umount2(D "/", 0)));

    mount("tmpfs", D, "tmpfs", 0, 0);
    printf("t: MNT_DETACH: %s\n", res(umount2(D, MNT_DETACH)));
    mount("tmpfs", D, "tmpfs", 0, 0);
    printf("t: MNT_FORCE: %s\n", res(umount2(D, MNT_FORCE)));
    mount("tmpfs", D, "tmpfs", 0, 0);
    long x1 = umount2(D, MNT_EXPIRE);
    int xe = errno;
    printf("t: MNT_EXPIRE: %s, then %s\n", x1 == 0 ? "0" : en(xe), res(umount2(D, MNT_EXPIRE)));

    mount("tmpfs", D, "tmpfs", 0, 0);
    long st = mount("tmpfs", D, "tmpfs", 0, 0);
    printf("d: a second mount on the directory %s\n", res(st));
    umount2(D, 0);
    if (st == 0)
        umount2(D, 0);
}

/* The holds unmounts() does not make (PLAN.md, x-tmpfs-busy): every
 * way a reference from outside the filesystem is kept, each on a
 * fresh mount, with the answer while it is kept and after. */
static int held_fd(void)
{
    mount("tmpfs", D, "tmpfs", 0, 0);
    mkdir(D "/a", 0755);
    int fd = open(D "/a/f", O_WRONLY | O_CREAT, 0644);
    write(fd, "hello", 5);
    close(fd);
    return 0;
}

static void holds(void)
{
    held_fd();
    chdir(D);
    printf("t: a cwd at its root: umount %s\n", res(umount2(D, 0)));
    chdir("/");
    printf("t: left: umount %s\n", res(umount2(D, 0)));

    /* A file of two names, open by the second. */
    held_fd();
    link(D "/a/f", D "/g");
    int fd = open(D "/g", O_RDONLY);
    unlink(D "/a/f");
    printf("t: open by a second name, the first unlinked: umount %s\n", res(umount2(D, 0)));
    unlink(D "/g");
    printf("t: both names unlinked, still open: umount %s\n", res(umount2(D, 0)));
    close(fd);
    printf("t: closed: umount %s\n", res(umount2(D, 0)));

    /* Symbolic links: inside to inside, the link itself, inside to
     * outside (the file held is not the mount's), outside to inside. */
    held_fd();
    symlink("a/f", D "/l");
    fd = open(D "/l", O_RDONLY);
    printf("t: a link's target open, both inside: umount %s\n", res(umount2(D, 0)));
    close(fd);
    fd = open(D "/l", O_PATH | O_NOFOLLOW);
    printf("t: the link itself held (O_PATH|O_NOFOLLOW): umount %s\n", res(umount2(D, 0)));
    close(fd);
    symlink("/etc/motd", D "/out");
    fd = open(D "/out", O_RDONLY);
    printf("t: a link inside to a file outside, open (%d): umount %s\n", fd >= 0, res(umount2(D, 0)));
    close(fd);
    held_fd();
    symlink(D "/a/f", "/tmp/into");
    fd = open("/tmp/into", O_RDONLY);
    printf("t: a link outside to a file inside, open (%d): umount %s\n", fd >= 0, res(umount2(D, 0)));
    close(fd);
    unlink("/tmp/into");
    printf("t: closed: umount %s\n", res(umount2(D, 0)));

    /* Each EAGAIN marks the mount for the next operation. */
    held_fd();
    struct stat st;
    printf("t: MNT_EXPIRE mark %s\n", res(umount2(D, MNT_EXPIRE)));
    printf("t: stat root %s\n", res(stat(D, &st)));
    printf("t: expire after stat root %s\n", res(umount2(D, MNT_EXPIRE)));
    printf("t: stat file %s\n", res(stat(D "/a/f", &st)));
    printf("t: expire after stat file %s\n", res(umount2(D, MNT_EXPIRE)));
    printf("t: stat missing %s\n", res(stat(D "/missing", &st)));
    printf("t: expire after missing %s\n", res(umount2(D, MNT_EXPIRE)));
    fd = open(D "/a/f", O_RDONLY);
    printf("t: open and close %s\n", fd < 0 ? en(errno) : res(close(fd)));
    printf("t: expire after open %s\n", res(umount2(D, MNT_EXPIRE)));
    printf("t: expire untouched %s\n", res(umount2(D, MNT_EXPIRE)));

    /* Descriptors: O_PATH, a duplicate, one a child inherited, one in
     * flight over an AF_UNIX socket. */
    held_fd();
    fd = open(D "/a/f", O_PATH);
    printf("t: an O_PATH descriptor: umount %s\n", res(umount2(D, 0)));
    close(fd);
    fd = open(D "/a/f", O_RDONLY);
    int d2 = dup(fd);
    close(fd);
    printf("t: a duplicate, the first closed: umount %s\n", res(umount2(D, 0)));
    close(d2);
    printf("t: closed: umount %s\n", res(umount2(D, 0)));

    held_fd();
    int go[2], back[2];
    char c = 0;
    pipe(go);
    pipe(back);
    fd = open(D "/a/f", O_RDONLY);
    pid_t pid = fork();
    if (pid == 0) {
        write(back[1], &c, 1);
        read(go[0], &c, 1);
        _exit(0);
    }
    read(back[0], &c, 1);
    close(fd);
    printf("t: a descriptor a child inherited: umount %s\n", res(umount2(D, 0)));
    write(go[1], &c, 1);
    waitpid(pid, NULL, 0);
    printf("t: the child gone: umount %s\n", res(umount2(D, 0)));

    held_fd();
    pid = fork();
    if (pid == 0) {
        chdir(D "/a");
        write(back[1], &c, 1);
        read(go[0], &c, 1);
        _exit(0);
    }
    read(back[0], &c, 1);
    printf("t: another process's cwd inside: umount %s\n", res(umount2(D, 0)));
    write(go[1], &c, 1);
    waitpid(pid, NULL, 0);
    printf("t: the process gone: umount %s\n", res(umount2(D, 0)));

    held_fd();
    int sv[2];
    socketpair(AF_UNIX, SOCK_STREAM, 0, sv);
    fd = open(D "/a/f", O_RDONLY);
    union {
        struct cmsghdr h;
        char buf[CMSG_SPACE(sizeof(int))];
    } u;
    memset(&u, 0, sizeof u);
    struct iovec iov = { &c, 1 };
    struct msghdr mh = { .msg_iov = &iov, .msg_iovlen = 1, .msg_control = u.buf, .msg_controllen = sizeof u.buf };
    u.h.cmsg_level = SOL_SOCKET;
    u.h.cmsg_type = SCM_RIGHTS;
    u.h.cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(&u.h), &fd, sizeof(int));
    long sent = sendmsg(sv[0], &mh, 0);
    close(fd);
    printf("t: a descriptor in flight on a socket (sent %ld): umount %s\n", sent, res(umount2(D, 0)));
    close(sv[0]);
    close(sv[1]);
    printf("t: the socket closed: umount %s\n", res(umount2(D, 0)));

    /* A mount on a directory two down, and the directory between
     * removed from above: the covered directory is held. */
    held_fd();
    mkdir(D "/a/m", 0755);
    long in = mount("tmpfs", D "/a/m", "tmpfs", 0, "size=4k");
    printf("t: a mount two down (%s): umount %s\n", res(in), res(umount2(D, 0)));
    printf("t: its umount %s, then the outer's %s\n", res(umount2(D "/a/m", 0)), res(umount2(D, 0)));

    /* A program run from a file of the mount: its mm holds a reference
     * to the executable's vnode until the address space is freed, so
     * umount answers EBUSY until the program exits. */
    held_fd();
    int in_fd = open("/bin/busybox", O_RDONLY), out_fd = open(D "/cat", O_WRONLY | O_CREAT, 0755);
    static char block[65536];
    long k;
    while ((k = read(in_fd, block, sizeof block)) > 0)
        write(out_fd, block, k);
    close(in_fd);
    close(out_fd);
    int hold[2];
    pipe(hold);
    pid = vfork();
    if (pid == 0) {
        dup2(hold[0], 0);
        close(hold[1]);
        execl(D "/cat", "cat", (char *)NULL);
        _exit(127);
    }
    close(hold[0]);
    long ex = umount2(D, 0);
    printf("t: a program running from a file of the mount: umount %s\n", res(ex));
    close(hold[1]);
    int ws = 0;
    waitpid(pid, &ws, 0);
    printf("t: the program ran and ended: %d\n", WIFEXITED(ws) ? WEXITSTATUS(ws) : -1);
    if (ex != 0)
        umount2(D, 0);
    close(go[0]);
    close(go[1]);
    close(back[0]);
    close(back[1]);
}

static void targets(void)
{
    printf("t: on a file: %s; with an option refused %s; on no such name %s\n",
           res(mount("tmpfs", "/bin/t_tmpmount", "tmpfs", 0, 0)),
           res(mount("tmpfs", "/bin/t_tmpmount", "tmpfs", 0, "bogus")),
           res(mount("tmpfs", "/mnt/nope", "tmpfs", 0, "bogus")));
    long r = mount(NULL, D, "tmpfs", 0, 0);
    printf("t: a NULL source: %s\n", res(r));
    if (r == 0)
        umount2(D, 0);
    r = mount(NULL, D, "tmpfs", 0, "source=x");
    printf("t: source=x with no source: %s\n", res(r));
    if (r == 0)
        umount2(D, 0);
    r = mount(NULL, D, "tmpfs", 0, "source=,1");
    printf("t: source=,1 with no source: %s\n", res(r));
    if (r == 0)
        umount2(D, 0);
    struct { unsigned long f; const char *name; } fl[] = {
        { MS_NOSUID | MS_NODEV | MS_NOEXEC, "nosuid,nodev,noexec" }, { MS_NOATIME, "noatime" },
        { MS_SYNCHRONOUS, "sync" }, { MS_DIRSYNC, "dirsync" }, { MS_MGC_VAL, "MS_MGC_VAL" },
        { MS_SILENT, "silent" },
    };
    for (unsigned i = 0; i < sizeof fl / sizeof fl[0]; i++) {
        r = mount("tmpfs", D, "tmpfs", fl[i].f, 0);
        printf("t: flags %s: %s\n", fl[i].name, res(r));
        if (r == 0) {
            describe();
            umount2(D, 0);
        }
    }
}

/* An open's answer, its descriptor closed. */
static const char *op(const char *path, int flags)
{
    int fd = open(path, flags, 0644);
    if (fd < 0)
        return en(errno);
    close(fd);
    return "0";
}

/* The writing calls on one path of a read-only mount over D. */
static void ro_calls(const char *tag, const char *p)
{
    printf("t: %s %s: open WRONLY %s, RDWR %s, RDONLY|CREAT %s, WRONLY|CREAT %s, CREAT|EXCL %s, "
           "RDONLY|TRUNC %s, WRONLY|APPEND %s, DIRECTORY|TRUNC %s, PATH|CREAT %s, RDONLY %s\n",
           tag, p, op(p, O_WRONLY), op(p, O_RDWR), op(p, O_RDONLY | O_CREAT), op(p, O_WRONLY | O_CREAT),
           op(p, O_RDONLY | O_CREAT | O_EXCL), op(p, O_RDONLY | O_TRUNC), op(p, O_WRONLY | O_APPEND),
           op(p, O_RDONLY | O_DIRECTORY | O_TRUNC), op(p, O_PATH | O_CREAT), op(p, O_RDONLY));
    printf("t: %s %s: mkdir %s, rmdir %s, unlink %s, rmdir by unlinkat %s, mkdirat %s, truncate %s\n",
           tag, p, res(mkdir(p, 0755)), res(rmdir(p)), res(unlink(p)),
           res(unlinkat(AT_FDCWD, p, AT_REMOVEDIR)), res(mkdirat(AT_FDCWD, p, 0700)), res(truncate(p, 0)));
    struct timespec omit[2] = { { 0, UTIME_OMIT }, { 0, UTIME_OMIT } };
    struct timespec some[2] = { { 1, 0 }, { 2, 0 } };
    printf("t: %s %s: chmod %s, chown %s, lchown %s, utimensat now %s, times %s, omit %s, "
           "access W %s, R %s\n",
           tag, p, res(chmod(p, 0700)), res(chown(p, 0, 0)), res(lchown(p, 0, 0)),
           res(utimensat(AT_FDCWD, p, NULL, 0)), res(utimensat(AT_FDCWD, p, some, 0)),
           res(utimensat(AT_FDCWD, p, omit, 0)), res(access(p, W_OK)), res(access(p, R_OK)));
    printf("t: %s %s: symlink %s, symlinkat %s, link to it %s, linkat to it %s, link of it %s, "
           "linkat of it %s\n",
           tag, p, res(symlink("t", p)), res(symlinkat("t", AT_FDCWD, p)), res(link("/bin/t_tmpmount", p)),
           res(linkat(AT_FDCWD, "/bin/t_tmpmount", AT_FDCWD, p, 0)), res(link(p, D "/z")),
           res(linkat(AT_FDCWD, p, AT_FDCWD, D "/z", AT_SYMLINK_FOLLOW)));
}

/* A read-only mount over D: the calls on its root, on a name not in
 * it and under one, through a descriptor of the root, and what still
 * reads. */
static void ro_mount(const char *tag)
{
    ro_calls(tag, D);
    ro_calls(tag, D "/.");
    ro_calls(tag, D "/x");
    ro_calls(tag, D "/x/y");
    int d = open(D, O_RDONLY | O_DIRECTORY);
    printf("t: %s fd: ftruncate %s, fchmod %s, fchown %s, futimens %s, write %s, fsync %s, "
           "openat a create %s, mkdirat %s, fchmodat %s\n",
           tag, res(ftruncate(d, 0)), res(fchmod(d, 0700)), res(fchown(d, 0, 0)), res(futimens(d, NULL)),
           res(write(d, "x", 1)), res(fsync(d)), op(D "/y", O_WRONLY | O_CREAT),
           res(mkdirat(d, "y", 0700)), res(fchmodat(d, ".", 0700, 0)));
    close(d);
    DIR *dir = opendir(D);
    int ents = 0;
    while (dir != NULL && readdir(dir) != NULL)
        ents++;
    if (dir != NULL)
        closedir(dir);
    struct stat s;
    long st = stat(D "/.", &s);
    printf("t: %s reads: entries %d, stat %s, mode %o\n", tag, ents, res(st), st == 0 ? (unsigned)s.st_mode : 0);
    /* O_CREAT through a dangling link, outside the mount, into it. */
    long sl = symlink(D "/new", "/tmp/rolink");
    printf("t: %s a create through a link into it: link %s, open %s, after it %s\n", tag, res(sl),
           op("/tmp/rolink", O_WRONLY | O_CREAT), res(access(D "/new", F_OK)));
    unlink("/tmp/rolink");
    describe();
}

static void rdonly(void)
{
    long r = mount("tmpfs", D, "tmpfs", MS_RDONLY, 0);
    printf("t: MS_RDONLY: %s\n", res(r));
    if (r == 0) {
        ro_mount("ro");
        printf("t:   umount %s\n", res(umount2(D, 0)));
    }
    r = mount("tmpfs", D, "tmpfs", 0, "ro,size=1m,mode=700");
    printf("t: ro in the data: %s\n", res(r));
    if (r == 0) {
        ro_mount("dro");
        umount2(D, 0);
    }
    /* The data's superblock flags against mount(2)'s: each mount's
     * f_flags and whether it takes a directory. */
    struct { unsigned long f; const char *d; } sb[] = {
        { 0, "ro" }, { 0, "sync" }, { 0, "mand" }, { 0, "ro=x,1" }, { 0, "ro=1" }, { 0, "ro=" },
        { 0, "rw=x" }, { 0, "ro,rw" }, { 0, "rw,ro" }, { 0, "ro,ro" }, { MS_RDONLY, "rw" }, { MS_RDONLY, "ro" },
        { 0, "sync,async" }, { 0, "async,sync" }, { MS_SYNCHRONOUS, "async" }, { MS_SYNCHRONOUS, "sync" },
        { 0, "sync=0" }, { 0, "mand,nomand" }, { 0, "nomand,mand" }, { MS_MANDLOCK, "nomand" },
        { MS_MANDLOCK, "" }, { 0, "mand=0" }, { 0, "ro,sync,mand" }, { MS_RDONLY | MS_SYNCHRONOUS | MS_MANDLOCK, "" },
        { 0, "dirsync,ro" }, { 0, "lazytime" }, { MS_RDONLY, "size=bad" }, { 0, "ro,size=bad" },
        { MS_RDONLY | MS_NOSUID | MS_NODEV | MS_NOEXEC | MS_NOATIME, "mand" },
    };
    for (unsigned i = 0; i < sizeof sb / sizeof sb[0]; i++) {
        r = mount("tmpfs", D, "tmpfs", sb[i].f, sb[i].d);
        printf("t: flags %#lx, [%s]: %s\n", sb[i].f, sb[i].d, res(r));
        if (r == 0) {
            printf("t:   mkdir %s\n", res(mkdir(D "/x", 0700)));
            describe();
            umount2(D, 0);
        }
    }
}

/* The remounts (PLAN.md, x-tmpfs-remount; syscall/ABI.md, mount), as
 * the reference kernel answers them, measured 2026-12-10:
 * EBUSY for a remount read-only while a file is open for writing
 * (a reader or a directory open does not), 0 otherwise; after it,
 * every writing call EROFS as at a mount's ro; back to read-write 0;
 * size= and nr_inodes= taken, below what is used EINVAL; the type
 * string (NULL, "proc", "fuse") ignored; uid=, gid=, mode= parsed and
 * not applied; MS_BIND or MS_MOVE beside MS_REMOUNT ignored. */
static void remounts(void)
{
    /* An explicit size, as the lines before this one use: the default's
     * pages are half of one machine's memory, and a used page makes
     * bfree a raw number the two machines do not share. */
    long r = mount("tmpfs", D, "tmpfs", 0, "size=1m");
    printf("t: remounts: mount %s\n", res(r));
    if (r != 0)
        return;
    int fd = open(D "/f", O_WRONLY | O_CREAT, 0644);
    printf("t: remounts: create %s\n", res(fd));
    write(fd, "hello", 5);
    printf("t: remounts: ro with a writer open %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    close(fd);
    fd = open(D "/f", O_RDWR);
    printf("t: remounts: the refused remount left it writable %s\n", res(write(fd, "!", 1)));
    close(fd);
    fd = open(D "/f", O_RDWR);
    printf("t: remounts: ro with a writer open RDWR %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    close(fd);
    fd = open(D "/f", O_RDONLY);
    int d = open(D, O_RDONLY | O_DIRECTORY);
    printf("t: remounts: ro with a reader and a directory open %s\n",
           res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    close(fd);
    close(d);
    printf("t: remounts: ro with nothing open %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    describe();
    ro_calls("remount-ro", D);
    printf("t: remounts: back rw %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, 0)));
    describe();
    fd = open(D "/f", O_WRONLY | O_APPEND);
    printf("t: remounts: an append open after it %s\n", res(fd));
    printf("t: remounts: ro with the append open %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    close(fd);
    printf("t: remounts: ro after the append close %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    printf("t: remounts: back rw %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, 0)));
    fd = open(D "/f", O_RDWR | O_TRUNC);
    printf("t: remounts: a truncating open %s\n", res(fd));
    printf("t: remounts: ro with the truncating open %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    close(fd);
    printf("t: remounts: ro after the truncating close %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    printf("t: remounts: back rw %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, 0)));
    fd = open(D "/f", O_RDONLY);
    printf("t: remounts: ro then rw with a reader open %s %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)),
           res(mount(D, D, "tmpfs", MS_REMOUNT, 0)));
    close(fd);

    /* The count of writer opens: a dup and a forked child's descriptor
     * each hold it, and one an open that fails after the filesystem
     * was asked gives it back. */
    fd = open(D "/g", O_WRONLY | O_CREAT, 0644);
    int d2 = dup(fd);
    printf("t: remounts: ro with a writer and its dup %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    close(fd);
    printf("t: remounts: ro with only the dup %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    int go2[2], back2[2];
    char c2 = 0;
    pipe(go2);
    pipe(back2);
    pid_t pid2 = fork();
    if (pid2 == 0) {
        write(back2[1], &c2, 1);
        read(go2[0], &c2, 1);
        _exit(0);
    }
    read(back2[0], &c2, 1);
    close(d2);
    printf("t: remounts: ro with a forked child's %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    write(go2[1], &c2, 1);
    waitpid(pid2, NULL, 0);
    printf("t: remounts: ro with the child gone %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    printf("t: remounts: back rw %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, 0)));

    /* A writer open that fails after the filesystem was asked: a full
     * descriptor table is found after the open here (syscall/ABI.md),
     * so the count is raised and given back before the call answers;
     * the open's own answer is a "d:" line (the reference finds the
     * full table before it opens, and makes no file). */
    int many[1100], nmany = 0;
    for (int i = 0; i < 1100; i++) {
        many[i] = open("/dev/null", O_RDONLY);
        if (many[i] < 0)
            break;
        nmany++;
    }
    int wfd = open(D "/w", O_WRONLY | O_CREAT, 0644);
    printf("d: remounts: a writer open with the table full %s\n", res(wfd));
    for (int i = 0; i < nmany; i++)
        close(many[i]);
    printf("t: remounts: ro after the failed writer open %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    printf("t: remounts: back rw %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, 0)));

    /* The limits a remount changes. */
    umount2(D, 0);
    mount("tmpfs", D, "tmpfs", 0, "size=1m");
    fd = open(D "/big", O_WRONLY | O_CREAT, 0644);
    static char page[4096];
    memset(page, 'b', sizeof page);
    long total = 0, w;
    while ((w = write(fd, page, sizeof page)) > 0)
        total += w;
    close(fd);
    printf("t: remounts: size=1m, %ld bytes written\n", total);
    describe();
    printf("t: remounts: size=64k below the used %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "size=64k")));
    describe();
    printf("t: remounts: size=2m grows %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "size=2m")));
    describe();
    printf("t: remounts: a shrink to above the used (size=1500k) %s\n",
           res(mount(D, D, "tmpfs", MS_REMOUNT, "size=1500k")));
    describe();
    printf("t: remounts: size=2m again %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "size=2m")));
    describe();
    fd = open(D "/more", O_WRONLY | O_CREAT, 0644);
    printf("t: remounts: a create after the grow %s\n", res(fd));
    if (fd >= 0)
        close(fd);
    printf("t: remounts: size=0, no limit %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "size=0")));
    describe();

    umount2(D, 0);
    mount("tmpfs", D, "tmpfs", 0, "nr_inodes=8");
    describe();
    for (int i = 0; i < 4; i++) {
        char p[32];
        snprintf(p, sizeof p, D "/n%d", i);
        fd = open(p, O_WRONLY | O_CREAT, 0644);
        if (fd >= 0)
            close(fd);
    }
    printf("t: remounts: nr_inodes=2 below the used %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "nr_inodes=2")));
    describe();
    fd = open(D "/n9", O_WRONLY | O_CREAT, 0644);
    printf("t: remounts: a create past the refused %s\n", res(fd));
    if (fd >= 0)
        close(fd);
    printf("t: remounts: nr_inodes=16 grows %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "nr_inodes=16")));
    describe();
    fd = open(D "/n9", O_WRONLY | O_CREAT, 0644);
    printf("t: remounts: a create after the grow %s\n", res(fd));
    if (fd >= 0)
        close(fd);
    printf("t: remounts: nr_inodes=0, none %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "nr_inodes=0")));
    describe();
    /* A limit added over none is refused here and by the reference
     * kernel alike (measured: EINVAL), so this is a compared line; the
     * mount is put back to none for the lines after. */
    printf("t: remounts: a limit added over none (nr_inodes=16) %s\n",
           res(mount(D, D, "tmpfs", MS_REMOUNT, "nr_inodes=16")));
    printf("t: remounts: nr_inodes=0 again %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "nr_inodes=0")));

    /* The shape of the call. */
    printf("t: remounts: no type %s\n", res(mount(NULL, D, NULL, MS_REMOUNT, 0)));
    printf("t: remounts: a type the mount is not %s\n", res(mount(D, D, "proc", MS_REMOUNT, 0)));
    printf("t: remounts: the type fuse %s\n", res(mount(D, D, "fuse", MS_REMOUNT, 0)));
    printf("t: remounts: with MS_BIND too %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_BIND, 0)));
    printf("t: remounts: with MS_MOVE too %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_MOVE, 0)));
    printf("t: remounts: a missing target %s\n", res(mount("/mnt/nope", "/mnt/nope", "tmpfs", MS_REMOUNT, 0)));
    printf("t: remounts: a directory that is no mount %s\n", res(mount("/mnt", "/mnt", "tmpfs", MS_REMOUNT, 0)));
    printf("t: remounts: MS_RDONLY with rw in the data %s\n",
           res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, "rw")));
    describe();
    printf("t: remounts: ro in the data %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "ro")));
    describe();
    printf("t: remounts: ro of an ro mount %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_RDONLY, 0)));
    printf("t: remounts: rw in the data of it %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "rw")));
    describe();
    printf("t: remounts: MS_NOSUID %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT | MS_NOSUID, 0)));
    describe();
    printf("t: remounts: uid=, gid= and mode= %s\n",
           res(mount(D, D, "tmpfs", MS_REMOUNT, "uid=1,gid=2,mode=0700")));
    describe();
    printf("t: remounts: an option refused %s\n", res(mount(D, D, "tmpfs", MS_REMOUNT, "bogus=1")));
    printf("t: remounts: umount %s\n", res(umount2(D, 0)));
}

static void resize(unsigned long flags, const char *opts)
{
    int r = mount(D, D, "tmpfs", MS_REMOUNT | flags, opts);
    printf("t: remount %s%s -> %s\n", flags ? "ro " : "", opts, res(r));
    describe();
}

static void shrinking(void)
{
    static char two[8192];
    int r = mount("tmpfs", D, "tmpfs", 0, "size=64k,nr_inodes=10");
    printf("t: shrink mount %s\n", res(r));
    if (r)
        return;
    int fd = open(D "/f", O_CREAT | O_WRONLY, 0644);
    printf("t: two pages %ld\n", (long)write(fd, two, sizeof two));
    close(fd);
    printf("t: extra name %s\n", res(link(D "/f", D "/link")));
    describe();
    resize(0, "size=16k");
    resize(0, "size=8k");
    resize(0, "size=4k");
    resize(0, "nr_inodes=5");
    resize(0, "nr_inodes=3");
    resize(0, "nr_inodes=2");
    fd = open(D "/f", O_WRONLY | O_APPEND);
    printf("t: third page %s\n", res(write(fd, "!", 1)));
    close(fd);
    printf("t: fourth name %s\n", res(link(D "/f", D "/more")));
    resize(0, "size=64k,nr_inodes=10");
    resize(MS_RDONLY, "size=8k,nr_inodes=2");
    resize(MS_RDONLY, "size=4k,nr_inodes=3");
    resize(0, "size=128k,nr_inodes=2");
    resize(0, "size=4k,nr_inodes=20");
    resize(0, "nr_blocks=2,nr_inodes=3");
    resize(0, "size=0,nr_inodes=0");
    resize(0, "size=64k");
    resize(0, "nr_inodes=10");
    printf("t: shrink umount %s\n", res(umount2(D, 0)));
}

static void percents(void)
{
    long b100 = blocks_of("size=100%"), b50 = blocks_of("size=50%"), b10 = blocks_of("size=10%");
    long b1000 = blocks_of("size=1000%"), b1k = blocks_of("size=1k%"), b1 = blocks_of("size=1%,mode=1");
    long b101 = blocks_of("size=101%");
    printf("t: 100%% is all of memory's pages: %d\n", b100 / 2 == half_blocks);
    printf("t: 50%% rounds up: %d; 10%% %d; 1000%% %d; 1k%% %d; 1%% %d; 101%% %d\n",
           b50 == (b100 + 1) / 2, b10 == (b100 * 10 + 99) / 100, b1000 == b100 * 10,
           b1k == (b100 * 1024 + 99) / 100, b1 == (b100 + 99) / 100, b101 == (b100 * 101 + 99) / 100);
}

/* PEB-1237. Each operation has its own inode. Keep both descriptors
 * open across the remounts. Each pair of digits reports whether
 * atime advanced on the first access and on the second. */
static int access_times(int fd, int dir, const char *name)
{
    static const char *paths[] = { D "/f", D "/dir", D "/link", D "/follow" };
    struct timespec old[2] = { { 1, 0 }, { 1, 0 } };
    struct timespec last[4];
    char changes[4][3] = { 0 };
    struct statfs fs;
    struct stat st;
    if (statfs(D, &fs))
        return -1;
    for (int i = 0; i < 4; i++) {
        if (utimensat(AT_FDCWD, paths[i], old, AT_SYMLINK_NOFOLLOW) ||
            lstat(paths[i], &st) || st.st_atime != 1 || st.st_atim.tv_nsec)
            return -1;
        last[i] = st.st_atim;
    }
    for (int pass = 0; pass < 2; pass++) {
        char buf[256];
        /* Wait past the ctime tick, then past the first read. */
        usleep(30000);
        if (lseek(fd, 0, SEEK_SET) || read(fd, buf, 1) != 1 ||
            lseek(dir, 0, SEEK_SET) || syscall(SYS_getdents64, dir, buf, sizeof buf) <= 0 ||
            readlink(D "/link", buf, sizeof buf) != 1 || stat(D "/follow", &st))
            return -1;
        for (int i = 0; i < 4; i++) {
            if (lstat(paths[i], &st))
                return -1;
            struct timespec t = st.st_atim;
            int moved = t.tv_sec > last[i].tv_sec ||
                        (t.tv_sec == last[i].tv_sec && t.tv_nsec > last[i].tv_nsec);
            changes[i][pass] = moved ? '1' : '0';
            last[i] = t;
        }
    }
    printf("t: atime %s flags %#lx read %s dents %s readlink %s follow %s\n",
           name, (unsigned long)fs.f_flags, changes[0], changes[1], changes[2], changes[3]);
    return 0;
}

static void mount_times(void)
{
    static const struct { const char *name; unsigned long flags; } cases[] = {
        { "default", 0 },
        { "remount noatime", MS_REMOUNT | MS_NOATIME },
        { "bare after noatime", MS_REMOUNT },
        { "remount relatime", MS_REMOUNT | MS_RELATIME },
        { "remount strict", MS_REMOUNT | MS_STRICTATIME },
        { "remount both", MS_REMOUNT | MS_NOATIME | MS_STRICTATIME },
        { "noatime", MS_NOATIME },
        { "restore relatime", MS_REMOUNT | MS_RELATIME },
        { "strict", MS_STRICTATIME },
        { "bare after strict", MS_REMOUNT },
        { "remount nodiratime", MS_REMOUNT | MS_NODIRATIME },
        { "both", MS_NOATIME | MS_STRICTATIME },
        { "remount no+rel", MS_REMOUNT | MS_NOATIME | MS_RELATIME },
        { "remount strict+dir", MS_REMOUNT | MS_STRICTATIME | MS_NODIRATIME },
        { "bare after strict+dir", MS_REMOUNT },
    };
    int fd = -1, dir = -1;
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
        unsigned long flags = cases[i].flags;
        if (!(flags & MS_REMOUNT)) {
            if (i) {
                close(fd);
                close(dir);
                printf("t: atime umount %s\n", res(umount2(D, 0)));
            }
            if (mount("tmpfs", D, "tmpfs", flags, NULL))
                goto fail;
            fd = open(D "/f", O_CREAT | O_RDWR, 0600);
            if (fd < 0 || write(fd, "x", 1) != 1 || mkdir(D "/dir", 0700) ||
                symlink("f", D "/link") || symlink("f", D "/follow"))
                goto fail;
            dir = open(D "/dir", O_DIRECTORY | O_RDONLY);
            if (dir < 0)
                goto fail;
        } else if (mount("tmpfs", D, NULL, flags, NULL))
            goto fail;
        if (access_times(fd, dir, cases[i].name))
            goto fail;
        continue;
fail:
        printf("t: atime %s failed %s\n", cases[i].name, en(errno));
        break;
    }
    close(fd);
    close(dir);
    printf("t: atime umount %s\n", res(umount2(D, 0)));
}

/* PEB-1247. Give each operation an old timestamp, even for the
 * read-only case (reset before remounting). */
static void read_times(const char *name, unsigned long flags, int extra)
{
    struct timespec old[2] = { { 1, 0 }, { 1, 0 } };
    char buf[256], moved[12] = { 0 };
    struct iovec vec[2] = { { NULL, 0 }, { buf, 0 } };
    int fd = open(D "/f", O_RDONLY | extra);
    int empty = open(D "/empty", O_RDONLY | extra);
    int dir = open(D, O_DIRECTORY | extra);
    for (int i = 0; i < 11; i++) {
        int f = i == 10 ? dir : i == 9 ? empty : fd;
        struct stat st;
        if (futimens(f, old) || mount("tmpfs", D, NULL, MS_REMOUNT | flags, NULL) ||
            lseek(f, 0, SEEK_SET))
            goto fail;
        long r;
        switch (i) {
        case 0: r = read(f, buf, 0); break;
        case 1: r = pread(f, buf, 0, 1); break;
        case 2: r = readv(f, vec, 2); break;
        case 3: r = readv(f, vec, 0); break;
        case 4: r = read(f, NULL, 0); break;
        case 5: r = syscall(SYS_read, f, 1L, 0); break;
        case 6: r = read(f, buf, 1); break;
        case 7: r = pread(f, buf, 1, 0); break;
        case 8: vec[1].iov_len = 1; r = readv(f, vec, 2); break;
        case 9: r = read(f, buf, 0); break;
        default: r = syscall(SYS_getdents64, f, buf, sizeof buf); break;
        }
        if ((i == 10 ? r <= 0 : r != (i >= 6 && i <= 8)) || fstat(f, &st) ||
            ((flags & MS_RDONLY) && mount("tmpfs", D, NULL, MS_REMOUNT, NULL)))
            goto fail;
        moved[i] = st.st_atime != 1 ? '1' : '0';
    }
    printf("t: %s noatime %d zero %.6s data %.3s empty %c dir %c\n",
           name, !!extra, moved, moved + 6, moved[9], moved[10]);
    goto out;
fail:
    printf("t: %s failed after %s %s\n", name, moved, en(errno));
out:
    close(fd);
    close(empty);
    close(dir);
}

static void noatime(void)
{
    if (mount("tmpfs", D, "tmpfs", MS_STRICTATIME, "mode=777")) {
        printf("t: noatime mount %s\n", en(errno));
        return;
    }
    int fd = open(D "/f", O_CREAT | O_RDWR | O_NOATIME, 0644);
    int wr = open(D "/empty", O_CREAT | O_WRONLY, 0644);
    int dir = open(D, O_DIRECTORY);
    int path = open(D "/f", O_PATH | O_NOATIME);
    char buf;
    printf("t: zero writer %s dir %s create %d path %d\n",
           res(read(wr, &buf, 0)), res(read(dir, &buf, 0)),
           !!(fcntl(fd, F_GETFL) & O_NOATIME), !!(fcntl(path, F_GETFL) & O_NOATIME));
    printf("t: zero path %s\n", res(read(path, NULL, 0)));
    close(path);
    close(wr);
    close(dir);
    write(fd, "x", 1);
    int other = dup(fd);
    for (int i = 0; i < 2; i++) {
        struct timespec old[2] = { { 1, 0 }, { 1, 0 } };
        struct stat st;
        int r = fcntl(other, F_SETFL, i ? O_NOATIME : 0);
        if (futimens(fd, old) || pread(fd, &buf, 1, 0) != 1 || fstat(fd, &st)) {
            printf("t: toggle failed %s\n", en(errno));
            break;
        }
        printf("t: toggle %d ret %d flag %d moved %d\n", i, r,
               !!(fcntl(fd, F_GETFL) & O_NOATIME), st.st_atime != 1);
    }
    close(other);
    close(fd);
    for (int i = 0; i < 2; i++) {
        int extra = i ? O_NOATIME : 0;
        read_times("strict", MS_STRICTATIME, extra);
        read_times("relative", MS_RELATIME, extra);
        read_times("never", MS_NOATIME, extra);
        read_times("ro", MS_RDONLY | MS_STRICTATIME, extra);
    }
    fd = open(D "/f", O_NOATIME);
    fflush(stdout);
    pid_t child = fork();
    if (child == 0) {
        printf("t: drop %s uid %d\n", res(syscall(SYS_setuid, 123)), (int)geteuid());
        printf("t: foreign file %s dir %s path %s\n", res(syscall(SYS_open, D "/f", O_NOATIME, 0)),
               res(openat(AT_FDCWD, D, O_DIRECTORY | O_NOATIME)),
               res(open(D "/f", O_PATH | O_NOATIME)));
        printf("t: foreign keep %s clear %s add %s flags %d\n",
               res(fcntl(fd, F_SETFL, O_NOATIME)), res(fcntl(fd, F_SETFL, 0)),
               res(fcntl(fd, F_SETFL, O_NOATIME | O_APPEND)),
               fcntl(fd, F_GETFL) & (O_APPEND | O_NOATIME));
        int own = open(D "/own", O_CREAT | O_NOATIME, 0644);
        struct stat st;
        printf("t: own uid %d reopen %s clear %s add %s\n",
               fstat(own, &st) ? -1 : (int)st.st_uid, res(open(D "/own", O_NOATIME)),
               res(fcntl(own, F_SETFL, 0)), res(fcntl(own, F_SETFL, O_NOATIME)));
        printf("t: setuid same %s regain %s invalid %s\n", res(syscall(SYS_setuid, 123)),
               res(syscall(SYS_setuid, 0)), res(syscall(SYS_setuid, -1)));
        fflush(stdout);
        _exit(0);
    }
    waitpid(child, NULL, 0);
    close(fd);
    int root = open(D "/own", O_NOATIME);
    printf("t: root foreign %s\n", res(root));
    close(root);
    printf("t: noatime umount %s\n", res(umount2(D, 0)));
}

int main(void)
{
    struct statfs f;
    if (mount("tmpfs", D, "tmpfs", 0, 0) != 0 || statfs(D, &f) != 0) {
        printf("t: no default mount: %s\n", en(errno));
        for (;;)
            pause();
    }
    half_blocks = (long)f.f_blocks;
    half_files = (long)f.f_files;
    umount2(D, 0);
    printf("t: the default's pages and nodes are one count: %d\n", half_blocks == half_files);
    one(accepted[0]);
    for (int i = 1; accepted[i] != NULL; i++)
        one(accepted[i]);
    for (int i = 0; refused[i] != NULL; i++)
        one(refused[i]);
    /* Numbers past 2^52: the reference kernel keeps them modulo 2^64. */
    differs("size=1e");
    differs("size=16e");
    differs("size=99999999999999999999");
    differs("nr_inodes=18014398509481983");
    percents();
    pages();
    nodes();
    unmounts();
    holds();
    targets();
    rdonly();
    remounts();
    shrinking();
    mount_times();
    noatime();
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
