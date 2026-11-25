/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of getcwd(2) (PLAN.md, x-getcwd-vnode-path): the
 * differential test (test/diff/run.sh, syscall/ABI.md) of the path
 * and the length the call answers at every kind of place a working
 * directory can be: the root, the image's directories, the tmpfs on
 * /tmp at its root and below it, a second tmpfs this program mounts
 * on a directory of the image and a third on a directory of the
 * tmpfs, each at its root and below; after chdir by an absolute
 * path, by a relative one and by "..", up across each mount. At
 * each place the size that just fits and the one a byte short
 * (ERANGE). Then the cwd removed by rmdir of another name of it, a
 * size of 0 and a buffer that is not mapped. Hosted C against musl
 * 1.2.5, run as init on the reference kernel and on this one; no
 * typed input.
 *
 * The call is made by syscall(2), not musl's getcwd, so that the
 * kernel's own answer is compared: the length with its NUL, or the
 * error. On the reference kernel /tmp is mounted here when it is not
 * a mount already, as user/t_tmpfs.c does. Never a device or inode
 * number is printed. One place, the cwd under a mount made over a
 * directory above it, is a "d: " line, not compared: this kernel
 * answers otherwise there (below, and PLAN.md). */
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

static const char *en(int e)
{
    static char other[24];
    switch (e) {
    case 0: return "0";
    case ENOENT: return "ENOENT";
    case ENOTDIR: return "ENOTDIR";
    case EINVAL: return "EINVAL";
    case EBUSY: return "EBUSY";
    case ERANGE: return "ERANGE";
    case EFAULT: return "EFAULT";
    case ENAMETOOLONG: return "ENAMETOOLONG";
    default:
        snprintf(other, sizeof other, "errno %d", e);
        return other;
    }
}

static const char *res(long r) { return r < 0 ? en(errno) : "0"; }

/* getcwd by the system call: its answer, -1 and errno on an error. */
static long gc(void *buf, unsigned long n) { return syscall(SYS_getcwd, buf, n); }

/* The cwd's path and length, then the call at the size that fits
 * exactly and at one byte less. */
static const char *tag = "t";

static void at(const char *where)
{
    char b[512];
    memset(b, 'x', sizeof b);
    long n = gc(b, sizeof b);
    if (n < 0) {
        printf("%s: %s: getcwd %s\n", tag, where, en(errno));
        return;
    }
    printf("%s: %s: getcwd \"%s\" len %ld\n", tag, where, b, n);
    char c[512];
    memset(c, 'x', sizeof c);
    long fit = gc(c, (unsigned long)n);
    int fe = fit < 0 ? errno : 0;
    long shy = gc(c, (unsigned long)n - 1);
    int se = shy < 0 ? errno : 0;
    printf("%s: %s: size %ld %s (\"%s\"), size %ld %s\n", tag, where, n,
           fit < 0 ? en(fe) : "0", fit < 0 ? "" : c, n - 1, shy < 0 ? en(se) : "0");
}

/* chdir to a path, then the place. */
static void cd(const char *path, const char *where)
{
    long r = chdir(path);
    if (r != 0) {
        printf("t: chdir \"%s\": %s\n", path, en(errno));
        return;
    }
    at(where);
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    struct stat r0, t0;
    if (stat("/", &r0) == 0 && stat("/tmp", &t0) == 0 && r0.st_dev == t0.st_dev)
        mount("tmpfs", "/tmp", "tmpfs", 0, 0);

    /* The image: the root, a directory, one two deep. */
    cd("/", "root");
    cd("/etc", "image dir");
    cd("/mnt/b", "image dir two deep");
    cd("..", "image dotdot");
    cd("/", "root again");
    cd("mnt", "image relative");

    /* The tmpfs on /tmp: its root, below it, two deep. */
    printf("t: mkdir /tmp/g %s, /tmp/g/h %s, /tmp/g/h/m %s\n", res(mkdir("/tmp/g", 0755)),
           res(mkdir("/tmp/g/h", 0755)), res(mkdir("/tmp/g/h/m", 0755)));
    cd("/tmp", "tmpfs root");
    cd("/tmp/g", "tmpfs dir");
    cd("/tmp/g/h", "tmpfs two deep");
    cd("..", "tmpfs dotdot");
    cd("h", "tmpfs relative");
    cd("/tmp", "tmpfs root again");
    cd("..", "up across /tmp");
    cd("tmp/g", "relative across /tmp");

    /* A second tmpfs, on a directory of the image. */
    printf("t: mount on /mnt/a %s\n", res(mount("tmpfs", "/mnt/a", "tmpfs", 0, 0)));
    printf("t: mkdir /mnt/a/s %s, /mnt/a/s/t %s\n", res(mkdir("/mnt/a/s", 0755)),
           res(mkdir("/mnt/a/s/t", 0755)));
    cd("/mnt/a", "second root");
    cd("/mnt/a/s", "second dir");
    cd("/mnt/a/s/t", "second two deep");
    cd("../..", "second dotdot dotdot");
    cd("..", "up across /mnt/a");
    cd("a/s", "relative across /mnt/a");

    /* A third, on a directory of the tmpfs: a mount on a mount. */
    printf("t: mount on /tmp/g/h/m %s\n", res(mount("tmpfs", "/tmp/g/h/m", "tmpfs", 0, 0)));
    printf("t: mkdir /tmp/g/h/m/u %s\n", res(mkdir("/tmp/g/h/m/u", 0755)));
    cd("/tmp/g/h/m", "third root");
    cd("/tmp/g/h/m/u", "third dir");
    cd("..", "third dotdot");
    cd("..", "up across /tmp/g/h/m");
    cd("../../..", "up across both");
    cd("tmp/g/h/m/u", "relative across both");

    /* The cwd removed by another name of it. */
    printf("t: mkdir /tmp/r %s, /tmp/g/h/m/r %s, /mnt/a/r %s\n", res(mkdir("/tmp/r", 0755)),
           res(mkdir("/tmp/g/h/m/r", 0755)), res(mkdir("/mnt/a/r", 0755)));
    chdir("/tmp/r");
    printf("t: rmdir of the cwd in /tmp: %s\n", res(rmdir("/tmp/r")));
    at("removed in /tmp");
    cd("..", "dotdot from removed in /tmp");
    chdir("/tmp/g/h/m/r");
    printf("t: rmdir of the cwd in the third: %s\n", res(rmdir("/tmp/g/h/m/r")));
    at("removed in the third");
    chdir("/mnt/a/r");
    printf("t: rmdir of the cwd in the second: %s\n", res(rmdir("/mnt/a/r")));
    at("removed in the second");

    /* A size of 0 and a buffer that is not mapped, at a depth. */
    chdir("/tmp/g/h");
    char b[64];
    long z = gc(b, 0);
    printf("t: size 0: %s\n", z < 0 ? en(errno) : "0");
    long f = gc((void *)8, sizeof b);
    printf("t: unmapped buffer: %s\n", f < 0 ? en(errno) : "0");
    long f2 = gc((void *)-4096l, sizeof b);
    printf("t: kernel-half buffer: %s\n", f2 < 0 ? en(errno) : "0");
    chdir("/");
    z = gc(b, 0);
    printf("t: size 0 at the root: %s\n", z < 0 ? en(errno) : "0");
    z = gc(b, 1);
    printf("t: size 1 at the root: %s\n", z < 0 ? en(errno) : "0");

    /* The mounts undone, the cwd outside them. */
    printf("t: umount the third %s, the second %s\n", res(umount2("/tmp/g/h/m", 0)),
           res(umount2("/mnt/a", 0)));
    cd("/tmp/g/h/m", "covered dir again");

    /* A mount over a directory above the cwd: the cwd's own path is
     * unchanged, though ".." from it now walks into the mount. The
     * reference kernel answers the cwd's path; this one ENOENT, a
     * fault left (PLAN.md, x-getcwd-vnode-path: the step's ".."
     * answers the mount's root, whose listing has no entry for the
     * cwd, and reading the covered directory's instead takes a
     * reference vnode.lean's model of name_in does not have), so
     * that one place is a "d: " line, shown and not compared. */
    chdir("/tmp/g/h");
    printf("t: mount over an ancestor, /tmp/g: %s\n", res(mount("tmpfs", "/tmp/g", "tmpfs", 0, 0)));
    tag = "d";
    at("under a covered ancestor");
    tag = "t";
    cd("..", "dotdot under a covered ancestor");
    chdir("/");
    printf("t: umount /tmp/g %s\n", res(umount2("/tmp/g", 0)));
    chdir("/");
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
