/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of mount(2) and umount2(2) for the filesystem type
 * "fuse" (PLAN.md, u1d; files/fuse_mount.c, files/mountcall.c,
 * files/fuse_opts.lean; doc/fuse-survey.md). In test/diff's list: on
 * the reference kernel it loads /lib/fuse.ko first (its image is
 * user/t_fusemount.manifest's, which carries the module; on this
 * kernel finit_module is ENOSYS and nothing needs loading), and the
 * lines that begin "t: " are the same on both kernels.
 *
 * No case needs a daemon: nothing here answers a request (the
 * opcodes are u1e's), and every operation that would ask the daemon
 * on the reference kernel (a stat of the mount's root, an open of
 * it) is done only once the daemon's descriptor is closed, when both
 * kernels answer ENOTCONN. What differs by design is printed on
 * lines that begin "d: ", which test/diff does not compare
 * (syscall/ABI.md, mount: a second mount of one connection, a mount
 * on a mount's root, the root's attributes while connected).
 *
 * Every process is root on this kernel, so mount's EPERM for one
 * that is not cannot be judged here. */
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef MNT_EXPIRE
#define MNT_EXPIRE 4
#endif

static int ours;                        /* finit_module is ENOSYS: this kernel */

static void show(const char *what, long r)
{
    if (r < 0)
        printf("t: %s: -1 %s\n", what, strerror(errno));
    else
        printf("t: %s: %ld\n", what, r);
}

static void dshow(const char *what, long r)
{
    if (r < 0)
        printf("d: %s: -1 %s\n", what, strerror(errno));
    else
        printf("d: %s: %ld\n", what, r);
}

static int dev(void)
{
    int fd = open("/dev/fuse", O_RDWR | O_CLOEXEC);
    if (fd < 0)
        printf("t: open /dev/fuse: -1 %s\n", strerror(errno));
    return fd;
}

static char opts[512];

/* The data string of a mount over fd, with `extra` after the four
 * options every mount needs. */
static const char *std(int fd, const char *extra)
{
    snprintf(opts, sizeof opts, "fd=%d,rootmode=40000,user_id=0,group_id=0%s", fd, extra);
    return opts;
}

static long mnt(const char *src, const char *target, const char *type, unsigned long flags, const void *data)
{
    return syscall(SYS_mount, src, target, type, flags, data);
}

/* A data string refused: fd is fresh and stays unmounted. */
static void refuse(const char *what, int fd, const char *fmt)
{
    char d[256];
    snprintf(d, sizeof d, fmt, fd);
    show(what, mnt("x", "/mnt/a", "fuse", MS_NOSUID | MS_NODEV, d));
}

/* A mount that must be taken and then unmounted, each on a fresh
 * descriptor (a connection is mounted once). */
static void take(const char *what, const char *type, const char *src, unsigned long flags, const char *fmt)
{
    char d[256], line[300];
    int fd = dev();
    snprintf(d, sizeof d, fmt, fd, fd);
    show(what, mnt(src, "/mnt/a", type, flags, d));
    snprintf(line, sizeof line, "%s, umount2", what);
    show(line, umount2("/mnt/a", 0));
    close(fd);
}

int main(void)
{
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    long r = ko < 0 ? -1 : syscall(SYS_finit_module, ko, "", 0);
    ours = r < 0 && errno == ENOSYS;
    if (ko >= 0)
        close(ko);

    int fd = dev();
    if (fd < 0)
        return 1;
    printf("t: open /dev/fuse: ok\n");

    /* The type, and what is checked before it. */
    show("unknown type", mnt("x", "/mnt/a", "nosuchfs", 0, std(fd, "")));
    show("unknown type, missing target", mnt("x", "/nonexistent", "nosuchfs", 0, std(fd, "")));
    show("fuse. with no subtype", mnt("x", "/mnt/a", "fuse.", 0, std(fd, "")));
    show("type NULL", mnt("x", "/mnt/a", NULL, 0, std(fd, "")));
    show("missing target", mnt("x", "/nonexistent", "fuse", 0, std(fd, "")));
    show("target under a file", mnt("x", "/bin/t_fusemount/x", "fuse", 0, std(fd, "")));
    show("type at a bad address", mnt("x", "/mnt/a", (const char *)1, 0, std(fd, "")));
    show("source at a bad address", mnt((const char *)1, "/mnt/a", "fuse", 0, std(fd, "")));
    show("target at a bad address", mnt("x", (const char *)1, "fuse", 0, std(fd, "")));
    show("data at a bad address", mnt("x", "/mnt/a", "fuse", 0, (const void *)1));

    /* The data string. */
    show("data NULL", mnt("x", "/mnt/a", "fuse", 0, NULL));
    refuse("no fd", fd, "rootmode=40000,user_id=0,group_id=0");
    refuse("no rootmode", fd, "fd=%d,user_id=0,group_id=0");
    refuse("no user_id", fd, "fd=%d,rootmode=40000,group_id=0");
    refuse("no group_id", fd, "fd=%d,rootmode=40000,user_id=0");
    refuse("an unknown option", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,bogus=1");
    refuse("an unknown flag", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,bogus");
    refuse("fd not a number", fd, "fd=x%d,rootmode=40000,user_id=0,group_id=0");
    refuse("fd empty", fd, "fd=,rootmode=40000,user_id=0,group_id=0");
    refuse("fd with no value", fd, "fd,rootmode=40000,user_id=0,group_id=0");
    refuse("fd=3=4", fd, "fd=%d=4,rootmode=40000,user_id=0,group_id=0");
    refuse("fd over 32 bits", fd, "fd=4294967296,rootmode=40000,user_id=0,group_id=0");
    refuse("fd a negative", fd, "fd=-1,rootmode=40000,user_id=0,group_id=0");
    refuse("fd 0x with no digit", fd, "fd=0x,rootmode=40000,user_id=0,group_id=0");
    refuse("fd 8 in octal", fd, "fd=08,rootmode=40000,user_id=0,group_id=0");
    refuse("fd with a trailing space", fd, "fd=%d ,rootmode=40000,user_id=0,group_id=0");
    refuse("rootmode 0", fd, "fd=%d,rootmode=0,user_id=0,group_id=0");
    refuse("rootmode 8", fd, "fd=%d,rootmode=8,user_id=0,group_id=0");
    refuse("rootmode a bad type", fd, "fd=%d,rootmode=170000,user_id=0,group_id=0");
    refuse("rootmode in hex", fd, "fd=%d,rootmode=0x4000,user_id=0,group_id=0");
    refuse("user_id -1", fd, "fd=%d,rootmode=40000,user_id=4294967295,group_id=0");
    refuse("group_id -1", fd, "fd=%d,rootmode=40000,user_id=0,group_id=4294967295");
    refuse("allow_other=1", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,allow_other=1");
    refuse("default_permissions=", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,default_permissions=");
    refuse("blksize", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,blksize=512");
    refuse("max_read empty", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,max_read=");
    refuse("subtype empty", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,subtype=");
    refuse("subtype with no value", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,subtype");
    refuse("two subtypes", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,subtype=a,subtype=b");
    refuse("source in data and in the call", fd, "fd=%d,rootmode=40000,user_id=0,group_id=0,source=y");
    {
        char d[128];
        snprintf(d, sizeof d, "fd=%d,rootmode=40000,user_id=0,group_id=0,subtype=b", fd);
        show("a subtype in the type and in data", mnt("x", "/mnt/a", "fuse.a", 0, d));
    }

    /* The descriptor. */
    refuse("fd not open", fd, "fd=99,rootmode=40000,user_id=0,group_id=0");
    {
        int other = open("/bin/t_fusemount", O_RDONLY | O_CLOEXEC);
        show("fd not /dev/fuse", mnt("x", "/mnt/a", "fuse", 0, std(other, "")));
        close(other);
        int path = open("/dev/fuse", O_PATH | O_CLOEXEC);
        show("fd an O_PATH of /dev/fuse", mnt("x", "/mnt/a", "fuse", 0, std(path, "")));
        close(path);
    }
    {
        int f2 = dev();
        show("target not a directory", mnt("x", "/bin/t_fusemount", "fuse", 0, std(f2, "")));
        show("its connection again", mnt("x", "/mnt/a", "fuse", 0, std(f2, "")));
        close(f2);
        f2 = dev();
        char d[128];
        snprintf(d, sizeof d, "fd=%d,rootmode=100644,user_id=0,group_id=0", f2);
        show("rootmode a file over a directory", mnt("x", "/mnt/a", "fuse", 0, d));
        close(f2);
    }

    /* Mounts taken, and unmounted. */
    take("a mount", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=%d,rootmode=40000,user_id=0,group_id=0");
    take("fd in hex", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=0x%x,rootmode=40000,user_id=0,group_id=0");
    take("fd in octal", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=0%o,rootmode=40000,user_id=0,group_id=0");
    take("fd with a plus", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=+%d,rootmode=40000,user_id=0,group_id=0");
    take("fd with leading zeros", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=000%o,rootmode=40000,user_id=0,group_id=0");
    take("empty options and an empty key", "fuse", "x", MS_NOSUID | MS_NODEV,
         ",,=junk,fd=%d,,rootmode=40000,user_id=0,group_id=0,");
    take("a trailing newline", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=%d,rootmode=40000,user_id=0,group_id=0\n");
    take("every flag", "fuse", "x", MS_NOSUID | MS_NODEV,
         "fd=%d,rootmode=40000,user_id=0,group_id=0,default_permissions,allow_other,max_read=4096");
    take("the superblock flags", "fuse", "x", MS_NOSUID | MS_NODEV,
         "ro,rw,sync,async,dirsync,lazytime,nolazytime,ro=1,fd=%d,rootmode=40000,user_id=0,group_id=0");
    take("rootmode with permissions", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=%d,rootmode=040755,user_id=0,group_id=0");
    take("ids other than 0", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=%d,rootmode=40000,user_id=1000,group_id=0x10");
    take("the last fd given", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=99,fd=%d,rootmode=40000,user_id=0,group_id=0");
    take("a subtype", "fuse", "x", MS_NOSUID | MS_NODEV, "fd=%d,rootmode=40000,user_id=0,group_id=0,subtype=hello");
    take("type fuse.hello", "fuse.hello", "x", MS_NOSUID | MS_NODEV, "fd=%d,rootmode=40000,user_id=0,group_id=0");
    take("source in data", "fuse", NULL, MS_NOSUID | MS_NODEV, "fd=%d,rootmode=40000,user_id=0,group_id=0,source=y");
    take("the flags MS_RDONLY|MS_NOEXEC", "fuse", "x", MS_RDONLY | MS_NOEXEC, "fd=%d,rootmode=40000,user_id=0,group_id=0");

    /* A mount held busy, unmounted every way. */
    show("mount", mnt("x", "/mnt/a", "fuse", MS_NOSUID | MS_NODEV, std(fd, "")));
    {
        int f3 = dev();
        dshow("the same connection again", mnt("x", "/mnt/b", "fuse", 0, std(fd, "")));
        if (!ours)
            (void)umount2("/mnt/b", 0);
        dshow("a mount on the mount", mnt("x", "/mnt/a", "fuse", 0, std(f3, "")));
        if (!ours)
            (void)umount2("/mnt/a", 0);
        close(f3);
    }
    if (ours) {
        struct stat st;
        long s = stat("/mnt/a", &st);
        dshow("stat of the root while connected", s);
        if (s == 0)
            printf("d: its mode %o, ino %lu, uid %u, gid %u, nlink %lu\n", st.st_mode,
                   (unsigned long)st.st_ino, st.st_uid, st.st_gid, (unsigned long)st.st_nlink);
        char b[8192];
        int fl = fcntl(fd, F_GETFL);
        fcntl(fd, F_SETFL, fl | O_NONBLOCK);
        dshow("the daemon's read with no request", read(fd, b, sizeof b));
        fcntl(fd, F_SETFL, fl);
    }
    {
        int held = open("/mnt/a", O_PATH | O_DIRECTORY | O_CLOEXEC);
        show("an O_PATH of the root", held < 0 ? -1 : 0);
        show("umount2 while held", umount2("/mnt/a", 0));
        show("umount2 MNT_EXPIRE", umount2("/mnt/a", MNT_EXPIRE));
        show("umount2 MNT_DETACH|MNT_EXPIRE", umount2("/mnt/a", MNT_DETACH | MNT_EXPIRE));
        show("umount2 an unknown flag", umount2("/mnt/a", 0x100));
        show("umount2 of no mount point", umount2("/mnt", 0));
        show("umount2 of /", umount2("/", 0));
        show("umount2 of nothing", umount2("/nonexistent", 0));
        show("umount2 at a bad address", syscall(SYS_umount2, (const char *)1, 0));
        show("umount2 MNT_FORCE while held", umount2("/mnt/a", MNT_FORCE));
        char b[8192];
        int fl = fcntl(fd, F_GETFL);
        fcntl(fd, F_SETFL, fl | O_NONBLOCK);
        show("the daemon's read after MNT_FORCE", read(fd, b, sizeof b));
        fcntl(fd, F_SETFL, fl);
        struct stat st;
        show("fstat of the held root after MNT_FORCE", fstat(held, &st));
        close(held);
    }
    show("umount2", umount2("/mnt/a", 0));
    show("umount2 again", umount2("/mnt/a", 0));
    show("its connection again", mnt("x", "/mnt/a", "fuse", 0, std(fd, "")));
    close(fd);

    /* A daemon that closes its descriptor. */
    fd = dev();
    show("mount", mnt("x", "/mnt/a", "fuse", MS_NOSUID | MS_NODEV, std(fd, "")));
    close(fd);
    {
        struct stat st;
        show("stat of the root after the daemon's close", stat("/mnt/a", &st));
        show("stat inside after the daemon's close", stat("/mnt/a/x", &st));
        int o = open("/mnt/a", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        dshow("open of the root after the daemon's close", o);
        if (o >= 0)
            close(o);
    }
    show("umount2 MNT_DETACH", umount2("/mnt/a", MNT_DETACH));

    /* MNT_EXPIRE: marked by the first call, unmounted by the second. */
    fd = dev();
    show("mount", mnt("x", "/mnt/a", "fuse", 0, std(fd, "")));
    show("umount2 MNT_EXPIRE", umount2("/mnt/a", MNT_EXPIRE));
    show("umount2 MNT_EXPIRE again", umount2("/mnt/a", MNT_EXPIRE));
    (void)umount2("/mnt/a", 0);
    close(fd);

    /* And again. */
    fd = dev();
    show("mount again", mnt("x", "/mnt/a", "fuse", MS_NOSUID | MS_NODEV, std(fd, "")));
    show("umount2", umount2("/mnt/a", 0));
    close(fd);
    printf("t: done\n");
    return 0;
}
