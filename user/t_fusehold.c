/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of an unmount beside a walk parked in a slow call
 * (PLAN.md, x-tmpfs-busy; files/INVARIANTS.md, "A tmpfs's busy answer
 * is a count"). A tmpfs on /mnt/a holds a symbolic link to a name of
 * a FUSE mount on /mnt/b whose daemon, this program's own child,
 * keeps the LOOKUP of that name unanswered until it is told. A
 * second child stats the link: its walk has followed the link out of
 * the tmpfs and waits in the daemon, holding the link it is reading.
 * The unmount of the tmpfs must then answer EBUSY, and 0 once the
 * daemon has answered and the walk is done.
 *
 * In test/diff's list, with the reference kernel's fuse.ko in its
 * image (user/t_fusehold.manifest); every line begins "t: " and is
 * compared. Hosted C against musl 1.2.5; no typed input. */
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

/* Linux's include/uapi/linux/fuse.h, the part used. */
struct in_header { uint32_t len, opcode; uint64_t unique, nodeid; uint32_t uid, gid, pid, pad; };
struct out_header { uint32_t len; int32_t error; uint64_t unique; };
struct attr {
    uint64_t ino, size, blocks, atime, mtime, ctime;
    uint32_t atimensec, mtimensec, ctimensec, mode, nlink, uid, gid, rdev, blksize, flags;
};
struct attr_out { uint64_t attr_valid; uint32_t avn, dummy; struct attr attr; };
struct init_out {
    uint32_t major, minor, max_readahead, flags;
    uint16_t max_background, congestion_threshold;
    uint32_t max_write, time_gran;
    uint16_t max_pages, map_alignment;
    uint32_t flags2, unused[7];
};
enum { LOOKUP = 1, GETATTR = 3, INIT = 26 };

static int dev = -1;
static int arrived[2], answer[2];       /* the daemon says a LOOKUP is in; the parent says answer it */

static long put(uint64_t unique, int error, const void *body, size_t n)
{
    static char out[512];
    struct out_header h = { .len = (uint32_t)(sizeof h + n), .error = error, .unique = unique };
    memcpy(out, &h, sizeof h);
    if (n != 0)
        memcpy(out + sizeof h, body, n);
    return write(dev, out, sizeof h + n);
}

/* The daemon: a root directory with no name in it; the LOOKUP of
 * "slow" waits for the parent's byte before its ENOENT. */
static void serve(void)
{
    static char in[16384];
    for (;;) {
        long n = read(dev, in, sizeof in);
        if (n < 0 && errno == EINTR)
            continue;
        if (n < 0)
            _exit(errno == ENODEV ? 0 : 3);
        struct in_header *h = (struct in_header *)in;
        const char *arg = in + sizeof *h;
        switch (h->opcode) {
        case INIT: {
            struct init_out o = { .major = 7, .minor = 31, .max_readahead = 4096, .max_write = 4096, .time_gran = 1 };
            put(h->unique, 0, &o, sizeof o);
            break;
        }
        case GETATTR: {
            struct attr_out o;
            memset(&o, 0, sizeof o);
            o.attr.ino = 1;
            o.attr.mode = S_IFDIR | 0755;
            o.attr.nlink = 2;
            put(h->unique, 0, &o, sizeof o);
            break;
        }
        case LOOKUP: {
            char c = 0;
            if (strcmp(arg, "slow") == 0) {
                write(arrived[1], &c, 1);
                read(answer[0], &c, 1);
            }
            put(h->unique, -ENOENT, 0, 0);
            break;
        }
        default:
            if (h->unique != 0)         /* a request that wants an answer */
                put(h->unique, -ENOSYS, 0, 0);
        }
    }
}

static const char *res(long r)
{
    static char other[24];
    if (r >= 0)
        return "0";
    switch (errno) {
    case EBUSY: return "EBUSY";
    case ENOENT: return "ENOENT";
    case EINVAL: return "EINVAL";
    default:
        snprintf(other, sizeof other, "errno %d", errno);
        return other;
    }
}

int main(void)
{
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    if (ko >= 0) {
        syscall(SYS_finit_module, ko, "", 0);   /* the reference kernel's module; ENOSYS here */
        close(ko);
    }
    setvbuf(stdout, NULL, _IOLBF, 0);
    char opts[96], c = 0;
    struct stat st;
    pipe(arrived);
    pipe(answer);
    printf("t: tmpfs on /mnt/a: %s\n", res(mount("tmpfs", "/mnt/a", "tmpfs", 0, 0)));
    dev = open("/dev/fuse", O_RDWR | O_CLOEXEC);
    snprintf(opts, sizeof opts, "fd=%d,rootmode=40000,user_id=0,group_id=0", dev);
    printf("t: fuse on /mnt/b: %s\n", res(mount("hold", "/mnt/b", "fuse", MS_NOSUID | MS_NODEV, opts)));
    pid_t daemon = fork();
    if (daemon == 0) {
        serve();
        _exit(0);
    }
    close(dev);
    printf("t: a link in the tmpfs to a name of the fuse mount: %s\n", res(symlink("/mnt/b/slow", "/mnt/a/l")));
    printf("t: nothing held: the link's own lstat %s\n", res(lstat("/mnt/a/l", &st)));

    pid_t walker = fork();
    if (walker == 0) {
        long r = stat("/mnt/a/l", &st);
        _exit(r == 0 ? 0 : errno == ENOENT ? 1 : 2);
    }
    read(arrived[0], &c, 1);            /* the walk is in the daemon's LOOKUP */
    printf("t: a walk through the link parked in the daemon: umount of the tmpfs %s\n", res(umount2("/mnt/a", 0)));
    write(answer[1], &c, 1);
    int ws = 0;
    waitpid(walker, &ws, 0);
    printf("t: the daemon answered: the walk ended %d\n", WIFEXITED(ws) ? WEXITSTATUS(ws) : -1);
    printf("t: the walk done: umount of the tmpfs %s\n", res(umount2("/mnt/a", 0)));
    printf("t: umount of the fuse mount %s\n", res(umount2("/mnt/b", 0)));
    waitpid(daemon, &ws, 0);
    printf("t: the daemon left %d\n", WIFEXITED(ws) ? WEXITSTATUS(ws) : -1);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
