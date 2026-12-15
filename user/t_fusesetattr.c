/* Copyright 2026 Pebblebed Management Company, LLC. */
/* One file served by a child. Compare SETATTR on the wire and the
 * attributes the caller reads back, then exercise bad replies. */
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "warm_image.h"

/* Linux's include/uapi/linux/fuse.h, the part used. */
struct in_header { uint32_t len, opcode; uint64_t unique, nodeid; uint32_t uid, gid, pid, pad; };
struct out_header { uint32_t len; int32_t error; uint64_t unique; };
struct attr {
    uint64_t ino, size, blocks, atime, mtime, ctime;
    uint32_t atimensec, mtimensec, ctimensec, mode, nlink, uid, gid, rdev, blksize, flags;
};
struct entry_out { uint64_t nodeid, generation, entry_valid, attr_valid; uint32_t evn, avn; struct attr attr; };
struct attr_out { uint64_t attr_valid; uint32_t avn, dummy; struct attr attr; };
struct open_out { uint64_t fh; uint32_t open_flags, pad; };
struct init_out {
    uint32_t major, minor, max_readahead, flags;
    uint16_t max_background, congestion_threshold;
    uint32_t max_write, time_gran;
    uint16_t max_pages, map_alignment;
    uint32_t flags2, unused[7];
};
struct setattr_in {
    uint32_t valid, pad;
    uint64_t fh, size, lock_owner, atime, mtime, ctime;
    uint32_t atimensec, mtimensec, ctimensec, mode, unused, uid, gid, unused2;
};
enum { LOOKUP = 1, FORGET, GETATTR, SETATTR, OPEN = 14, RELEASE = 18, INIT = 26, DESTROY = 38 };
enum { MODE = 1, UID = 2, GID = 4, SIZE = 8, ATIME = 16, MTIME = 32, ANOW = 128, MNOW = 256 };
enum { GOOD, SHORT, LONG, TYPE };
#define DIR "/mnt/a"
#define FILEPATH DIR "/f"
static int dev;
static long put(uint64_t unique, int error, const void *body, size_t n)
{
    static char out[8192];
    struct out_header h = { .len = (uint32_t)(sizeof h + n), .error = error, .unique = unique };
    memcpy(out, &h, sizeof h);
    if (n != 0)
        memcpy(out + sizeof h, body, n);
    return write(dev, out, sizeof h + n);
}

static void serve(int bad)
{
    struct attr file = { .ino = 2, .mode = S_IFREG | 0644, .size = 20, .nlink = 1 };
    struct attr root = { .ino = 1, .mode = S_IFDIR | 0755, .nlink = 2 };
    uint64_t start_time = time(NULL);
    for (;;) {
        uint64_t buf[1024];
        long len = read(dev, buf, sizeof buf);
        if (len < 0 && errno == ENODEV)
            _exit(0);
        if (len < (long)sizeof(struct in_header))
            _exit(1);
        struct in_header *h = (void *)buf;
        uint64_t id = h->unique;
        switch (h->opcode) {
        case INIT: {
            struct init_out init = { .major = 7, .minor = 31, .max_write = 4096, .time_gran = 1 };
            put(id, 0, &init, sizeof init);
            break;
        }
        case LOOKUP: {
            struct entry_out e = { .nodeid = 2, .attr = file };
            if (!strcmp((char *)(h + 1), "f"))
                put(id, 0, &e, sizeof e);
            else
                put(id, -ENOENT, NULL, 0);
            break;
        }
        case GETATTR: {
            struct attr_out a = { .attr = h->nodeid == 1 ? root : file };
            put(id, 0, &a, sizeof a);
            break;
        }
        case OPEN: {
            struct open_out o = { .fh = 42 };
            put(id, 0, &o, sizeof o);
            break;
        }
        case SETATTR: {
            struct setattr_in *s = (void *)(h + 1);
            if (len != sizeof *h + sizeof *s || h->nodeid != 2)
                _exit(2);
            unsigned v = s->valid;
            /* Linux also sends LOCKOWNER on truncation. Neither
             * kernel negotiated remote locks. Compare all other bits,
             * checking NOW against this mount's lifetime. */
            uint64_t now = time(NULL);
            int ok = (!(v & ANOW) || (s->atime >= start_time && s->atime <= now && s->atimensec < 1000000000)) &&
                     (!(v & MNOW) || (s->mtime >= start_time && s->mtime <= now && s->mtimensec < 1000000000));
            if ((v & (ANOW | MNOW)) == (ANOW | MNOW))
                ok &= s->atime == s->mtime && s->atimensec == s->mtimensec;
            if (bad == GOOD)
                printf("t: SETATTR valid %x mode %o clock %s\n", v & ~0x200u, s->mode, ok ? "ok" : "bad");
            if ((v & MODE) && (s->mode & 07777) == 0111) {
                put(id, -EPERM, NULL, 0);
                break;
            }
            if (v & MODE) file.mode = s->mode;
            if (v & UID) file.uid = s->uid;
            if (v & GID) file.gid = s->gid;
            if (v & SIZE) file.size = s->size;
            if (v & ATIME) {
                file.atime = v & ANOW ? 111 : s->atime;
                file.atimensec = v & ANOW ? 0 : s->atimensec;
            }
            if (v & MTIME) {
                file.mtime = v & MNOW ? 222 : s->mtime;
                file.mtimensec = v & MNOW ? 0 : s->mtimensec;
            }
            struct attr_out a = { .attr = file };
            unsigned char body[sizeof a + 1] = { 0 };
            if (bad == TYPE)
                a.attr.mode = S_IFDIR | 0755;
            memcpy(body, &a, sizeof a);
            put(id, 0, body, sizeof a + (bad == LONG) - (bad == SHORT));
            break;
        }
        case FORGET: break;
        case RELEASE:
        case DESTROY: put(id, 0, NULL, 0); break;
        default: put(id, -ENOSYS, NULL, 0);
        }
    }
}

static pid_t child;

static void start(int bad, unsigned flags)
{
    char opts[96];
    dev = open("/dev/fuse", O_RDWR | O_CLOEXEC);
    snprintf(opts, sizeof opts, "fd=%d,rootmode=40000,user_id=0,group_id=0", dev);
    if (dev < 0 || mount("attrs", DIR, "fuse", MS_NOSUID | MS_NODEV | flags, opts) || (child = fork()) < 0) {
        printf("t: setup failed %d\n", errno);
        exit(1);
    }
    if (!child)
        serve(bad);
    close(dev);
}

static void stop(void)
{
    int status;
    if (umount2(DIR, 0)) {
        printf("t: unmount failed %d\n", errno);
        kill(child, SIGKILL);
    }
    if (waitpid(child, &status, 0) != child || status)
        printf("t: daemon failed\n");
}

static void result(const char *name, int r)
{
    printf("t: %s %d\n", name, r < 0 ? -errno : 0);
}

static void show(int fd)
{
    struct stat st;
    if ((fd < 0 ? stat(FILEPATH, &st) : fstat(fd, &st)) < 0) {
        result("stat", -1);
        return;
    }
    printf("t: size %ld mode %o owner %u:%u times %ld.%09ld %ld.%09ld\n",
           st.st_size, st.st_mode, st.st_uid, st.st_gid, st.st_atim.tv_sec, st.st_atim.tv_nsec,
           st.st_mtim.tv_sec, st.st_mtim.tv_nsec);
}

static void exercise(int ro)
{
    start(GOOD, ro);
    int fd = open(FILEPATH, O_RDONLY);
    result("open", fd);
    result("shrink", truncate(FILEPATH, 3));
    show(fd);
    result("extend", truncate(FILEPATH, 5000000000L));
    show(-1);
    result("negative", truncate(FILEPATH, -1));
    result("directory", truncate(DIR, 0));
    result("missing", truncate(DIR "/missing", 0));
    result("ftruncate readonly fd", ftruncate(fd, 1));
    int wfd = open(FILEPATH, O_RDWR);
    result("open rw", wfd);
    if (wfd >= 0) {
        result("ftruncate rw", ftruncate(wfd, 42));
        show(wfd);
        result("ftruncate neg", ftruncate(wfd, -1));
        close(wfd);
    }
    result("chmod", chmod(FILEPATH, 0600));
    show(-1);
    result("fchmod", fchmod(fd, 0640));
    show(fd);
    result("fchmodat", fchmodat(AT_FDCWD, FILEPATH, 06751, 0));
    show(-1);
    result("denied", chmod(FILEPATH, 0111));
    result("chown", chown(FILEPATH, 12, 34));
    show(-1);
    result("fchown", fchown(fd, -1, 56));
    show(fd);
    result("fchownat", fchownat(AT_FDCWD, FILEPATH, 78, -1, 0));
    show(-1);
    result("no ids", chown(FILEPATH, -1, -1));
    show(-1);
    struct timespec times[] = { { 123, 456 }, { 789, 123456789 } };
    result("times", utimensat(AT_FDCWD, FILEPATH, times, 0));
    show(-1);
    times[0].tv_nsec = UTIME_OMIT;
    times[1].tv_nsec = UTIME_NOW;
    result("omit now", utimensat(AT_FDCWD, FILEPATH, times, 0));
    show(-1);
    times[0].tv_nsec = UTIME_NOW;
    times[1].tv_nsec = UTIME_OMIT;
    result("now omit", utimensat(AT_FDCWD, FILEPATH, times, 0));
    show(-1);
    times[0].tv_nsec = UTIME_OMIT;
    result("omit both", utimensat(AT_FDCWD, FILEPATH, times, 0));
    result("null", utimensat(AT_FDCWD, FILEPATH, NULL, 0));
    show(-1);
    int truncfd = open(FILEPATH, O_RDONLY | O_TRUNC);
    result("O_TRUNC", truncfd);
    show(fd);
    if (truncfd >= 0) close(truncfd);
    close(fd);
    stop();
}

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: this kernel's count of free frames */
static int frames_fd = -1;

static long free_frames(void)
{
    unsigned long a[19], b[19];
    struct timespec ts = { 0, 20000000L };
    a[0] = 0;
    if (ioctl(frames_fd, MEM_GETFRAMES, a))
        return -1;
    for (int i = 0; i < 100; i++) {
        nanosleep(&ts, 0);
        b[0] = 0;
        if (ioctl(frames_fd, MEM_GETFRAMES, b))
            return -1;
        if (b[0] == a[0])
            break;
        a[0] = b[0];
    }
    return (long)b[0];
}
int main(void)
{
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    long km = ko < 0 ? -1 : syscall(SYS_finit_module, ko, "", 0);
    int ours = km < 0 && errno == ENOSYS;
    if (ko >= 0)
        close(ko);
    setvbuf(stdout, NULL, _IOLBF, 0);
    warm_image();
    frames_fd = open("/dev/null", O_RDWR);
    exercise(0);
    exercise(MS_RDONLY);
    for (int bad = SHORT; bad <= TYPE; bad++) {
        start(bad, 0);
        result(bad == SHORT ? "short" : bad == LONG ? "long" : "type", truncate(FILEPATH, 1));
        /* Hold the same connection and daemon throughout the count.
         * Fork and mount have their own caches. Linux has no frame
         * ioctl and can mark the inode bad on a type change. */
        if (ours) {
            /* Let the boot exercise run a full batch with this
             * daemon live before measuring. Its 300 ms cycle can
             * grow the thread and stack caches (see t_storm). */
            nanosleep(&(struct timespec){ 0, 700000000L }, NULL);
            long before = free_frames();
            for (int k = 0; k < 64; k++)
                if (truncate(FILEPATH, 1) != -1 || errno != EIO)
                    printf("t: unexpected retry result\n");
            long after = free_frames();
            printf("d: free frames %ld then %ld\n", before, after);
            if (before <= 0 || after < before)
                printf("t: frames lost\n");
        }
        stop();
    }
    printf("t: done\n");
    for (;;)
        pause();
}
