/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A single regular file served by a child on a fresh mount each
 * round. DIRECT_IO keeps Linux's page cache out of the comparison.
 * The daemon reports protocol checks and ENOSYS suppression at exit. */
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
#include <sys/uio.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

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
struct read_in { uint64_t fh, offset; uint32_t size, read_flags; uint64_t lock_owner; uint32_t flags, pad; };
struct init_out {
    uint32_t major, minor, max_readahead, flags;
    uint16_t max_background, congestion_threshold;
    uint32_t max_write, time_gran;
    uint16_t max_pages, map_alignment;
    uint32_t flags2, unused[7];
};
enum { LOOKUP = 1, FORGET = 2, GETATTR = 3, OPEN = 14, READ = 15, WRITE = 16, RELEASE = 18,
       FSYNC = 20, FLUSH = 25, INIT = 26, OPENDIR = 27, RELEASEDIR = 29, FSYNCDIR = 30, DESTROY = 38 };
enum { NORMAL, RDONLY, SHORT, LONG, MORE, PART, ZERO };
#define PATH "/mnt/a/f"
#define HANDLE UINT64_C(0x123456789)
static int dev, bad, ours;
static _Alignas(8) char in[16384];
static char data[12288];
static size_t size;

static long put(uint64_t unique, int error, const void *body, size_t n)
{
    static char out[8192];
    struct out_header h = { .len = (uint32_t)(sizeof h + n), .error = error, .unique = unique };
    memcpy(out, &h, sizeof h);
    if (n != 0)
        memcpy(out + sizeof h, body, n);
    return write(dev, out, sizeof h + n);
}

static struct attr attrs(uint64_t node)
{
    return (struct attr){ .ino = node, .nlink = 1, .blksize = 4096, .size = node == 1 ? 0 : size,
                          .mode = node == 1 ? S_IFDIR | 0755 : S_IFREG | 0666 };
}

static void serve(void)
{
    int syncs = 0, dirs = 0, flushes = 0, wrong = 0;
    for (;;) {
        long n = read(dev, in, sizeof in);
        if (n < 0 && errno == EINTR)
            continue;
        if (n < 0) {
            if (errno != ENODEV)
                _exit(1);
            if (bad == NORMAL && (syncs != 5 || dirs != 2 || flushes != 2))
                _exit(2);
            _exit(wrong ? 3 : 0);
        }
        struct in_header *h = (void *)in;
        void *arg = in + sizeof *h;
        size_t len = n - sizeof *h;
        uint64_t u = h->unique;
        switch (h->opcode) {
        case INIT: {
            struct init_out o = { .major = 7, .minor = 31, .max_write = 127, .time_gran = 1 };
            put(u, 0, &o, sizeof o);
            break;
        }
        case LOOKUP: {
            struct entry_out e = { .nodeid = 2, .attr = attrs(2) };
            put(u, 0, &e, sizeof e);
            break;
        }
        case GETATTR: {
            struct attr_out a = { .attr = attrs(h->nodeid) };
            put(u, 0, &a, sizeof a);
            break;
        }
        case OPEN:
        case OPENDIR: {
            struct open_out o = { .fh = HANDLE + h->nodeid, .open_flags = h->opcode == OPEN };
            put(u, 0, &o, sizeof o);
            break;
        }
        case READ: {
            struct read_in *r = arg;
            size_t off = r->offset < size ? r->offset : size;
            size_t k = size - off;
            put(u, 0, data + off, k < r->size ? k : r->size);
            break;
        }
        case WRITE: {
            /* read_in and write_in have the same layout. */
            struct read_in *w = arg;
            uint32_t k = w->size;
            /* Linux can exceed a sub-page max_write. Here even the
             * smaller negotiated limit must hold for each request. */
            if (len != sizeof *w + k || w->fh != HANDLE + 2 || k > (ours ? 127u : 4096u) ||
                w->offset > sizeof data || k > sizeof data - w->offset) {
                wrong = 1;
                put(u, -EIO, NULL, 0);
                break;
            }
            if (bad == PART && k > 2) k = 2;
            if (bad == ZERO) k = 0;
            if (bad == NORMAL || bad == PART) {
                memcpy(data + w->offset, w + 1, k);
                if (size < w->offset + k) size = w->offset + k;
            }
            uint32_t out[3] = { k + (bad == MORE), 0, 0 };
            put(u, 0, out, bad == SHORT ? 7 : bad == LONG ? 9 : 8);
            break;
        }
        case FLUSH:
            if (len != 24 || *(uint64_t *)arg != HANDLE + 2) wrong = 1;
            put(u, ++flushes == 2 ? -ENOSYS : 0, NULL, 0);
            break;
        case FSYNC:
        case FSYNCDIR: {
            struct { uint64_t fh; uint32_t flags, pad; } *s = arg;
            int dir = h->opcode == FSYNCDIR;
            int i = dir ? dirs++ : syncs++;
            if (len != sizeof *s || s->fh != HANDLE + (dir ? 1 : 2) || s->flags != (unsigned)(i % 2))
                wrong = 1;
            int error = dir ? (i ? ENOSYS : EIO) : i < 2 ? 0 : i < 4 ? EIO : ENOSYS;
            put(u, -error, NULL, 0);
            break;
        }
        case RELEASE:
            if (flushes == 0) wrong = 1;
            put(u, 0, NULL, 0);
            break;
        case RELEASEDIR:
        case DESTROY:
            put(u, 0, NULL, 0);
            break;
        case FORGET:
            break;
        default:
            put(u, -ENOSYS, NULL, 0);
        }
    }
}

static pid_t child;

/* A fresh connection mounted on /mnt/a with a daemon of kind `b`. */
static int start(int b)
{
    char opts[96];
    dev = open("/dev/fuse", O_RDWR | O_CLOEXEC);
    if (dev < 0)
        return -1;
    snprintf(opts, sizeof opts, "fd=%d,rootmode=40000,user_id=0,group_id=0", dev);
    if (mount("write", "/mnt/a", "fuse", MS_NOSUID | MS_NODEV | (b == RDONLY ? MS_RDONLY : 0), opts) != 0) {
        close(dev);
        return -1;
    }
    bad = b;
    fflush(stdout);
    child = fork();
    if (child == 0) {
        serve();
        _exit(0);
    }
    close(dev);                         /* the daemon's is the last */
    return child < 0 ? -1 : 0;
}

static int stop(void)
{
    int status = 0;
    int r = umount2("/mnt/a", 0);
    if (r != 0)
        kill(child, SIGKILL);
    waitpid(child, &status, 0);
    return r != 0 ? -1 : WIFEXITED(status) ? WEXITSTATUS(status) : 100 + WTERMSIG(status);
}

#define MEM_GETFRAMES 0x89f8            /* files/mem.h: this kernel's count of free frames */
static int frames_fd = -1;

static unsigned long words[19];        /* free_frames' last census */

static long free_frames(void)
{
    unsigned long a[19], b[19];
    struct timespec ts = { 0, 20000000L };
    a[0] = 0;
    if (ioctl(frames_fd, MEM_GETFRAMES, a) < 0) return -1;
    for (int i = 0; i < 100; i++) {
        nanosleep(&ts, 0);
        b[0] = 0;
        if (ioctl(frames_fd, MEM_GETFRAMES, b) < 0) return -1;
        if (b[0] == a[0])
            break;
        a[0] = b[0];
    }
    /* Free frames and those the thread units hold (frame.h's owners 5,
     * 7 and 8: kernel stacks, exec buffers, FPU areas). An ended daemon
     * and its mount's kernel thread keep theirs until the reaper's next
     * pass (every 200 ms, longer than this settles), and a unit made
     * meanwhile is kept for reuse, never given back (PEB-1199). */
    for (int i = 0; i < 19; i++)
        words[i] = b[i];
    return (long)(b[0] + b[5] + b[7] + b[8]);
}

static long result(long r) { return r < 0 ? -errno : r; }

static void exercise(void)
{
    static char src[8192], dst[8192];
    for (size_t i = 0; i < sizeof src; i++)
        src[i] = (char)(i * 13 + i / 256);
    printf("t: W_OK %ld\n", result(access(PATH, W_OK)));
    int fd = open(PATH, O_WRONLY);
    printf("t: wronly %ld\n", result(write(fd, "hello", 5)));
    printf("t: pread wronly %ld\n", result(pread(fd, dst, 1, 0)));
    close(fd);
    fd = open(PATH, O_RDWR);
    printf("t: read back %d\n", read(fd, dst, 5) == 5 && !memcmp(dst, "hello", 5));
    printf("t: seek %ld\n", result(lseek(fd, 1, SEEK_SET)));
    struct iovec vec[] = { { "AB", 2 }, { "CD", 2 } };
    printf("t: writev %ld\n", result(writev(fd, vec, 2)));
    printf("t: overwrite %d\n", pread(fd, dst, 5, 0) == 5 && !memcmp(dst, "hABCD", 5));
    printf("t: write 8K %ld\n", result(write(fd, src, sizeof src)));
    printf("t: pread 8K %d\n", pread(fd, dst, sizeof dst, 5) == sizeof dst && !memcmp(src, dst, sizeof dst));
    printf("t: pwrite 8K %ld\n", result(pwrite(fd, src, sizeof src, 0)));
    printf("t: position %ld\n", result(lseek(fd, 0, SEEK_CUR)));
    lseek(fd, 0, SEEK_SET);
    printf("t: read 8K %d\n", read(fd, dst, sizeof dst) == sizeof dst && !memcmp(src, dst, sizeof dst));
    printf("t: negative read %ld\n", result(pread(fd, dst, 1, -1)));
    printf("t: negative write %ld\n", result(pwrite(fd, src, 1, -1)));
    for (int i = 0; i < 3; i++) {
        printf("t: fsync %ld\n", result(fsync(fd)));
        printf("t: fdatasync %ld\n", result(fdatasync(fd)));
    }
    close(fd);
    fd = open(PATH, O_RDWR | O_APPEND);
    printf("t: append %ld\n", result(write(fd, "xy", 2)));
    printf("t: pwrite append %ld\n", result(pwrite(fd, "z", 1, 0)));
    printf("t: append position %ld\n", result(lseek(fd, 0, SEEK_CUR)));
    printf("t: suffix %d\n", pread(fd, dst, 3, 8197) == 3 && !memcmp(dst, "xyz", 3));
    close(fd);
    fd = open(PATH, O_RDONLY);
    printf("t: pwrite rdonly %ld\n", result(pwrite(fd, src, 1, 0)));
    close(fd);
    fd = open("/mnt/a", O_DIRECTORY | O_RDONLY);
    printf("t: dir fsync %ld\n", result(fsync(fd)));
    printf("t: dir fdatasync %ld\n", result(fdatasync(fd)));
    printf("t: dir cached %ld\n", result(fsync(fd)));
    close(fd);
}

int main(void)
{
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    ours = syscall(SYS_finit_module, ko, "", 0) < 0 && errno == ENOSYS;
    close(ko);
    setvbuf(stdout, NULL, _IOLBF, 0);
    frames_fd = open("/dev/null", O_RDWR);
    if (start(NORMAL) != 0) {
        printf("t: no mount\nt: done\n");
        return 1;
    }
    exercise();
    printf("t: handles, sync flags, flush and ENOSYS counts %d\n", stop());
    if (start(RDONLY) == 0) {
        printf("t: MS_RDONLY wronly %ld\n", result(open(PATH, O_WRONLY)));
        printf("t: MS_RDONLY rdwr %ld\n", result(open(PATH, O_RDWR)));
        printf("t: readonly daemon %d\n", stop());
    }
    long before = ours ? free_frames() : 0;
    unsigned long was[19];
    memcpy(was, words, sizeof was);
    const char *names[] = { "short", "long", "excess", "partial", "zero" };
    for (int b = SHORT; b <= ZERO; b++) {
        if (start(b) != 0) {
            printf("t: no mount %d\n", b);
            continue;
        }
        int fd = open(PATH, O_RDWR);
        long r = result(write(fd, "test", 4));
        long pos = result(lseek(fd, 0, SEEK_CUR));
        close(fd);
        printf("t: %s reply %ld position %ld daemon %d\n", names[b - SHORT], r, pos, stop());
    }
    long after = ours ? free_frames() : 0;
    /* Outside the thread units, allow the slab variation t_fusebad
     * allows; the d: line names the owner that moved. */
    if (ours) {
        printf("d: frames by owner, after less before:");
        for (int i = 0; i < 19; i++)
            if (words[i] != was[i])
                printf(" %d:%ld", i, (long)words[i] - (long)was[i]);
        printf("\n");
    }
    printf("t: frames preserved %d\n", !ours || (before > 0 && after + 4 >= before));
    printf("t: done\n");
    for (;;) pause();
}
