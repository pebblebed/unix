/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Regular files served by a child on a fresh mount each
 * round. MAPPED checks shared data, shrink and sync ordering.
 * RACING checks a second store during writeback. ONCE
 * counts the RELEASEs of a closer killed inside one and of an exit.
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
#include <sys/mman.h>
#include "frame_words.h"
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
enum { LOOKUP = 1, FORGET = 2, GETATTR = 3, SETATTR = 4, OPEN = 14, READ = 15, WRITE = 16, RELEASE = 18,
       FSYNC = 20, FLUSH = 25, INIT = 26, OPENDIR = 27, RELEASEDIR = 29, FSYNCDIR = 30, DESTROY = 38 };
enum { NORMAL, RDONLY, SHORT, LONG, MORE, PART, ZERO, SCALE, LARGE, CLAMP, PARTIAL, UNEVEN, WIDE, CACHE, PRESSURE, STREAM,
       ONCE, MAPPED, FAILWRITE, ABORTWRITE, RACING, SLOW, SILENT };
enum { STREAM_SIZE = 140 << 20 };
enum { SPAN = 512 * 4096, LIVE = 128, TOTAL = 1040, PAYLOAD = 32768, BIG = 65536, PREFIX = 8192 + 37 };
#define PATH "/mnt/a/f"
#define HANDLE UINT64_C(0x123456789)
static int dev, bad, ours;
static int held[2], go[2];             /* ONCE: the daemon read a RELEASE; it may answer the first */
static _Alignas(8) char in[128 * 1024 + 80];
static char data[PAYLOAD];
static size_t size, hello_size;
static _Alignas(4096) unsigned char src64[BIG];

static long put(uint64_t unique, int error, const void *body, size_t n)
{
    static char out[sizeof(struct out_header) + 131072];
    struct out_header h = { .len = (uint32_t)(sizeof h + n), .error = error, .unique = unique };
    memcpy(out, &h, sizeof h);
    if (n != 0)
        memcpy(out + sizeof h, body, n);
    return write(dev, out, sizeof h + n);
}

static struct attr attrs(uint64_t node)
{
    if (bad == STREAM && node == 3)
        return (struct attr){ .ino = node, .nlink = 1, .blksize = 4096, .size = hello_size,
                              .mode = S_IFREG | 0755 };
    return (struct attr){ .ino = node, .nlink = 1, .blksize = 4096, .size = node == 1 ? 0 : node == 2 ? size : 1,
                          .mode = node == 1 ? S_IFDIR | 0755 : S_IFREG | 0666 };
}

/* An unknown ticket reaches the reply lookup at the record limit.
 * One byte beyond it must fail in the gather, before lookup. */
static int reply_limit(void)
{
    struct out_header h = { .len = sizeof h + PAYLOAD, .unique = 1ULL << 50 };
    struct iovec v[] = { { &h, sizeof h }, { data, sizeof data }, { data, 1 } };
    if (writev(dev, v, 2) != -1 || errno != ENOENT)
        return 0;
    if (put(h.unique, 0, data, sizeof data) != -1 || errno != ENOENT)
        return 0;
    h.len++;
    return writev(dev, v, 3) == -1 && errno == EINVAL;
}

/* Generate any slice without keeping the file in the daemon. */
static void pattern(unsigned char *p, size_t off, size_t n)
{
    while (n) {
        size_t k = 4096 - off % 4096;
        if (k > n) k = n;
        memset(p, (off / 4096) % 251, k);
        off += k;
        p += k;
        n -= k;
    }
}

static void serve(void)
{
    int opens = 0, reads = 0;
    if (bad >= MAPPED) size = 8201;
    if (bad >= SLOW) size = PAYLOAD;
    if (bad == CACHE) size = 4096;
    if (bad == PRESSURE) size = SPAN;
    if (bad == STREAM) size = STREAM_SIZE;
    int forgotten = 0, writes = 0;
    unsigned limit = bad == SCALE ? 8192 : bad >= LARGE ? PAYLOAD : 127;
    if (bad == CLAMP) limit = 4096;
    if (bad == UNEVEN) limit = 5000;
    if (bad == WIDE) limit = 131072;
    /* The file offsets of write, pwrite, writev, append and the
     * accessible prefix of a faulting write, in that order. */
    const size_t starts[] = { 0, 7, BIG, BIG * 2, 0 };
    unsigned step = 0, progress = 0;
    int syncs = 0, dirs = 0, flushes = 0, wrong = 0, releases = 0;
    for (;;) {
        struct iovec v[] = { { in, 73 }, { in + 73, 4200 }, { in + 4273, PAYLOAD + 80 - 4273 } };
        long n = bad == LARGE ? readv(dev, v, 3) : read(dev, in, bad >= SCALE ? sizeof in : 8192);
        if (n < 0 && errno == EINTR)
            continue;
        if (n < 0) {
            /* The connection's end. The reference kernel says
             * ECONNABORTED instead about one run in six of the scale
             * round, whose unmount follows 128 closes at once (its
             * abort then finds requests still queued). */
            if (errno != ENODEV && (ours || errno != ECONNABORTED))
                _exit(1);
            if (bad == NORMAL && (syncs != 5 || dirs != 2 || flushes != 2))
                _exit(2);
            if (bad == SCALE && ours && !forgotten)
                _exit(4);
            if (bad == LARGE && (step != 5 || progress)) wrong = 1;
            if (bad == CLAMP && (writes != 16 || step != 1)) wrong = 1;
            if (bad == UNEVEN && (step != 1 || (ours && writes != 14))) wrong = 1;
            if (bad == WIDE && (step != 1 || writes != (ours ? 2 : 1))) wrong = 1;
            if (bad == PARTIAL && (writes != 2 || progress != PAYLOAD + 19)) wrong = 1;
            if (bad == PRESSURE && ours && reads <= SPAN / 4096) wrong = 1;
            if (bad == CACHE && (!writes || opens != 4)) wrong = 1;
            if (bad == RACING && (writes < 2 || *data != 'B')) wrong = 1;
            if (bad == MAPPED && (syncs != 4 || size != 0)) wrong = 1;
            if (bad == SLOW && memcmp(data, src64, PAYLOAD)) wrong = 1;
            if (bad == ONCE && releases != 2) wrong = 1;
            _exit(wrong ? 3 : 0);
        }
        struct in_header *h = (void *)in;
        void *arg = in + sizeof *h;
        size_t len = n - sizeof *h;
        uint64_t u = h->unique;
        switch (h->opcode) {
        case INIT: {
            struct init_out o = { .major = 7, .minor = 31, .max_write = limit, .time_gran = 1 };
            if (bad == SCALE && ours && !reply_limit()) wrong = 1;
            put(u, 0, &o, sizeof o);
            if ((bad == LARGE || bad == WIDE) &&
                (read(dev, in, 8192) != -1 || errno != EINVAL ||
                 read(dev, in, limit + 79) != -1 || errno != EINVAL))
                _exit(5);
            break;
        }
        case LOOKUP: {
            uint64_t id = bad == SCALE ? 2 + strtoul(arg, NULL, 10) : 2;
            if (bad == STREAM && !strcmp(arg, "hello")) id = 3;
            struct entry_out e = { .nodeid = id, .attr = attrs(id) };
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
            if (bad >= MAPPED) o.open_flags = ++opens == 3;
            if (bad == PRESSURE || bad == STREAM) o.open_flags = 0;
            if (bad == CACHE) {
                data[0] = 'A' + opens++;
                o.open_flags = opens == 3 ? 2 : opens == 4 ? 1 : 0;
                /* One initial miss, one default reopen, no KEEP miss. */
                if (reads != (opens < 3 ? opens - 1 : 2)) wrong = 1;
            }
            put(u, 0, &o, sizeof o);
            break;
        }
        case SETATTR: {
            size = ((uint64_t *)arg)[2];
            struct attr_out a = { .attr = attrs(h->nodeid) };
            put(u, 0, &a, sizeof a);
            break;
        }
        case READ: {
            struct read_in *r = arg;
            reads++;
            if (bad == PRESSURE || bad == STREAM) {
                static unsigned char bytes[131072];
                if (r->size > sizeof bytes) _exit(6);
                size_t end = h->nodeid == 3 ? hello_size : size;
                size_t k = r->offset < end ? end - r->offset : 0;
                if (k > r->size) k = r->size;
                if (bad == PRESSURE)
                    memset(bytes, 'q', k);
                else if (h->nodeid == 3) {
                    if (k) memcpy(bytes, data + r->offset, k);
                } else
                    pattern(bytes, r->offset, k);
                put(u, 0, bytes, k);
                break;
            }
            if (bad == CACHE && reads <= 6 &&
                r->size != (reads == 3 || reads == 4 ? 1u : 4096u))
                wrong = 1;
            if (bad == SCALE && h->nodeid > 2) {
                unsigned char byte = h->nodeid;
                if (r->fh != HANDLE + h->nodeid || r->offset != 0) wrong = 1;
                put(u, 0, &byte, 1);
                break;
            }
            size_t off = r->offset < size ? r->offset : size;
            size_t k = size - off;
            put(u, 0, data + off, k < r->size ? k : r->size);
            break;
        }
        case WRITE: {
            /* read_in and write_in have the same layout. */
            struct read_in *w = arg;
            uint32_t k = w->size;
            /* Two direct reads, buffered refetch and direct mmap.
             * Neither process needs a new READ for the next map. */
            if (bad == CACHE && ++writes == 1 && reads != 6) wrong = 1;
            if (bad >= MAPPED) {
                if (w->offset >= size || k > size - w->offset || len != sizeof *w + k ||
                    w->fh != HANDLE + 2) {
                    wrong = 1;
                    put(u, -EIO, NULL, 0);
                    break;
                }
                if (bad == SLOW) usleep(50000);
                if (bad == SILENT) for (;;) pause();
                if (bad == ABORTWRITE) _exit(0);
                if (bad == FAILWRITE) {
                    put(u, -ENOSPC, NULL, 0);
                    break;
                }
                memcpy(data + w->offset, w + 1, k);
                if (bad == RACING && !writes++) {
                    char x = 0;
                    if (*data != 'A' || write(held[1], &x, 1) != 1 ||
                        (ours && read(go[0], &x, 1) != 1))
                        wrong = 1;
                }
                uint32_t out[2] = { k, 0 };
                put(u, 0, out, sizeof out);
                break;
            }
            if (bad >= LARGE && bad != CACHE) {
                unsigned want = step == 4 ? PREFIX : BIG;
                writes++;
                if (h->len != n || len != sizeof *w + k || w->fh != HANDLE + 2 ||
                    !k || k > limit || step >= 5 || w->offset != starts[step] + progress ||
                    k > want - progress || (!step && bad <= PARTIAL && k != limit) ||
                    (bad == WIDE && k != (ours ? PAYLOAD : BIG)) ||
                    memcmp(w + 1, src64 + progress, k)) {
                    wrong = 1;
                    put(u, -EIO, NULL, 0);
                    break;
                }
                if (bad == PARTIAL && writes == 2) k = 19;
                if (size < w->offset + k) size = w->offset + k;
                progress += k;
                if (progress == want) {
                    if (!step && bad == LARGE && writes != 2) wrong = 1;
                    step++;
                    progress = 0;
                }
                uint32_t out[2] = { k, 0 };
                put(u, 0, out, sizeof out);
                break;
            }
            /* Linux can exceed a sub-page max_write. Here even the
             * smaller negotiated limit must hold for each request. */
            if (len != sizeof *w + k || w->fh != HANDLE + 2 || k > (bad == CACHE ? PAYLOAD : bad == SCALE ? 8192u : ours ? 127u : 4096u) ||
                w->offset > sizeof data || k > sizeof data - w->offset) {
                wrong = 1;
                put(u, -EIO, NULL, 0);
                break;
            }
            if (bad == PART && k > 2) k = 2;
            if (bad == ZERO) k = 0;
            if (bad == NORMAL || bad == PART || bad == SCALE || bad == CACHE) {
                memcpy(data + w->offset, w + 1, k);
                if (size < w->offset + k) size = w->offset + k;
            }
            uint32_t out[3] = { k + (bad == MORE), 0, 0 };
            put(u, 0, out, bad == SHORT ? 7 : bad == LONG ? 9 : 8);
            break;
        }
        case FLUSH:
            if (len != 24 || *(uint64_t *)arg != HANDLE + h->nodeid) wrong = 1;
            put(u, ++flushes == 2 ? -ENOSYS : 0, NULL, 0);
            break;
        case FSYNC:
        case FSYNCDIR: {
            struct { uint64_t fh; uint32_t flags, pad; } *s = arg;
            int dir = h->opcode == FSYNCDIR;
            int i = dir ? dirs++ : syncs++;
            if (bad >= MAPPED) {
                if (bad == MAPPED && (s->flags != (i == 0 || i == 2) ||
                    (!i && (data[0] != 'a' || data[4200] != 'b' || data[8200] != 'c')) ||
                    (i == 1 && data[1] != 'd') || (i == 2 && data[2] != 'e') ||
                    (i == 3 && memcmp(data, "jkefghi", 7))))
                    wrong = 1;
                put(u, 0, NULL, 0);
                break;
            }
            if (len != sizeof *s || s->fh != HANDLE + (dir ? 1 : 2) || s->flags != (unsigned)(i % 2))
                wrong = 1;
            int error = dir ? (i ? ENOSYS : EIO) : i < 2 ? 0 : i < 4 ? EIO : ENOSYS;
            put(u, -error, NULL, 0);
            break;
        }
        case RELEASE:
            if (flushes == 0 && bad != STREAM) wrong = 1;
            /* The first closer is killed with this request read and
             * not answered. The answer may find no request then. */
            if (bad == ONCE) {
                char c = 0;
                if (write(held[1], &c, 1) != 1 || (!releases++ && read(go[0], &c, 1) != 1))
                    wrong = 1;
            }
            put(u, 0, NULL, 0);
            break;
        case RELEASEDIR:
        case DESTROY:
            put(u, 0, NULL, 0);
            break;
        case FORGET:
            if (bad == SCALE && ours) {
                if (h->nodeid < LIVE + 2 || h->nodeid >= TOTAL + 2 ||
                    len != 8 || *(uint64_t *)arg != 1)
                    wrong = 1;
                forgotten++;
            }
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

static int large(int mode)
{
    if (start(mode)) return 0;
    int fd = open(PATH, O_RDWR);
    long want = mode == PARTIAL ? PAYLOAD + 19 : BIG;
    int ok = write(fd, src64, BIG) == want && lseek(fd, 0, SEEK_CUR) == want;
    if (mode == LARGE) {
        struct iovec v[] = { { src64, 12345 }, { src64 + 12345, BIG - 12345 } };
        ok &= pwrite(fd, src64, BIG, 7) == BIG && lseek(fd, 0, SEEK_CUR) == BIG;
        ok &= writev(fd, v, 2) == BIG && lseek(fd, 0, SEEK_CUR) == 2 * BIG;
        close(fd);
        fd = open(PATH, O_RDWR | O_APPEND);
        ok &= write(fd, src64, BIG) == BIG && lseek(fd, 0, SEEK_CUR) == 3 * BIG;
        close(fd);
        fd = open(PATH, O_RDWR);
        char *p = mmap(NULL, 16384, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED || munmap(p + 12288, 4096)) {
            ok = 0;
        } else {
            memcpy(p + 12288 - PREFIX, src64, PREFIX);
            ok &= write(fd, p + 12288 - PREFIX, PREFIX + 1) == PREFIX;
            ok &= write(fd, p + 12288, 1) == -1 && errno == EFAULT;
            ok &= lseek(fd, 0, SEEK_CUR) == PREFIX;
            munmap(p, 12288);
        }
    }
    close(fd);
    return stop() == 0 && ok;
}

static long result(long r) { return r < 0 ? -errno : r; }

/* The parent already has SPAN resident. In the child, fault an
 * independent private alias while both mappings are live. Allow
 * room for page tables, far less than 512 private frame copies. */
static int alias(int fd, int census)
{
    volatile char *p = mmap(NULL, SPAN, PROT_READ | PROT_EXEC, MAP_PRIVATE, fd, 0);
    if (p == MAP_FAILED) return 0;
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    for (int attempt = 0; attempt < FRAME_TRIES; attempt++) {
        if (ours && frame_words_quiet(census, before)) return 0;
        for (size_t i = 0; i < SPAN; i += 4096)
            if (p[i] != 'q') return 0;
        if (!ours) return 1;
        if (frame_words_quiet(census, after)) return 0;
        if (!units_born(before, after))
            return frames_loose(before) - frames_loose(after) < 16;
        if (madvise((void *)p, SPAN, MADV_DONTNEED)) return 0;
        usleep(500000);
    }
    return 0;
}

/* Populate more clean FUSE pages than the pressure stretch needs.
 * The daemon checks for refaults after the anonymous mapping goes. */
static int pressure(void)
{
    if (start(PRESSURE)) return 0;
    int fd = open(PATH, O_RDONLY);
    int census = open("/dev/null", O_RDONLY);
    unsigned long w[FRAME_WORDS];
    volatile char *p = mmap(NULL, SPAN, PROT_READ, MAP_SHARED, fd, 0);
    size_t limit = 128UL << 20;
    volatile char *m = mmap(NULL, limit, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    int ok = p != MAP_FAILED && m != MAP_FAILED;
    if (ok) {
        for (size_t i = 0; i < SPAN; i += 4096)
            ok &= p[i] == 'q';
        pid_t pid = fork();
        if (!pid) _exit(!alias(fd, census));
        int status;
        ok &= pid > 0 && waitpid(pid, &status, 0) == pid && !status;
        if (ours) usleep(500000);
        size_t pages = 8192;
        if (ours) {
            if (frame_words_quiet(census, w)) ok = 0;
            else pages = w[0] + 64;
        }
        if (pages > limit / 4096) ok = 0;
        if (ok)
            for (size_t i = 0; i < pages; i++)
                m[i * 4096] = 1;
        munmap((void *)m, limit);
        for (size_t i = 0; i < SPAN; i += 4096)
            ok &= p[i] == 'q';
        munmap((void *)p, SPAN);
    }
    close(fd);
    close(census);
    return !stop() && ok;
}

/* Both guests have 128 MiB. Keep the stream open across exec so
 * the loader competes with the same cache for frames. */
static int stream_round(size_t span)
{
    if (start(STREAM)) return 0;
    int fd = open(PATH, O_RDONLY | O_CLOEXEC);
    int ok = fd >= 0;
    for (int pass = 0; ok && pass < 2; pass++) {
        ok = lseek(fd, 0, SEEK_SET) == 0;
        for (size_t off = 0; ok && off < span; off += BIG) {
            pattern(src64, off, BIG);
            ok = read(fd, in, BIG) == BIG && !memcmp(in, src64, BIG);
        }
        if (ok && span == STREAM_SIZE) ok = read(fd, in, 1) == 0;
    }
    if (ok) {
        pid_t pid = fork();
        if (!pid) {
            execl("/mnt/a/hello", "hello", (char *)NULL);
            _exit(1);
        }
        int status;
        ok = pid > 0 && waitpid(pid, &status, 0) == pid &&
             WIFEXITED(status) && WEXITSTATUS(status) == 7;
    }
    close(fd);
    return !stop() && ok;
}

static int stream(void)
{
    int fd = open("/bin/hello", O_RDONLY);
    ssize_t n = read(fd, data, sizeof data);
    close(fd);
    if (n <= 0 || n == sizeof data) return 0;
    hello_size = n;
    memset(in, 0, BIG);     /* Fault in the destination before the census. */
    if (!ours) return stream_round(STREAM_SIZE);
    /* Exercise the same lazy user pages before counting frames. */
    if (!stream_round(BIG)) return 0;

    int census = open("/dev/null", O_RDONLY);
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    int ok = 0;
    for (int i = 0; i < FRAME_TRIES; i++) {
        usleep(500000);
        if (frame_words_quiet(census, before) || !stream_round(STREAM_SIZE)) break;
        usleep(500000);
        if (frame_words_quiet(census, after)) break;
        if (units_born(before, after)) continue;
        /* Reclaim can also release pre-existing archive frames. */
        ok = frames_loose(after) >= frames_loose(before);
        break;
    }
    close(census);
    return ok;
}

static int cache_round(int report)
{
    if (start(CACHE)) return 0;
    char b[8] = {0};
    int fd = open(PATH, O_RDWR);
    int ok = read(fd, b, 1) == 1 && !lseek(fd, 0, SEEK_SET) && read(fd, b + 1, 1) == 1;
    close(fd);
    fd = open(PATH, O_RDWR);
    ok &= read(fd, b + 2, 1) == 1;
    close(fd);
    fd = open(PATH, O_RDWR);
    ok &= read(fd, b + 3, 1) == 1;
    int direct = open(PATH, O_RDONLY);
    ok &= pread(direct, b + 4, 1, 0) == 1 && pread(direct, b + 5, 1, 0) == 1;
    ok &= pread(fd, b + 6, 1, 0) == 1;
    char *d = mmap(NULL, 4096, PROT_READ, MAP_PRIVATE, direct, 0);
    long shared = result((long)mmap(NULL, 4096, PROT_READ, MAP_SHARED, direct, 0));
    int private_byte = d == MAP_FAILED ? -1 : *d;
    if (report) printf("t: cache %s private %d shared %ld\n", b, private_byte, shared);
    ok &= !strcmp(b, "AABBDDD") && private_byte == 'D' && shared == -ENODEV;
    if (shared > 0) munmap((void *)shared, 4096);
    if (d != MAP_FAILED) munmap(d, 4096);
    close(direct);
    volatile char *p = mmap(NULL, 8192, PROT_READ | PROT_EXEC, MAP_PRIVATE, fd, 0);
    if (p == MAP_FAILED) ok = 0;
    else {
        int status;
        pid_t pid = fork();
        if (!pid) _exit(p[0] != b[6]);
        ok &= waitpid(pid, &status, 0) == pid && !status && p[0] == b[6];
        ok &= pwrite(fd, "x", 1, 0) == 1 && p[0] == 'x' && pread(fd, b, 1, 0) == 1 && *b == 'x';
        ok &= pwrite(fd, src64, 8192, 0) == 8192 && !memcmp((void *)p, src64, 8192);
        ok &= pread(fd, b, 8, 4093) == 8 && !memcmp(b, src64 + 4093, 8);
        ok &= !ftruncate(fd, 3) && !p[3] && p[2] == (char)src64[2] && pread(fd, b, 8, 0) == 3;
        pid = fork();
        if (!pid) _exit(p[4096]);
        ok &= waitpid(pid, &status, 0) == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGBUS;
        munmap((void *)p, 8192);
    }
    close(fd);
    int daemon = stop();
    if (report) printf("t: cache coherence %d daemon %d\n", ok, daemon);
    return ok && !daemon;
}

/* A daemon frees its handle at RELEASE, so an open gets one. A
 * closer killed after the daemon read its RELEASE must not have a
 * second sent for it. One that exits with the file open must still
 * have its one. The daemon counts two. */
static int once(void)
{
    if (pipe(held) || pipe(go) || start(ONCE)) return 0;
    char c = 0;
    int status;
    pid_t closer = fork();
    if (!closer) {
        close(open(PATH, O_RDONLY));
        for (;;) pause();
    }
    int ok = closer > 0 && read(held[0], &c, 1) == 1 && !kill(closer, SIGKILL) &&
             waitpid(closer, &status, 0) == closer && write(go[1], &c, 1) == 1;
    if (!ok && closer > 0) kill(closer, SIGKILL);
    pid_t leaver = ok ? fork() : -1;
    if (!leaver) _exit(open(PATH, O_RDONLY) < 0);
    ok = ok && leaver > 0 && waitpid(leaver, &status, 0) == leaver && !status &&
         read(held[0], &c, 1) == 1;
    int daemon = stop();
    close(held[0]); close(held[1]); close(go[0]); close(go[1]);
    return ok && !daemon;
}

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
    int root = open("/bin/hello", O_RDONLY);
    mount("tmpfs", "/mnt/b", "tmpfs", 0, NULL);
    int tmp = open("/mnt/b/out", O_CREAT | O_RDWR, 0600);
    off_t x = 0, y = 100;
    printf("t: archive to fuse %ld\n", result(syscall(SYS_copy_file_range, root, &x, fd, &y, 1, 0)));
    printf("t: fuse to tmpfs %ld\n", result(syscall(SYS_copy_file_range, fd, &x, tmp, &y, 1, 0)));
    printf("t: tmpfs to fuse %ld\n", result(syscall(SYS_copy_file_range, tmp, &x, fd, &y, 1, 0)));
    printf("t: fuse copy %ld\n", result(syscall(SYS_copy_file_range, fd, &x, fd, &y, 5, 0)));
    printf("t: fuse data %d\n", pread(fd, dst, 5, 100) == 5 && !memcmp(src, dst, 5));
    close(root);
    close(tmp);
    umount("/mnt/b");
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

/* Keep the first LIVE nodes pinned while new lookups force eviction.
 * Node 2 carries the large transfer, others identify themselves. */
static int scale(int report)
{
    static unsigned char src[PAYLOAD], dst[PAYLOAD];
    int fd[LIVE], opened = 0, checked = 0, closed = 0, looked = 0;
    char path[48];
    struct stat st;
    if (start(SCALE) != 0) {
        if (report) printf("t: scale mount failed\n");
        return 0;
    }
    for (int i = 0; i < TOTAL; i++) {
        snprintf(path, sizeof path, "/mnt/a/%d", i);
        if (i < LIVE) {
            fd[i] = open(path, O_RDWR);
            if (fd[i] < 0) break;
            opened++;
        } else if (stat(path, &st) != 0 || st.st_ino != (ino_t)i + 2) {
            break;
        }
        looked++;
    }
    for (size_t i = 0; i < sizeof src; i++)
        src[i] = (unsigned char)(i * 13 + i / 256);
    int large = opened && write(fd[0], src, sizeof src) == sizeof src &&
                pread(fd[0], dst, sizeof dst, 0) == sizeof dst && !memcmp(src, dst, sizeof dst);
    for (int i = 0; i < opened; i++) {
        unsigned char byte;
        if (fstat(fd[i], &st) == 0 && st.st_ino == (ino_t)i + 2 &&
            pread(fd[i], &byte, 1, 0) == 1 && byte == (i ? i + 2 : src[0]))
            checked++;
    }
    for (int i = 0; i < opened; i++)
        closed += close(fd[i]) == 0;
    int status = stop();
    if (report)
        printf("t: nodes %d open %d read and stat %d closed %d 32K %d daemon %d\n",
               looked, opened, checked, closed, large, status);
    return looked == TOTAL && checked == LIVE && closed == LIVE && large && !status;
}

static int mapped(int report)
{
    if (start(MAPPED)) return 0;
    int rw = PROT_READ | PROT_WRITE;
    int fd = open(PATH, O_RDWR), ro = open(PATH, O_RDONLY), direct = open(PATH, O_RDWR);
    long denied = result((long)mmap(NULL, 4096, rw, MAP_SHARED, ro, 0));
    long dio = result((long)mmap(NULL, 4096, rw, MAP_SHARED, direct, 0));
    if (report) printf("t: shared ro %ld direct %ld\n", denied, dio);
    close(direct);
    char *p = mmap(NULL, 12288, rw, MAP_SHARED, fd, 0);
    char *q = mmap(NULL, 12288, PROT_READ, MAP_SHARED, ro, 0);
    int ok = denied == -EACCES && dio == -ENODEV && p != MAP_FAILED && q != MAP_FAILED;
    if (ok) {
        char b[8];
        ok &= mprotect(q, 4096, rw) == -1 && errno == EACCES;
        ok &= !mprotect(p, 12288, PROT_READ) && !p[0] && !q[0] && !mprotect(p, 12288, rw);
        p[0] = 'a';
        int status;
        pid_t pid = fork();
        if (!pid) {
            p[1] = 'b';
            _exit(0);
        }
        ok &= waitpid(pid, &status, 0) == pid && !status && q[1] == 'b';
        p[4200] = 'b';
        p[8200] = 'c';
        p[8300] = 'z';
        ok &= q[0] == 'a' && q[4200] == 'b' && read(fd, b, 1) == 1 && *b == 'a' &&
              pread(ro, b, 1, 8200) == 1 && *b == 'c';
        long async = result(msync(p, 12288, MS_ASYNC));
        long inv = result(msync(p, 12288, MS_INVALIDATE));
        long sync = result(msync(p, 12288, MS_SYNC));
        if (report) printf("t: async %ld invalidate %ld sync %ld\n", async, inv, sync);
        ok &= !async && !inv && !sync;
        ok &= msync(p + 1, 4096, MS_SYNC) == -1 && errno == EINVAL;
        ok &= msync(p, 4096, MS_SYNC | MS_ASYNC) == -1 && errno == EINVAL;
        p[1] = 'd';
        ok &= !fsync(fd);
        p[2] = 'e';
        ok &= !fdatasync(fd);
        p[3] = 'f';
        ok &= pwrite(fd, "g", 1, 4) == 1 && !memcmp(q, "adefg", 5);
        p[5] = 'h';
        p[100] = p[4096] = 'x';
        ok &= !ftruncate(fd, 7) && !q[100] && q[5] == 'h';
        pid = fork();
        if (!pid) _exit(*(volatile char *)(p + 4096));
        ok &= waitpid(pid, &status, 0) == pid && WIFSIGNALED(status) && WTERMSIG(status) == SIGBUS;
        munmap(q, 12288);
        close(ro);
        close(fd);
        p[6] = 'i';
        ok &= !munmap(p, 12288);
        fd = open(PATH, O_RDWR);
        ok &= read(fd, b, 8) == 7 && !memcmp(b, "adefghi", 7);
        for (int i = 0; i < 2; i++) {
            pid = fork();
            if (!pid) {
                char *a = mmap(NULL, 4096, rw, MAP_SHARED, fd, 0);
                a[i] = 'j' + i;
                if (i) kill(getpid(), SIGKILL);
                _exit(0);
            }
            ok &= waitpid(pid, &status, 0) == pid &&
                  (i ? WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL : !status);
        }
        ok &= !fsync(fd) && pread(fd, b, 7, 0) == 7 && !memcmp(b, "jkefghi", 7);
        p = mmap(NULL, 4096, rw, MAP_SHARED, fd, 0);
        if (p == MAP_FAILED) ok = 0;
        else {
            *p = 'x';
            int trunc = open(PATH, O_RDWR | O_TRUNC);
            ok &= trunc >= 0 && !munmap(p, 4096) && !pread(fd, b, 1, 0);
            close(trunc);
        }
    } else close(ro);
    close(fd);
    int daemon = stop();
    if (report) printf("t: mapped %d daemon %d\n", ok, daemon);
    return ok && !daemon;
}

/* The daemon already copied the first WRITE. Redirty the same
 * frame in a child. On Punix hold the reply until the store.
 * Linux can block the store waiting for that reply. */
static int redirty(void)
{
    if (pipe(held) || pipe(go) || start(RACING)) return 0;
    int fd = open(PATH, O_RDWR), status;
    char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (p == MAP_FAILED) return 0;
    *p = 'A';
    pid_t pid = fork();
    if (!pid) {
        char x;
        if (read(held[0], &x, 1) != 1) _exit(1);
        *p = 'B';
        _exit(write(go[1], &x, 1) != 1);
    }
    int ok = pid > 0 && !msync(p, 4096, MS_SYNC);
    if (!ok && pid > 0) kill(pid, SIGKILL);
    ok &= waitpid(pid, &status, 0) == pid && !status && *p == 'B' && !fsync(fd);
    munmap(p, 4096);
    close(fd);
    int daemon = stop();
    close(held[0]); close(held[1]); close(go[0]); close(go[1]);
    return ok && !daemon;
}

static int write_error(int mode, int report)
{
    if (start(mode)) return 0;
    int fd = open(PATH, O_RDWR);
    char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    long r = 0;
    if (p != MAP_FAILED) {
        *p = 'x';
        r = result(msync(p, 4096, MS_SYNC));
        munmap(p, 4096);
    }
    close(fd);
    int daemon = stop();
    long expected = mode == FAILWRITE ? -ENOSPC : ours ? -ENOTCONN : -ECONNABORTED;
    if (report) printf("t: writeback %s error matched %d daemon %d\n",
                       mode == FAILWRITE ? "ENOSPC" : "abort", r == expected, daemon);
    return !daemon && r == expected;
}

/* Close before dirtying so exit has only the mapping to retire.
 * On Punix eight slow page writes outlast the collection window.
 * The daemon checks its private copy at disconnect. */
static int dirty_exit(int mode, int killed)
{
    int ready[2], status = 0;
    if (start(mode) || pipe(ready)) return 0;
    pid_t pid = fork();
    if (!pid) {
        close(ready[0]);
        int fd = open(PATH, O_RDWR);
        void *p = mmap(NULL, PAYLOAD, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
        if (p == MAP_FAILED || close(fd)) _exit(1);
        memcpy(p, src64, PAYLOAD);
        if (write(ready[1], "x", 1) != 1) _exit(2);
        if (killed) for (;;) pause();
        _exit(0);
    }
    close(ready[1]);
    char c;
    int ok = pid > 0 && read(ready[0], &c, 1) == 1;
    close(ready[0]);
    if (ok && killed) ok = kill(pid, SIGKILL) == 0;
    int collected = 0;
    for (int i = 0; ok && i < 25; i++) {
        if (waitpid(pid, &status, WNOHANG) == pid) {
            collected = 1;
            break;
        }
        usleep(10000);
    }
    if (mode == SILENT) {
        kill(child, SIGKILL);
        waitpid(child, NULL, 0);
    }
    if (!collected && pid > 0) {
        if (ours) ok = 0;
        if (waitpid(pid, &status, 0) != pid) ok = 0;
    }
    int clean = mode == SILENT ? !umount2("/mnt/a", 0) : !stop();
    return ok && clean && (killed ? WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL :
                                   WIFEXITED(status) && !WEXITSTATUS(status));
}

int main(void)
{
    int ko = open("/lib/fuse.ko", O_RDONLY | O_CLOEXEC);
    ours = syscall(SYS_finit_module, ko, "", 0) < 0 && errno == ENOSYS;
    close(ko);
    setvbuf(stdout, NULL, _IOLBF, 0);
    for (size_t i = 0; i < BIG; i++)
        src64[i] = (unsigned char)(i * 13 + i / 251);
    printf("t: slow shared exit %d\n", dirty_exit(SLOW, 0));
    printf("t: slow shared kill %d\n", dirty_exit(SLOW, 1));
    printf("t: silent shared kill %d\n", dirty_exit(SILENT, 1));
    mapped(1);
    printf("t: redirty during writeback %d\n", redirty());
    write_error(FAILWRITE, 1);
    write_error(ABORTWRITE, 1);
    cache_round(1);
    printf("t: one RELEASE for a killed closer and for an exit %d\n", once());
    printf("t: 64K two writes, readv room, offsets and faults %d\n", large(LARGE));
    printf("t: 64K sixteen 4K writes %d\n", large(CLAMP));
    printf("t: short second write %d\n", large(PARTIAL));
    printf("t: unaligned 5000-byte limit %d\n", large(UNEVEN));
    printf("t: 128K advertised limit %d\n", large(WIDE));
    if (start(NORMAL) != 0) {
        printf("t: no mount\nt: done\n");
        fflush(stdout);
        for (;;) pause();
    }
    exercise();
    printf("t: handles, sync flags, flush and ENOSYS counts %d\n", stop());
    if (start(RDONLY) == 0) {
        printf("t: MS_RDONLY wronly %ld\n", result(open(PATH, O_WRONLY)));
        printf("t: MS_RDONLY rdwr %ld\n", result(open(PATH, O_RDWR)));
        printf("t: readonly daemon %d\n", stop());
    }
    scale(1);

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
    int preserved = !ours;
    if (ours) {
        int fd = open("/dev/null", O_RDWR);
        unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
        for (int i = 0; i < FRAME_TRIES; i++) {
            usleep(500000);
            if (frame_words_quiet(fd, before)) break;
            if (!dirty_exit(SILENT, 1) || !mapped(0) || !write_error(FAILWRITE, 0) || !write_error(ABORTWRITE, 0) ||
                !cache_round(0) || !scale(!i) || !large(LARGE) || !large(PARTIAL)) break;
            usleep(500000);
            if (frame_words_quiet(fd, after)) break;
            if (units_born(before, after)) continue;
            preserved = frames_loose(after) == frames_loose(before);
            break;
        }
        close(fd);
    } else {
        scale(1);
    }
    printf("t: frames preserved %d\n", preserved);
    printf("t: FUSE shared frames and refault %d\n", pressure());
    printf("t: FUSE 140 MiB twice, exec and recovery %d\n", stream());
    printf("t: done\n");
    fflush(stdout);
    for (;;) pause();
}
