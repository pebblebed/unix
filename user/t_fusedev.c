/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The judge of /dev/fuse with no filesystem mounted (PLAN.md, u1c;
 * files/fuse*; test/boot/run.sh, "init=/bin/t_fusedev fusetest"). Not
 * in test/diff: before a mount every read and write of the
 * descriptor is EPERM on the reference kernel too, and its boot loads
 * no fuse module, so there is nothing to compare past the first three
 * lines here. The rest runs on this kernel alone: the descriptor is
 * mounted on /mnt by mount(2) (PLAN.md, u1d; user/t_fusemount.c is
 * that call's judge), and the boot test's ioctl stands in for the
 * requests a filesystem would send until u1e's opcodes
 * (FUSE_DEV_IOC_SELFTEST: 2 has a kernel thread send one request,
 * opcode 0x7001, node 7, the ten bytes "hello fuse", and print the
 * answer it gets; ENOTTY unless booted with "fusetest"). This
 * program is the daemon. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mount.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/uio.h>
#include <unistd.h>

#define FUSE_DEV_IOC_SELFTEST 0xe570

struct in_header {
    uint32_t len, opcode;
    uint64_t unique, nodeid;
    uint32_t uid, gid, pid;
    uint16_t total_extlen, padding;
};
struct out_header {
    uint32_t len;
    int32_t error;
    uint64_t unique;
};

static char big[8192];

static const char *err(long r) { return r < 0 ? strerror(errno) : "ok"; }

static int ready(int fd, int *in, int *out, int *er)
{
    struct pollfd p = { .fd = fd, .events = POLLIN | POLLOUT };
    int n = poll(&p, 1, 0);
    *in = (p.revents & POLLIN) != 0;
    *out = (p.revents & POLLOUT) != 0;
    *er = (p.revents & POLLERR) != 0;
    return n;
}

/* Wait for a request to be queued, by poll. */
static int wait_in(int fd)
{
    struct pollfd p = { .fd = fd, .events = POLLIN };
    return poll(&p, 1, 5000);
}

int main(void)
{
    struct stat sb;
    struct in_header ih;
    struct out_header oh;
    char line[256];
    int in, out, er, n;
    long r, r2, r3, r4;

    setvbuf(stdout, NULL, _IOLBF, 0);
    int fd = open("/dev/fuse", O_RDWR);
    printf("t: fuse open: %s\n", fd >= 0 ? "ok" : strerror(errno));
    if (fd < 0)
        return 1;
    r = fstat(fd, &sb);
    printf("t: fuse fstat: chr %d, rdev %u:%u\n", r == 0 && S_ISCHR(sb.st_mode), major(sb.st_rdev),
           minor(sb.st_rdev));

    /* Not mounted: Linux's answers. */
    r = read(fd, big, sizeof big);
    snprintf(line, sizeof line, "%ld, %s", r, err(r));
    memset(&oh, 0, sizeof oh);
    oh.len = sizeof oh; oh.unique = 2048;
    r = write(fd, &oh, sizeof oh);
    printf("t: fuse before the mount: read %s; write %ld, %s\n", line, r, err(r));
    n = ready(fd, &in, &out, &er);
    printf("t: fuse poll before the mount: %d, in %d, out %d, err %d\n", n, in, out, er);
    r = ioctl(fd, 0x8004e500, &n);      /* FUSE_DEV_IOC_CLONE */
    printf("t: fuse clone ioctl: %ld, %s\n", r, err(r));

    char data[96];
    snprintf(data, sizeof data, "fd=%d,rootmode=40000,user_id=0,group_id=0", fd);
    r = mount("fuse", "/mnt", "fuse", MS_NOSUID | MS_NODEV, data);
    printf("t: fuse mount: %ld\n", r);
    if (r != 0) {
        printf("t: fuse done (no mount: %s)\n", strerror(errno));
        return 0;
    }

    /* INIT, which the mount sends (PLAN.md, u1e): read and answered,
     * so that what follows finds nothing queued. */
    {
        uint32_t iv[4] = { 0, 0, 0, 0 }, ov[2] = { 7, 31 };
        char irep[16 + 64];
        r = read(fd, big, sizeof big);
        memcpy(&ih, big, sizeof ih);
        if (r >= (long)(sizeof ih + sizeof iv))
            memcpy(iv, big + sizeof ih, sizeof iv);
        memset(irep, 0, sizeof irep);
        oh.len = sizeof irep; oh.error = 0; oh.unique = ih.unique;
        memcpy(irep, &oh, sizeof oh);
        memcpy(irep + sizeof oh, ov, sizeof ov);
        r2 = write(fd, irep, sizeof irep);
        printf("t: fuse INIT: %ld bytes, opcode %u, node %lu, version %u.%u, readahead %u, flags %u; its reply: %ld\n",
               r, ih.opcode, (unsigned long)ih.nodeid, iv[0], iv[1], iv[2], iv[3], r2);
    }

    /* The descriptor's errors with nothing queued. */
    r = read(fd, big, 8191);
    printf("t: fuse read into 8191 bytes: %ld, %s\n", r, err(r));
    int fl = fcntl(fd, F_GETFL);
    fcntl(fd, F_SETFL, fl | O_NONBLOCK);
    r = read(fd, big, sizeof big);
    printf("t: fuse non-blocking read with nothing queued: %ld, %s\n", r, err(r));
    fcntl(fd, F_SETFL, fl);
    n = ready(fd, &in, &out, &er);
    printf("t: fuse poll with nothing queued: %d, in %d, out %d, err %d\n", n, in, out, er);
    oh.len = sizeof oh; oh.error = 0; oh.unique = 2048;
    r = write(fd, &oh, sizeof oh);
    printf("t: fuse reply with an unknown id: %ld, %s\n", r, err(r));
    r = write(fd, &oh, sizeof oh - 1);
    snprintf(line, sizeof line, "of 15 bytes: %ld, %s", r, err(r));
    oh.len = 17;
    r2 = write(fd, &oh, sizeof oh);
    int e2 = errno;
    oh.len = sizeof oh; oh.error = 1;
    r3 = write(fd, &oh, sizeof oh);
    int e3 = errno;
    oh.error = -512;
    r4 = write(fd, &oh, sizeof oh);
    int e4 = errno;
    oh.error = 0; oh.unique = 0;
    r = write(fd, &oh, sizeof oh);
    printf("t: fuse reply %s; with a wrong length: %ld, %s; error 1: %ld, %s; error -512: %ld, %s; id 0: %ld, %s\n",
           line, r2, strerror(e2), r3, strerror(e3), r4, strerror(e4), r, err(r));

    /* A request from the kernel, read whole and answered by write. */
    r = ioctl(fd, FUSE_DEV_IOC_SELFTEST, 2);
    if (r != 0) {
        printf("t: fuse done (no test ioctl: %s)\n", strerror(errno));
        return 0;
    }
    n = wait_in(fd);
    ready(fd, &in, &out, &er);
    printf("t: fuse a request sent: %ld; poll %d, in %d, out %d\n", r, n, in, out);
    memset(big, 0, sizeof big);
    r = read(fd, big, sizeof big);
    memcpy(&ih, big, sizeof ih);
    printf("t: fuse read: %ld bytes, len %u, opcode 0x%x, node %lu, unique %s, uid %u, the bytes %s\n", r, ih.len,
           ih.opcode, (unsigned long)ih.nodeid, ih.unique != 0 ? "not 0" : "0", ih.uid,
           r == 50 && memcmp(big + sizeof ih, "hello fuse", 10) == 0 ? "ours" : "not ours");
    uint64_t first = ih.unique;
    char rep[64];
    oh.len = sizeof oh + 10; oh.error = 0; oh.unique = ih.unique;
    memcpy(rep, &oh, sizeof oh);
    memcpy(rep + sizeof oh, big + sizeof ih, 10);
    r = write(fd, rep, sizeof oh + 10);
    r2 = write(fd, rep, sizeof oh + 10);
    { int e0 = errno; usleep(300000); errno = e0; }    /* the kernel thread's line first */
    printf("t: fuse reply: %ld; again: %ld, %s\n", r, r2, err(r2));

    /* A second, read by readv into two iovecs and answered by writev. */
    r = ioctl(fd, FUSE_DEV_IOC_SELFTEST, 2);
    wait_in(fd);
    struct iovec rv[2] = { { &ih, sizeof ih }, { big, sizeof big - sizeof ih } };
    r = readv(fd, rv, 2);
    oh.len = sizeof oh + 10; oh.error = 0; oh.unique = ih.unique;
    struct iovec wv[2] = { { &oh, sizeof oh }, { big, 10 } };
    r2 = writev(fd, wv, 2);
    { int e0 = errno; usleep(300000); errno = e0; }    /* the kernel thread's line first */
    printf("t: fuse readv: %ld bytes, len %u, a new unique %d; writev: %ld\n", r, ih.len,
           ih.unique != first && ih.unique != 0, r2);
    struct iovec sv[2] = { { &ih, sizeof ih }, { big, 8191 - sizeof ih } };
    r = readv(fd, sv, 2);
    printf("t: fuse readv into 8191 bytes: %ld, %s\n", r, err(r));

    /* A third, answered with an error; a body with an error is refused
     * and the request then answered EIO. */
    r = ioctl(fd, FUSE_DEV_IOC_SELFTEST, 2);
    wait_in(fd);
    r = read(fd, big, sizeof big);
    memcpy(&ih, big, sizeof ih);
    oh.len = sizeof oh; oh.error = -ENOENT; oh.unique = ih.unique;
    r = write(fd, &oh, sizeof oh);
    r2 = ioctl(fd, FUSE_DEV_IOC_SELFTEST, 2);
    wait_in(fd);
    r2 = read(fd, big, sizeof big);
    memcpy(&ih, big, sizeof ih);
    oh.len = sizeof oh + 10; oh.error = -ENOENT; oh.unique = ih.unique;
    memcpy(rep, &oh, sizeof oh);
    r2 = write(fd, rep, sizeof oh + 10);
    int eb = errno;
    usleep(300000);                     /* the kernel threads' two lines first: one serial port */
    errno = eb;
    printf("t: fuse reply of an error: %ld; of an error with a body: %ld, %s\n", r, r2, err(r2));

    /* A reply longer than the sender's buffer (64 bytes there). */
    r = ioctl(fd, FUSE_DEV_IOC_SELFTEST, 2);
    wait_in(fd);
    r = read(fd, big, sizeof big);
    memcpy(&ih, big, sizeof ih);
    memset(big, 'x', 80);
    oh.len = sizeof oh + 65; oh.error = 0; oh.unique = ih.unique;
    struct iovec lv[2] = { { &oh, sizeof oh }, { big, 65 } };
    r = writev(fd, lv, 2);
    { int e0 = errno; usleep(300000); errno = e0; }    /* the kernel thread's line first */
    printf("t: fuse reply longer than the sender's buffer: %ld, %s\n", r, err(r));

    /* The largest reply, FUSE_REPLY_MAX: a 16-byte header and a page
     * (FUSE_IO_MAX), to a sender with room for the page (the test's
     * arg 3), by writev in three iovecs. First one byte more, refused
     * (EINVAL, as Linux refuses a reply longer than its request's);
     * then a bad second iovec (EFAULT); then the reply whole, which
     * the request still awaits: neither of the first two delivered
     * anything. The kernel's line says the page arrived exact. */
    static char page[4097];
    for (int i = 0; i < 4097; i++)
        page[i] = (char)(7 * i + 3);
    r = ioctl(fd, FUSE_DEV_IOC_SELFTEST, 3);
    wait_in(fd);
    r = read(fd, big, sizeof big);
    memcpy(&ih, big, sizeof ih);
    oh.len = sizeof oh + 4097; oh.error = 0; oh.unique = ih.unique;
    struct iovec mv[3] = { { &oh, sizeof oh }, { page, 2048 }, { page + 2048, 2049 } };
    r2 = writev(fd, mv, 3);
    e2 = errno;
    oh.len = sizeof oh + 4096;
    mv[2].iov_len = 2048;
    struct iovec bv[3] = { { &oh, sizeof oh }, { (void *)8, 2048 }, { page + 2048, 2048 } };
    r3 = writev(fd, bv, 3);
    e3 = errno;
    r4 = writev(fd, mv, 3);
    usleep(300000);                     /* the kernel thread's line first: one serial port */
    printf("t: fuse writev of 4113 bytes: %ld, %s; with a bad second iovec: %ld, %s; of 4112 in three: %ld\n",
           r2, strerror(e2), r3, strerror(e3), r4);

    /* A request left unanswered at the close: its sender gets
     * ENOTCONN (the kernel's line). */
    r = ioctl(fd, FUSE_DEV_IOC_SELFTEST, 2);
    wait_in(fd);
    r = read(fd, big, sizeof big);
    r2 = close(fd);
    usleep(300000);                     /* the kernel thread's line first: one serial port */
    printf("t: fuse a request read and left: %ld bytes; close: %ld\n", r, r2);
    r = umount2("/mnt", 0);
    printf("t: fuse umount2 after the close: %ld\n", r);
    printf("t: fuse done\n");
    return 0;
}
