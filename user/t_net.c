/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The frame descriptor's judge (PLAN.md, n1j; syscall/ABI.md,
 * /dev/net0), run as init by the boot test (test/boot/run.sh), whose
 * machine has the virtio network device on QEMU's user network. Not a
 * differential test: the reference kernel has no such device. Hosted
 * C against musl 1.2.5.
 *
 * In order: the open, fstat and a second open refused; the MAC and the
 * MTU by ioctl; a read with nothing received (EAGAIN); the lengths a
 * write refuses; then a hundred ARP requests for the gateway, 10.0.2.2,
 * each answered: fifty waited for by poll, fifty by edge-triggered
 * epoll (read to EAGAIN at each edge, and no edge again after it);
 * a blocking read; a short buffer (the frame cut, the rest gone);
 * readv across three iovecs and writev of one; writev gathered into
 * one frame (PLAN.md, n1j2): an ARP request in three iovecs, the
 * header apart from the payload as gVisor's endpoint writes it, and
 * its reply read by readv into three small ones; the largest frame in
 * two iovecs; a total one byte over it refused; a bad pointer after a
 * good iovec refused with nothing sent, the frames counted by the
 * device's own count; the close, and a new open. One "t: " line per
 * fact; it ends by sleeping. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/uio.h>
#include <unistd.h>

#define NETDEV_GETMAC 0x89f0
#define NETDEV_GETMTU 0x89f1
#define NETDEV_GETTXCOUNT 0x89f2
#define ARP_LEN 42

static uint8_t mac[6];
static const uint8_t me_ip[4] = { 10, 0, 2, 15 }, gw_ip[4] = { 10, 0, 2, 2 };

static void arp_request(uint8_t *f)
{
    memset(f, 0, ARP_LEN);
    memset(f, 0xff, 6);
    memcpy(f + 6, mac, 6);
    f[12] = 0x08; f[13] = 0x06;               /* ARP */
    f[15] = 1;                                /* Ethernet */
    f[16] = 0x08; f[17] = 0x00;               /* IPv4 */
    f[18] = 6; f[19] = 4;
    f[21] = 1;                                /* request */
    memcpy(f + 22, mac, 6);
    memcpy(f + 28, me_ip, 4);
    memcpy(f + 38, gw_ip, 4);
}

/* The gateway's reply to us. */
static int arp_reply(const uint8_t *f, long n)
{
    return n >= ARP_LEN && memcmp(f, mac, 6) == 0 && f[12] == 0x08 && f[13] == 0x06 && f[21] == 2 &&
           memcmp(f + 28, gw_ip, 4) == 0 && memcmp(f + 32, mac, 6) == 0 && memcmp(f + 38, me_ip, 4) == 0;
}

static int sent, replies, other;

/* The frames the device was offered since boot. */
static uint64_t txcount(int fd)
{
    uint64_t c = 0;
    ioctl(fd, NETDEV_GETTXCOUNT, &c);
    return c;
}

static void send_req(int fd)
{
    uint8_t f[ARP_LEN];
    arp_request(f);
    if (write(fd, f, ARP_LEN) == ARP_LEN)
        sent++;
}

/* Read to EAGAIN, counting what came. */
static void drain(int fd)
{
    uint8_t b[2048];
    long n;
    while ((n = read(fd, b, sizeof b)) > 0) {
        if (arp_reply(b, n))
            replies++;
        else
            other++;
    }
}

int main(void)
{
    int fd = open("/dev/net0", O_RDWR | O_NONBLOCK);
    int e0 = errno;
    printf("t: net open: %s\n", fd >= 0 ? "ok" : strerror(e0));
    if (fd < 0)
        goto end;
    struct stat st;
    int sr = fstat(fd, &st);
    int chr = sr == 0 && S_ISCHR(st.st_mode);
    printf("t: net fstat: chr %d, rdev %u:%u\n", chr, major(st.st_rdev), minor(st.st_rdev));
    int fd2 = open("/dev/net0", O_RDWR);
    int e2 = errno;
    printf("t: net second open: %d, %s\n", fd2, fd2 < 0 ? strerror(e2) : "opened");

    int mr = ioctl(fd, NETDEV_GETMAC, mac);
    int mtu = 0;
    int tr = ioctl(fd, NETDEV_GETMTU, &mtu);
    printf("t: net mac %d %02x:%02x:%02x:%02x:%02x:%02x, mtu %d %d\n", mr, mac[0], mac[1], mac[2], mac[3],
           mac[4], mac[5], tr, mtu);

    uint8_t b[2048];
    long n = read(fd, b, sizeof b);
    int e3 = errno;
    printf("t: net read with nothing received: %ld, %s\n", n, n < 0 ? strerror(e3) : "data");
    struct pollfd p0 = { fd, POLLIN | POLLOUT, 0 };
    int pr = poll(&p0, 1, 0);
    printf("t: net poll with nothing received: %d, in %d, out %d\n", pr, !!(p0.revents & POLLIN),
           !!(p0.revents & POLLOUT));

    memset(b, 0, sizeof b);
    long w13 = write(fd, b, 13);
    int e4 = errno;
    long w1515 = write(fd, b, 1515);
    int e5 = errno;
    printf("t: net write of 13 bytes: %ld %s; of 1515: %ld %s\n", w13, strerror(e4), w1515, strerror(e5));

    /* Fifty by poll. */
    for (int i = 0; i < 50; i++) {
        send_req(fd);
        struct pollfd p = { fd, POLLIN, 0 };
        if (poll(&p, 1, 2000) == 1 && (p.revents & POLLIN))
            drain(fd);
    }
    printf("t: net poll: 50 exchanges, %d sent, %d replies, %d other\n", sent, replies, other);

    /* Fifty by edge-triggered epoll. */
    int ep = epoll_create1(0);
    struct epoll_event ev = { .events = EPOLLIN | EPOLLET, .data.u32 = 7 };
    int cr = epoll_ctl(ep, EPOLL_CTL_ADD, fd, &ev);
    int edges = 0, again = 0, bad = 0;
    for (int i = 0; i < 50; i++) {
        send_req(fd);
        struct epoll_event out[2];
        int k = epoll_wait(ep, out, 2, 2000);
        if (k == 1 && out[0].data.u32 == 7 && (out[0].events & EPOLLIN)) {
            edges++;
            drain(fd);
            if (epoll_wait(ep, out, 2, 0) != 0)
                again++;              /* no edge after the read to EAGAIN */
        } else {
            bad++;
        }
    }
    printf("t: net epoll ET: add %d, %d edges, %d reported again after EAGAIN, %d waits without one\n", cr,
           edges, again, bad);
    printf("t: net 100 ARP exchanges with the gateway, %s (%d sent, %d replies, %d other)\n",
           sent == 100 && replies == 100 ? "none lost" : "LOST", sent, replies, other);

    /* A blocking read. */
    fcntl(fd, F_SETFL, 0);
    send_req(fd);
    n = read(fd, b, sizeof b);
    printf("t: net blocking read: %ld bytes, reply %d\n", n, arp_reply(b, n));

    /* A short buffer: the frame cut, its rest gone with the call. */
    fcntl(fd, F_SETFL, O_NONBLOCK);
    send_req(fd);
    struct pollfd p1 = { fd, POLLIN, 0 };
    poll(&p1, 1, 2000);
    uint8_t s20[20];
    long n20 = read(fd, s20, sizeof s20);
    long nx = read(fd, b, sizeof b);
    int e6 = errno;
    printf("t: net short read: %ld bytes, the head %s; then %ld, %s\n", n20,
           n20 == 20 && memcmp(s20, mac, 6) == 0 ? "ours" : "wrong", nx, nx < 0 ? strerror(e6) : "more");

    /* readv across three iovecs, writev of one. */
    uint8_t f[ARP_LEN];
    arp_request(f);
    struct iovec wv = { f, ARP_LEN };
    long wn = writev(fd, &wv, 1);
    poll(&p1, 1, 2000);
    uint8_t a[10], c[20];
    struct iovec rv[3] = { { a, sizeof a }, { c, sizeof c }, { b, sizeof b } };
    long rn = readv(fd, rv, 3);
    uint8_t whole[64];
    memcpy(whole, a, 10);
    memcpy(whole + 10, c, 20);
    memcpy(whole + 30, b, rn > 30 ? (rn - 30 < 34 ? rn - 30 : 34) : 0);
    printf("t: net writev %ld; readv %ld bytes, reply %d\n", wn, rn, arp_reply(whole, rn));

    /* writev gathered: an ARP request in three iovecs, the Ethernet
     * header, the ARP fixed part, the addresses; one frame. */
    drain(fd);
    uint64_t t0 = txcount(fd);
    arp_request(f);
    struct iovec w3[3] = { { f, 14 }, { f + 14, 8 }, { f + 22, ARP_LEN - 22 } };
    long g3 = writev(fd, w3, 3);
    uint64_t t1 = txcount(fd);
    poll(&p1, 1, 2000);
    uint8_t r0[14], r1[14], r2[40];
    struct iovec rv3[3] = { { r0, sizeof r0 }, { r1, sizeof r1 }, { r2, sizeof r2 } };
    long rg = readv(fd, rv3, 3);
    memcpy(whole, r0, 14);
    memcpy(whole + 14, r1, 14);
    memcpy(whole + 28, r2, rg > 28 ? (rg - 28 < 36 ? rg - 28 : 36) : 0);
    printf("t: net writev of three iovecs: %ld, frames +%lu; readv of three small: %ld bytes, reply %d\n",
           g3, (unsigned long)(t1 - t0), rg, arp_reply(whole, rg));

    /* The largest frame, 1514 bytes, in two iovecs: a header to the
     * broadcast address with the local experimental type, and 1500
     * bytes of payload; then one byte more, refused as write refuses
     * it, and nothing sent. */
    static uint8_t big[1515];
    memset(big, 0x5a, sizeof big);
    memset(big, 0xff, 6);
    memcpy(big + 6, mac, 6);
    big[12] = 0x88; big[13] = 0xb5;
    uint64_t t2 = txcount(fd);
    struct iovec wb[2] = { { big, 14 }, { big + 14, 1500 } };
    long gb = writev(fd, wb, 2);
    uint64_t t3 = txcount(fd);
    struct iovec wl[2] = { { big, 14 }, { big + 14, 1501 } };
    long gl = writev(fd, wl, 2);
    int e7 = errno;
    uint64_t t4 = txcount(fd);
    printf("t: net writev of 1514 bytes in two iovecs: %ld, frames +%lu; of 1515: %ld %s, frames +%lu\n",
           gb, (unsigned long)(t3 - t2), gl, gl < 0 ? strerror(e7) : "sent", (unsigned long)(t4 - t3));

    /* A bad pointer after a good iovec: an unmapped user address (the
     * copy faults) and a kernel one (the range check refuses it);
     * EFAULT each time, and no frame, not even the header's. */
    arp_request(f);
    struct iovec wf[2] = { { f, 14 }, { (void *)8, ARP_LEN - 14 } };
    long gf = writev(fd, wf, 2);
    int e8 = errno;
    struct iovec wk[2] = { { f, 14 }, { (void *)0xffff800000000000ul, ARP_LEN - 14 } };
    long gk = writev(fd, wk, 2);
    int e9 = errno;
    uint64_t t5 = txcount(fd);
    struct pollfd p2 = { fd, POLLIN, 0 };
    int got = poll(&p2, 1, 200);
    printf("t: net writev with a bad pointer after a good iovec: %ld %s; a kernel one: %ld %s; frames +%lu, "
           "replies %d\n", gf, gf < 0 ? strerror(e8) : "sent", gk, gk < 0 ? strerror(e9) : "sent",
           (unsigned long)(t5 - t4), got);

    close(ep);
    close(fd);
    int fd3 = open("/dev/net0", O_RDWR);
    printf("t: net open after close: %s\n", fd3 >= 0 ? "ok" : strerror(errno));
    close(fd3);
end:
    printf("t: net done\n");
    fflush(stdout);
    for (;;)
        pause();
}
