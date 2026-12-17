/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted: the virtio network device over the proved queue
 * (arch/x86_64/INVARIANTS.md, "devices/virtio/";
 * devices/virtio/INVARIANTS.md, "The network device").
 *
 * Two queues (virtq.c, emitted from virtq.lean): receive, whose
 * VIRTQ_N buffers are offered device-writable at start and offered
 * again as each is done with; transmit, whose buffers are taken for
 * one frame and freed when the device returns them. Every call of a
 * queue's four operations is under that queue's lock and gives it
 * only descriptors the caller holds: one it took (virtq_alloc), or
 * one a reap returned, until its offer or free. A buffer is touched
 * only while its descriptor is held, which is the test program's
 * `touchS` (virtq.lean), so the device has no buffer this file reads
 * or writes (virtq_thm.lean, touch_exclusive, not_offered_stable).
 *
 * The interrupt (INTx, level, through the I/O APIC): the stub reads
 * the device's ISR status, which lowers the line, posts to the
 * network thread and acknowledges; it touches no queue. The thread,
 * pinned to the stub's CPU as the handoff asks (time/handoff.lean),
 * reaps both used rings an entry at a time, unmasked, each entry its
 * own short lock section. No masked section and no lock section here
 * grows with the ring or the backlog. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "devices/virtio/virtio_net.h"
#include "devices/virtio/virtio_blk.h"
#include "devices/virtio/virtio.h"
#include "devices/virtio/virtq.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "concurrency/corelock.h"
#include "concurrency/corelock_prims.h"
#include "memory_management/page_alloc/frame.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "time/handoff.h"
#include "time/callout.h"
#include "devices/console/console.h"
#include "lib/panic.h"
#include "lib/string.h"

static struct virtq rxq, txq;
static bool net_up, shared_irq;
static uint64_t net_pending;              /* the handoff flag */
static struct thread *net_thread;

/* Received frames waiting for a reader: the descriptors, held, and
 * their lengths, oldest first, under virtq_lock[VIRTQ_LOCK_RDQ]. */
static struct {
    uint16_t d[NET_RXQ_MAX];
    uint32_t len[NET_RXQ_MAX];
    uint64_t head, n;
} rdq;

static uint64_t net_seq;                  /* counted up under the channel's sleep-queue lock */
static struct virtio_net_stats stats;     /* each word counted by atomic adds */

static void count(uint64_t *w)
{
    (void)__atomic_fetch_add(w, 1, __ATOMIC_RELAXED);
}

static struct wchan chan(void)
{
    return (struct wchan){ (uint64_t)&net_seq, 0 };
}

/* Count the sequence word up and wake: a frame was queued or a
 * transmit buffer came back. */
static void net_wake(void)
{
    struct wchan c = chan();
    sleepq_acquire(c);
    net_seq++;
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
    poll_notify();
}

/* A held receive descriptor back to the device. */
static void rx_offer(uint64_t d)
{
    corelock_acquire(&virtq_lock[VIRTQ_LOCK_RX]);
    uint64_t kick = virtq_offer(&rxq, d, FRAME_SIZE, VIRTQ_DESC_F_WRITE);
    corelock_release(&virtq_lock[VIRTQ_LOCK_RX]);
    if (kick)
        virtio_net_notify(VIRTIO_NET_RXQ);
}

/* The stub: lower the line (the ISR status read), post, acknowledge. */
static void net_stub(struct trap_frame *f)
{
    (void)f;
    (void)virtio_net_isr_read();
    count(&stats.irqs);
    if (net_thread != THREAD_NONE)
        handoff_post(&net_pending, net_thread);
    apic_eoi();
}

/* One level line, one EOI and one pinned handoff for both devices. */
static void shared_stub(struct trap_frame *f)
{
    (void)virtio_r8(virtio_blk_pci.isr, 0);
    net_stub(f);
}

/* One used entry of the receive queue: queued for a reader, or
 * dropped and its buffer offered again. Returns whether there was
 * one. */
static bool rx_one(void)
{
    corelock_acquire(&virtq_lock[VIRTQ_LOCK_RX]);
    uint64_t d = virtq_reap(&rxq);
    uint32_t len = rxq.r_len;
    corelock_release(&virtq_lock[VIRTQ_LOCK_RX]);
    if (d == VIRTQ_NONE)
        return false;
    if (d == VIRTQ_BAD) {
        count(&stats.bad_used);
        return true;
    }
    /* The length the device says it wrote, against the header, the
     * largest frame and the buffer: no other is a frame. */
    if (len < NET_HDR + NET_FRAME_MIN || len > NET_HDR + NET_FRAME_MAX || len > FRAME_SIZE) {
        count(&stats.rx_badlen);
        rx_offer(d);
        return true;
    }
    bool queued = false;
    corelock_acquire(&virtq_lock[VIRTQ_LOCK_RDQ]);
    if (rdq.n < NET_RXQ_MAX) {
        uint64_t at = (rdq.head + rdq.n) % NET_RXQ_MAX;
        rdq.d[at] = (uint16_t)d;
        rdq.len[at] = len - NET_HDR;
        rdq.n++;
        queued = true;
    }
    corelock_release(&virtq_lock[VIRTQ_LOCK_RDQ]);
    if (queued) {
        count(&stats.rx_frames);
        net_wake();
    } else {
        count(&stats.rx_dropped);
        rx_offer(d);
    }
    return true;
}

/* One used entry of the transmit queue: its buffer free again. */
static bool tx_one(void)
{
    corelock_acquire(&virtq_lock[VIRTQ_LOCK_TX]);
    uint64_t d = virtq_reap(&txq);
    if (d < VIRTQ_N)
        virtq_free(&txq, d);
    corelock_release(&virtq_lock[VIRTQ_LOCK_TX]);
    if (d == VIRTQ_NONE)
        return false;
    if (d == VIRTQ_BAD) {
        count(&stats.bad_used);
        return true;
    }
    count(&stats.tx_done);
    net_wake();
    return true;
}

/* The thread's work: both used rings, an entry of each a turn, until
 * neither has one. An entry the device adds after the last look
 * raises the line again, and the handoff keeps that post. */
static void net_drain(void *arg)
{
    if (shared_irq)
        virtio_blk_wake(arg);
    for (;;) {
        bool r = rx_one();
        bool t = tx_one();
        if (!r && !t)
            return;
    }
}

static void net_thread_main(void *arg)
{
    (void)arg;
    handoff_loop(&net_pending, net_drain, NULL);
}

bool virtio_net_up(void)
{
    return net_up;
}

void virtio_net_mac(uint8_t mac[6])
{
    memcpy(mac, virtio_net_pci.mac, 6);
}

bool virtio_net_init(void)
{
    struct virtio_pci *v = &virtio_net_pci;
    if (!v->present)
        return false;
    if (v->irq_line == 0 || v->irq_line >= 24) {
        printk("virtio-net: interrupt line %u is no I/O APIC input: not started\n", v->irq_line);
        return false;
    }
    if (virtq_init(&rxq) != 0 || virtq_init(&txq) != 0) {
        printk("virtio-net: no frames for the queues: not started\n");
        return false;
    }
    /* Every receive buffer to the device, before it looks. */
    for (unsigned i = 0; i < VIRTQ_N; i++) {
        corelock_acquire(&virtq_lock[VIRTQ_LOCK_RX]);
        uint64_t d = virtq_alloc(&rxq);
        (void)virtq_offer(&rxq, d, FRAME_SIZE, VIRTQ_DESC_F_WRITE);
        corelock_release(&virtq_lock[VIRTQ_LOCK_RX]);
    }
    shared_irq = virtio_blk_pci.present && v->irq_line == virtio_blk_pci.irq_line;
    if (shared_irq)
        intr_register(VECTOR_NET, shared_stub);
    else
        intr_register(VECTOR_NET, net_stub);
    /* The thread pinned to this CPU and the line routed to this CPU,
     * with no preemption between: the handoff's condition. */
    uint64_t cpu = virtio_route(v, VECTOR_NET, &net_thread, "net", net_thread_main);
    if (!virtio_net_start(&rxq, &txq))
        return false;
    net_up = true;
    virtio_net_notify(VIRTIO_NET_RXQ);        /* buffers are available */
    printk("virtio-net: up, %d receive buffers offered, %d transmit buffers, irq %u level, vector %u, "
           "cpu %lu, thread %lu\n", VIRTQ_N, VIRTQ_N, v->irq_line, VECTOR_NET, cpu,
           thread_tid(net_thread));
    return true;
}

int virtio_net_send(const void *frame, uint64_t len)
{
    if (!net_up)
        return NET_NODEV;
    if (len < NET_FRAME_MIN || len > NET_FRAME_MAX)
        return NET_BADLEN;
    corelock_acquire(&virtq_lock[VIRTQ_LOCK_TX]);
    uint64_t d = virtq_alloc(&txq);
    corelock_release(&virtq_lock[VIRTQ_LOCK_TX]);
    if (d == VIRTQ_NONE) {
        count(&stats.tx_full);
        return NET_FULL;
    }
    uint8_t *buf = virtq_buf(&txq, d);        /* held: the driver's alone */
    memset(buf, 0, NET_HDR);                  /* no offload: flags 0, gso none, num_buffers 0 */
    memcpy(buf + NET_HDR, frame, len);
    corelock_acquire(&virtq_lock[VIRTQ_LOCK_TX]);
    uint64_t kick = virtq_offer(&txq, d, NET_HDR + len, 0);
    corelock_release(&virtq_lock[VIRTQ_LOCK_TX]);
    count(&stats.tx_frames);
    if (kick)
        virtio_net_notify(VIRTIO_NET_TXQ);
    return NET_OK;
}

uint64_t virtio_net_recv(void *buf, uint64_t cap)
{
    if (!net_up)
        return 0;
    corelock_acquire(&virtq_lock[VIRTQ_LOCK_RDQ]);
    if (rdq.n == 0) {
        corelock_release(&virtq_lock[VIRTQ_LOCK_RDQ]);
        return 0;
    }
    uint64_t d = rdq.d[rdq.head];
    uint64_t len = rdq.len[rdq.head];
    rdq.head = (rdq.head + 1) % NET_RXQ_MAX;
    rdq.n--;
    corelock_release(&virtq_lock[VIRTQ_LOCK_RDQ]);
    memcpy(buf, (uint8_t *)virtq_buf(&rxq, d) + NET_HDR, len < cap ? len : cap);   /* held */
    rx_offer(d);
    return len;
}

bool virtio_net_readable(void)
{
    corelock_acquire(&virtq_lock[VIRTQ_LOCK_RDQ]);
    bool r = rdq.n > 0;
    corelock_release(&virtq_lock[VIRTQ_LOCK_RDQ]);
    return r;
}

uint64_t virtio_net_seq(void)
{
    return __atomic_load_n(&net_seq, __ATOMIC_ACQUIRE);
}

uint64_t virtio_net_wait(uint64_t seq, uint64_t ticks)
{
    return sleepq_wait(chan(), &net_seq, seq, ticks, 0);
}

void virtio_net_stats_read(struct virtio_net_stats *out)
{
    const uint64_t *w = (const uint64_t *)&stats;
    uint64_t *o = (uint64_t *)out;
    for (unsigned i = 0; i < sizeof stats / sizeof(uint64_t); i++)
        o[i] = __atomic_load_n(&w[i], __ATOMIC_RELAXED);
}

/* --- The judge ------------------------------------------------------- */

/* QEMU's user network: the guest is 10.0.2.15, the gateway 10.0.2.2
 * at 52:55:0a:00:02:02 (slirp's defaults; test/boot/run.sh). */
static const uint8_t guest_ip[4] = { 10, 0, 2, 15 };
static const uint8_t gw_ip[4] = { 10, 0, 2, 2 };
static const uint8_t gw_mac[6] = { 0x52, 0x55, 0x0a, 0x00, 0x02, 0x02 };

#define ARP_LEN 42
#define NET_EXCHANGES 100
#define NET_REPLY_TICKS 100               /* a second for one reply */
#define NET_OVERFLOW 8                    /* requests past NET_RXQ_MAX in the overflow part */

static void arp_request(uint8_t f[ARP_LEN], const uint8_t mac[6])
{
    memset(f, 0xff, 6);                   /* broadcast */
    memcpy(f + 6, mac, 6);
    f[12] = 0x08; f[13] = 0x06;           /* ARP */
    f[14] = 0; f[15] = 1;                 /* Ethernet */
    f[16] = 0x08; f[17] = 0;              /* IPv4 */
    f[18] = 6; f[19] = 4;
    f[20] = 0; f[21] = 1;                 /* request */
    memcpy(f + 22, mac, 6);
    memcpy(f + 28, guest_ip, 4);
    memset(f + 32, 0, 6);
    memcpy(f + 38, gw_ip, 4);
}

/* The reply to arp_request, every byte of its 42: to us from the
 * gateway, an ARP reply, the gateway's address and ours. */
static bool arp_reply_ok(const uint8_t *f, uint64_t len, const uint8_t mac[6])
{
    uint8_t want[ARP_LEN];
    memcpy(want, mac, 6);
    memcpy(want + 6, gw_mac, 6);
    want[12] = 0x08; want[13] = 0x06;
    want[14] = 0; want[15] = 1;
    want[16] = 0x08; want[17] = 0;
    want[18] = 6; want[19] = 4;
    want[20] = 0; want[21] = 2;           /* reply */
    memcpy(want + 22, gw_mac, 6);
    memcpy(want + 28, gw_ip, 4);
    memcpy(want + 32, mac, 6);
    memcpy(want + 38, guest_ip, 4);
    if (len < ARP_LEN)
        return false;
    for (unsigned i = 0; i < ARP_LEN; i++)
        if (f[i] != want[i])
            return false;
    return true;
}

/* Wait for a frame, at most ticks; whether one is there. */
static bool wait_frame(uint64_t ticks)
{
    uint64_t t0 = __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED);
    for (;;) {
        uint64_t seq = virtio_net_seq();
        if (virtio_net_readable())
            return true;
        uint64_t now = __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED);
        if (now - t0 >= ticks)
            return false;
        (void)virtio_net_wait(seq, ticks - (now - t0));
    }
}

void virtio_net_selftest(void)
{
    uint8_t mac[6], req[ARP_LEN], frame[NET_FRAME_MAX];
    struct virtio_net_stats s0, s1;
    virtio_net_mac(mac);
    arp_request(req, mac);

    /* A hundred exchanges, one at a time: none lost. */
    uint64_t other = 0;
    for (unsigned i = 0; i < NET_EXCHANGES; i++) {
        int r = virtio_net_send(req, ARP_LEN);
        if (r != NET_OK)
            panic("virtio-net selftest: send %u refused: %d", i, r);
        for (;;) {
            if (!wait_frame(NET_REPLY_TICKS)) {
                if (i == 0) {
                    printk("virtio-net: no reply to the first ARP request in %d ticks: no network behind "
                           "the device, judge not run\n", NET_REPLY_TICKS);
                    return;
                }
                panic("virtio-net selftest: exchange %u of %d got no reply", i, NET_EXCHANGES);
            }
            uint64_t len = virtio_net_recv(frame, sizeof frame);
            if (len == 0)
                continue;
            if (frame[12] == 0x08 && frame[13] == 0x06) {
                if (!arp_reply_ok(frame, len, mac))
                    panic("virtio-net selftest: exchange %u: a wrong ARP reply of %lu bytes", i, len);
                if (i == 0)
                    printk("virtio-net: ARP reply, %lu bytes: 10.0.2.2 is at %02x:%02x:%02x:%02x:%02x:%02x\n",
                           len, frame[22], frame[23], frame[24], frame[25], frame[26], frame[27]);
                break;
            }
            other++;                      /* not ours to judge: some other frame of the network's */
        }
    }
    virtio_net_stats_read(&s0);
    printk("virtio-net: %d ARP exchanges with the gateway, none lost (%lu sent, %lu received, "
           "%lu other frames, %lu dropped)\n", NET_EXCHANGES, s0.tx_frames, s0.rx_frames, other, s0.rx_dropped);

    /* Nobody reads: NET_RXQ_MAX replies are kept, the rest dropped
     * and counted. */
    unsigned burst = NET_RXQ_MAX + NET_OVERFLOW;
    for (unsigned i = 0; i < burst; i++) {
        int r;
        while ((r = virtio_net_send(req, ARP_LEN)) == NET_FULL) {
            uint64_t seq = virtio_net_seq();
            (void)virtio_net_wait(seq, 1);
        }
        if (r != NET_OK)
            panic("virtio-net selftest: burst send %u refused: %d", i, r);
    }
    for (unsigned waited = 0; waited < 200; waited++) {       /* until every reply is in or dropped */
        virtio_net_stats_read(&s1);
        if (s1.rx_frames + s1.rx_dropped >= s0.rx_frames + s0.rx_dropped + burst)
            break;
        sleep_ticks(1);
    }
    virtio_net_stats_read(&s1);
    uint64_t kept = 0;
    while (virtio_net_recv(frame, sizeof frame) != 0)
        kept++;
    printk("virtio-net: %u requests with no reader: %lu replies kept (NET_RXQ_MAX %d), %lu dropped and "
           "counted\n", burst, kept, NET_RXQ_MAX, s1.rx_dropped - s0.rx_dropped);
    if (kept != NET_RXQ_MAX || s1.rx_dropped - s0.rx_dropped < NET_OVERFLOW)
        panic("virtio-net selftest: the overflow was not counted");
    virtio_net_stats_read(&s1);
    printk("virtio-net: %lu interrupts, %lu frames sent, %lu transmit buffers returned, %lu received, "
           "%lu dropped, %lu bad lengths, %lu bad used entries, %lu sends refused full\n",
           s1.irqs, s1.tx_frames, s1.tx_done, s1.rx_frames, s1.rx_dropped, s1.rx_badlen, s1.bad_used,
           s1.tx_full);
}
