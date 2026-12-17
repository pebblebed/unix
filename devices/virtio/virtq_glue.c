/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted: a virtqueue's making, and the loopback selftest
 * (arch/x86_64/INVARIANTS.md, "devices/virtio/";
 * devices/virtio/INVARIANTS.md, "The queue"). The queue's four
 * operations are virtq.c, emitted from virtq.lean; this file sets up
 * the state their theorems start from (virtq_thm.lean, `Start`):
 * every descriptor free and on the stack, the three areas zeroed so
 * every index is 0, each buffer a frame of its own. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "devices/virtio/virtq.h"
#include "memory_management/page_alloc/frame.h"
#include "concurrency/corelock.h"
#include "devices/console/console.h"
#include "lib/panic.h"
#include "lib/string.h"

/* The queues' locks: the network device's receive and transmit
 * queues, the block queue, the selftest's, and the lock of the network
 * device's queue of received frames (class virtq,
 * concurrency/LOCKORDER).
 * The four operations on a queue are called with its lock held and
 * nothing is taken under it. */
struct corelock virtq_lock[VIRTQ_LOCKS] = { CORELOCK_INIT, CORELOCK_INIT, CORELOCK_INIT, CORELOCK_INIT, CORELOCK_INIT };

void virtq_misuse(struct virtq *q, uint64_t d)
{
    (void)d;
    q->misuse++;
}

void *virtq_buf(struct virtq *q, uint64_t d)
{
    return frame_virt(q->bframe[d]);
}

int virtq_init(struct virtq *q)
{
    memset(q, 0, sizeof *q);
    for (unsigned i = 0; i < 3; i++) {
        q->area[i] = frame_alloc(FRAME_OWNER_VIRTIO);
        if (q->area[i] == FRAME_NONE)
            goto fail;
        memset(frame_virt(q->area[i]), 0, FRAME_SIZE);
    }
    for (unsigned d = 0; d < VIRTQ_N; d++) {
        q->bframe[d] = frame_alloc(FRAME_OWNER_VIRTIO);
        if (q->bframe[d] == FRAME_NONE)
            goto fail;
        memset(frame_virt(q->bframe[d]), 0, FRAME_SIZE);
        q->baddr[d] = frame_phys(q->bframe[d]);
        q->free[d] = (uint16_t)d;
        q->st[d] = VIRTQ_FREE;
    }
    q->desc = frame_virt(q->area[0]);
    q->avail = frame_virt(q->area[1]);
    q->used = frame_virt(q->area[2]);
    q->nfree = VIRTQ_N;
    return 0;
fail:
    for (unsigned i = 0; i < 3; i++)
        if (q->area[i] != FRAME_NONE)
            frame_free(q->area[i]);
    for (unsigned d = 0; d < VIRTQ_N; d++)
        if (q->bframe[d] != FRAME_NONE)
            frame_free(q->bframe[d]);
    memset(q, 0, sizeof *q);
    return -1;
}

/* --- The loopback selftest ------------------------------------------- */

/* A device within its contract, in C, on a private queue: it takes
 * entries only below the available index, writes a buffer only if
 * the descriptor says device-writable and at most its length, writes
 * a used entry before raising the used index, and returns each head
 * once. It returns heads out of order (the last taken first), which
 * the contract allows. */
struct loopdev {
    uint16_t taken;                       /* available entries taken */
    uint16_t used;                        /* used entries written and published */
    unsigned n;                           /* in hand */
    uint16_t head[VIRTQ_N];
};

static void loopdev_take_all(struct virtq *q, struct loopdev *dev)
{
    while (dev->taken != q->avail->idx) {
        dev->head[dev->n++] = q->avail->ring[dev->taken % VIRTQ_N];
        dev->taken++;
    }
}

/* Return what is in hand, the last taken first: a device-writable
 * buffer is filled with a pattern of its head, a readable one is
 * checked against the pattern the driver wrote. */
static void loopdev_return_all(struct virtq *q, struct loopdev *dev, uint64_t round)
{
    while (dev->n > 0) {
        uint16_t h = dev->head[--dev->n];
        struct virtq_desc *e = &q->desc[h];
        uint8_t *buf = (uint8_t *)phys_to_virt(e->addr);
        uint32_t len = 0;
        if (e->flags & VIRTQ_DESC_F_WRITE) {
            len = e->len < 64 ? e->len : 64;
            for (uint32_t i = 0; i < len; i++)
                buf[i] = (uint8_t)(h + i + round);
        } else {
            for (uint32_t i = 0; i < e->len; i++)
                if (buf[i] != (uint8_t)(h * 3 + i + round))
                    panic("virtq selftest: the device read byte %u of head %u as %x", i, h, buf[i]);
        }
        q->used->ring[dev->used % VIRTQ_N] = (struct virtq_used_elem){ h, len };
        dev->used++;
        q->used->idx = dev->used;
    }
}

void virtq_selftest(void)
{
    static struct virtq q;
    struct corelock *lock = &virtq_lock[VIRTQ_LOCK_TEST];
    struct loopdev dev = { 0 };
    if (virtq_init(&q) != 0)
        panic("virtq selftest: out of frames");
    /* Enough rounds for the 16-bit indexes to wrap: each round offers
     * every descriptor, the even ones device-writable. */
    uint64_t rounds = VIRTQ_WRAP / VIRTQ_N + 3, offered = 0, reaped = 0;
    for (uint64_t r = 0; r < rounds; r++) {
        uint64_t held[VIRTQ_N], n = 0;
        corelock_acquire(lock);
        for (;;) {
            uint64_t d = virtq_alloc(&q);
            if (d == VIRTQ_NONE)
                break;
            held[n++] = d;
        }
        corelock_release(lock);
        if (n != VIRTQ_N)
            panic("virtq selftest: round %lu took %lu descriptors, not %d", r, n, VIRTQ_N);
        for (uint64_t i = 0; i < n; i++) {
            uint64_t d = held[i];
            uint8_t *buf = virtq_buf(&q, d);
            bool wr = d % 2 == 0;
            if (!wr)
                for (unsigned k = 0; k < 40; k++)
                    buf[k] = (uint8_t)(d * 3 + k + r);
            corelock_acquire(lock);
            (void)virtq_offer(&q, d, wr ? 100 : 40, wr ? VIRTQ_DESC_F_WRITE : 0);
            corelock_release(lock);
            offered++;
            if (i % 5 == 4)
                loopdev_take_all(&q, &dev);          /* the device runs between offers */
            if (i % 11 == 10)
                loopdev_return_all(&q, &dev, r);
        }
        /* An offer of a descriptor that is not held changes nothing. */
        uint64_t before = q.misuse;
        corelock_acquire(lock);
        (void)virtq_offer(&q, held[0], 1, 0);
        virtq_free(&q, VIRTQ_N + 5);
        corelock_release(lock);
        if (q.misuse != before + 2 || q.avail->idx != (uint16_t)offered)
            panic("virtq selftest: a misuse was not refused");
        loopdev_take_all(&q, &dev);
        loopdev_return_all(&q, &dev, r);
        uint64_t seen[VIRTQ_N] = { 0 }, got = 0;
        for (;;) {
            corelock_acquire(lock);
            uint64_t d = virtq_reap(&q);
            uint32_t len = q.r_len;
            corelock_release(lock);
            if (d == VIRTQ_NONE)
                break;
            if (d == VIRTQ_BAD || d >= VIRTQ_N || seen[d]++)
                panic("virtq selftest: round %lu reaped %lu (twice, or no descriptor)", r, d);
            uint8_t *buf = virtq_buf(&q, d);
            if (d % 2 == 0) {
                if (len != 64)
                    panic("virtq selftest: head %lu came back with length %u", d, len);
                for (uint32_t k = 0; k < len; k++)
                    if (buf[k] != (uint8_t)(d + k + r))
                        panic("virtq selftest: byte %u of head %lu is %x", k, d, buf[k]);
            } else if (len != 0) {
                panic("virtq selftest: a readable buffer came back with length %u", len);
            }
            corelock_acquire(lock);
            virtq_free(&q, d);
            corelock_release(lock);
            got++;
            reaped++;
        }
        if (got != VIRTQ_N || q.nfree != VIRTQ_N)
            panic("virtq selftest: round %lu reaped %lu of %d", r, got, VIRTQ_N);
    }
    if (offered <= VIRTQ_WRAP || reaped != offered || q.misuse != 2 * rounds)
        panic("virtq selftest: %lu offered, %lu reaped, %lu misuses", offered, reaped, q.misuse);
    printk("virtq: selftest ok, %lu buffers offered and reaped through a loopback device, "
           "the indexes wrapped, %lu misuses refused\n", offered, q.misuse);
    for (unsigned i = 0; i < 3; i++)
        frame_free(q.area[i]);
    for (unsigned d = 0; d < VIRTQ_N; d++)
        frame_free(q.bframe[d]);
}
