/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A virtio split virtqueue (virtio 1.x, 2.7), the driver's side:
 * the three areas the device also reads and writes, laid out as the
 * specification has them, and the driver's own words. virtq.c is
 * emitted from devices/virtio/virtq.lean, which proves the four
 * functions below (devices/virtio/INVARIANTS.md, "The queue");
 * virtq_glue.c, trusted, makes a queue.
 *
 * A descriptor has one buffer for good. Only heads enter the rings.
 * Block chains use permanently reserved tail slots. A descriptor
 * is named by its index below VIRTQ_N and is
 * free, held by the caller, or offered to the device. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "concurrency/corelock.h"

#define VIRTQ_N       64        /* descriptors of a queue; a power of two */
#define VIRTQ_WRAP    65536     /* the modulus of a 16-bit ring index */
#define VIRTQ_NONE    65535     /* no descriptor */
#define VIRTQ_BAD     65534     /* virtq_reap: a used entry that names no offered descriptor */
#define VIRTQ_FREE    0         /* a descriptor's mark */
#define VIRTQ_HELD    1
#define VIRTQ_OFFERED 2

#define VIRTQ_DESC_F_NEXT       1
#define VIRTQ_DESC_F_WRITE      2   /* the buffer is the device's to write (receive) */
#define VIRTQ_USED_F_NO_NOTIFY  1   /* the device asks not to be notified */

/* The descriptor table (2.7.5), the available ring (2.7.6) and the
 * used ring (2.7.8), little-endian as x86 is. */
struct virtq_desc {
    uint64_t addr;              /* the buffer's physical address */
    uint32_t len;
    uint16_t flags;
    uint16_t next;              /* block chains only */
};

struct virtq_avail {
    uint16_t flags;             /* 0: the driver wants its interrupts */
    uint16_t idx;
    uint16_t ring[VIRTQ_N];
    uint16_t used_event;        /* unused: EVENT_IDX is not negotiated */
};

struct virtq_used_elem {
    uint32_t id;
    uint32_t len;
};

struct virtq_used {
    uint16_t flags;
    uint16_t idx;
    struct virtq_used_elem ring[VIRTQ_N];
    uint16_t avail_event;
};

_Static_assert(sizeof(struct virtq_desc) == 16, "virtio 1.x, 2.7.5");
_Static_assert(sizeof(struct virtq_avail) == 6 + 2 * VIRTQ_N, "virtio 1.x, 2.7.6");
_Static_assert(offsetof(struct virtq_used, ring) == 4 &&
               offsetof(struct virtq_used, avail_event) == 4 + 8 * VIRTQ_N, "virtio 1.x, 2.7.8");
_Static_assert(VIRTQ_WRAP % VIRTQ_N == 0, "the theorems' hypothesis: N divides 65536");
_Static_assert(sizeof(struct virtq_desc) * VIRTQ_N <= 4096 && sizeof(struct virtq_used) <= 4096,
               "each area fits one frame");

struct frame;

/* The queues' locks (virtq_glue.c; class virtq, concurrency/LOCKORDER):
 * the caller of the four operations on a queue holds that queue's. */
#define VIRTQ_LOCK_RX   0
#define VIRTQ_LOCK_TX   1
#define VIRTQ_LOCK_TEST 2
#define VIRTQ_LOCK_RDQ  3         /* the network device's queue of received frames */
#define VIRTQ_LOCK_BLK  4
#define VIRTQ_LOCKS     5
extern struct corelock virtq_lock[VIRTQ_LOCKS];

/* One queue. The three areas are a frame each, written and read by
 * the device; the rest is the driver's own, every access under the
 * queue's lock. */
struct virtq {
    struct virtq_desc *desc;
    struct virtq_avail *avail;
    struct virtq_used *used;
    uint64_t baddr[VIRTQ_N];    /* buffer d's physical address: a frame of its own */
    uint8_t st[VIRTQ_N];        /* VIRTQ_FREE, VIRTQ_HELD or VIRTQ_OFFERED */
    uint16_t free[VIRTQ_N];     /* the free descriptors, a stack of nfree */
    uint64_t nfree;
    uint16_t a_sh;              /* the available index as last written */
    uint16_t l_used;            /* the used index reaped up to */
    uint32_t r_len;             /* the length of the last reaped buffer */
    uint64_t misuse;            /* virtq_offer or virtq_free of a descriptor not held */
    struct frame *area[3];      /* the areas' frames, and the buffers' */
    struct frame *bframe[VIRTQ_N];
};

/* Emitted (virtq.c). The caller holds the queue's lock.
 * virtq_alloc: a free descriptor, now held, or VIRTQ_NONE.
 * virtq_free: a held descriptor back to the free ones.
 * virtq_offer: a held descriptor to the device, its buffer's first
 *   len bytes, flags fl, including WRITE for a device-writable buffer;
 *   returns 1 if the device wants a notification, else 0.
 * virtq_reap: the next used entry's descriptor, now held, the
 *   length the device gave in q->r_len; VIRTQ_NONE if there is none;
 *   VIRTQ_BAD if the entry names no offered descriptor (it is passed
 *   over).
 * virtq_offer and virtq_free of a descriptor that is not below
 * VIRTQ_N and held change nothing and call virtq_misuse. */
uint64_t virtq_alloc(struct virtq *q);
void virtq_free(struct virtq *q, uint64_t d);
uint64_t virtq_offer(struct virtq *q, uint64_t d, uint64_t len, uint64_t fl);
uint64_t virtq_reap(struct virtq *q);

/* Trusted (virtq_glue.c). */
void virtq_misuse(struct virtq *q, uint64_t d);     /* counts; never called by a correct caller */
/* A queue made: three zeroed frames for the areas and VIRTQ_N for the
 * buffers (FRAME_OWNER_VIRTIO), every descriptor free. Thread
 * context. Returns 0, or -1 with nothing held if frames ran out. */
int virtq_init(struct virtq *q);
/* The buffer of descriptor d, in the kernel's map. */
void *virtq_buf(struct virtq *q, uint64_t d);
/* The loopback selftest (boot): a device within its contract played
 * in C on a private queue. Panics on a failure; prints a line. */
void virtq_selftest(void);
