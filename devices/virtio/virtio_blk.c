/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted synchronous virtio block driver. Only the head enters
 * the proved queue. See INVARIANTS.md for the two reserved tails,
 * interrupt handoff and lifetime of a timed-out DMA request. */
#include <stddef.h>
#include "devices/virtio/virtio_blk.h"
#include "devices/virtio/virtio_net.h"
#include "devices/virtio/virtio.h"
#include "devices/virtio/virtq.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "concurrency/adaptive.h"
#include "concurrency/corelock_prims.h"
#include "memory_management/page_alloc/frame.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "scheduler/sleepq.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "time/handoff.h"
#include "time/tick.h"
#include "devices/console/console.h"
#include "lib/string.h"

#define VIRTIO_BLK_F_RO       (1u << 5)
#define VIRTIO_BLK_F_BLK_SIZE (1u << 6)
#define VIRTIO_BLK_F_FLUSH    (1u << 9)
#define VIRTIO_BLK_T_IN       0
#define VIRTIO_BLK_T_OUT      1
#define VIRTIO_BLK_T_FLUSH    4
#define REQUEST_TICKS         10000

struct virtio_blk_req {
    uint32_t type, reserved;
    uint64_t sector;
};
_Static_assert(sizeof(struct virtio_blk_req) == 16, "virtio block header");

struct virtio_pci virtio_blk_pci;
static struct virtq queue;
static struct adaptive disk_lock = ADAPTIVE_INIT(ADAPTIVE_BLK);
static uint16_t head, data, status;
static bool up, failed;
static uint64_t capacity;
static uint32_t sector_size = 512;
static struct thread *worker;
static uint64_t pending, done;

bool virtio_blk_up(void) { return up; }
bool virtio_blk_readonly(void) { return virtio_blk_pci.accepted_lo & VIRTIO_BLK_F_RO; }
uint64_t virtio_blk_size(void) { return capacity; }
uint32_t virtio_blk_sector(void) { return sector_size; }

static struct wchan channel(void)
{
    return (struct wchan){ (uint64_t)&done, 0 };
}

void virtio_blk_wake(void *unused)
{
    (void)unused;
    struct wchan c = channel();
    sleepq_acquire(c);
    done++;
    (void)sleepq_wake_locked(c, 1);
    sleepq_release(c);
}

static void blk_thread(void *unused)
{
    (void)unused;
    handoff_loop(&pending, virtio_blk_wake, NULL);
}

static void blk_stub(struct trap_frame *f)
{
    (void)f;
    (void)virtio_r8(virtio_blk_pci.isr, 0);
    handoff_post(&pending, worker);
    apic_eoi();
}

void virtio_blk_probe(void)
{
    struct virtio_pci *v = &virtio_blk_pci;
    if (!virtio_pci_probe(v, VIRTIO_BLK_MODERN, 1, 0,
                          VIRTIO_BLK_F_RO | VIRTIO_BLK_F_BLK_SIZE | VIRTIO_BLK_F_FLUSH, 8))
        return;
    if (v->irq_line && v->irq_line < 24 &&
        (!(v->accepted_lo & VIRTIO_BLK_F_BLK_SIZE) || v->devcfg_len >= 24)) {
        for (unsigned i = 0; i < VIRTIO_RESET_TRIES; i++) {
            uint8_t gen = virtio_r8(v->common, VIRTIO_C_GENERATION);
            uint64_t sectors = virtio_r32(v->devcfg, 0);
            sectors |= (uint64_t)virtio_r32(v->devcfg, 4) << 32;
            if (v->accepted_lo & VIRTIO_BLK_F_BLK_SIZE)
                sector_size = virtio_r32(v->devcfg, 20);
            if (gen != virtio_r8(v->common, VIRTIO_C_GENERATION))
                continue;
            if (sectors > INT64_MAX / 512 || sector_size < 512 || sector_size > FRAME_SIZE ||
                (sector_size & (sector_size - 1)) || (sectors * 512) % sector_size)
                break;
            capacity = sectors * 512;
            return;
        }
    }
    printk("virtio-blk: invalid geometry or interrupt line\n");
    v->present = false;
}

void virtio_blk_init(void)
{
    struct virtio_pci *v = &virtio_blk_pci;
    if (!v->present || virtq_init(&queue))
        return;
    struct corelock *lock = &virtq_lock[VIRTQ_LOCK_BLK];
    corelock_acquire(lock);
    head = virtq_alloc(&queue);
    data = virtq_alloc(&queue);
    corelock_release(lock);
    corelock_acquire(lock);
    status = virtq_alloc(&queue);
    corelock_release(lock);
    queue.desc[status] = (struct virtq_desc){ queue.baddr[status], 1, VIRTQ_DESC_F_WRITE, 0 };
    if (!virtio_net_up() || v->irq_line != virtio_net_pci.irq_line) {
        intr_register(VECTOR_BLK, blk_stub);
        virtio_route(v, VECTOR_BLK, &worker, "blk", blk_thread);
    }
    up = virtio_pci_start(v, &queue, NULL);
    if (up)
        printk("virtio-blk: %lu bytes, sector %u, flush %u, irq %u\n", capacity, sector_size,
               !!(v->accepted_lo & VIRTIO_BLK_F_FLUSH), v->irq_line);
}

/* disk_lock covers the entire chain until reap, including sleeps.
 * On timeout or an invalid head, leave all DMA memory untouched. */
static bool request(uint32_t type, uint64_t offset, uint32_t len)
{
    struct corelock *lock = &virtq_lock[VIRTQ_LOCK_BLK];
    struct virtio_blk_req *req = virtq_buf(&queue, head);
    volatile uint8_t *result = virtq_buf(&queue, status);
    *req = (struct virtio_blk_req){ type, 0, offset / 512 };
    *result = 0xff;
    bool read = type == VIRTIO_BLK_T_IN;
    queue.desc[data] = (struct virtq_desc){ queue.baddr[data], len,
        VIRTQ_DESC_F_NEXT | (read ? VIRTQ_DESC_F_WRITE : 0), status };
    queue.desc[head].next = len ? data : status;
    corelock_acquire(lock);
    uint64_t kick = virtq_offer(&queue, head, sizeof *req, VIRTQ_DESC_F_NEXT);
    corelock_release(lock);
    if (kick)
        virtio_notify(&virtio_blk_pci, 0);

    uint64_t start = ticks_read();
    for (;;) {
        uint64_t seq = __atomic_load_n(&done, __ATOMIC_ACQUIRE);
        corelock_acquire(lock);
        uint64_t d = virtq_reap(&queue);
        corelock_release(lock);
        if (d == head)
            return *result == 0 && queue.r_len == (read ? len + 1 : 1);
        uint64_t elapsed = ticks_read() - start;
        if (d != VIRTQ_NONE || elapsed >= REQUEST_TICKS) {
            failed = true;
            return false;
        }
        sleepq_wait(channel(), &done, seq, REQUEST_TICKS - elapsed, SLEEPQ_UNINTERRUPTIBLE);
    }
}

bool virtio_blk_flush(void)
{
    adaptive_acquire(&disk_lock);
    bool ok = !failed && (!(virtio_blk_pci.accepted_lo & VIRTIO_BLK_F_FLUSH) ||
                           request(VIRTIO_BLK_T_FLUSH, 0, 0));
    adaptive_release(&disk_lock);
    return ok;
}

bool virtio_blk_io(uint64_t off, void *buf, uint64_t len, bool write)
{
    adaptive_acquire(&disk_lock);
    uint8_t *bounce = virtq_buf(&queue, data);
    uint8_t *p = buf;
    while (len && !failed) {
        uint32_t skip = off % sector_size;
        uint32_t n = len < FRAME_SIZE - skip ? len : FRAME_SIZE - skip;
        uint32_t span = (skip + n + sector_size - 1) & ~(sector_size - 1);
        if ((!write || span != n) && !request(VIRTIO_BLK_T_IN, off - skip, span))
            break;
        if (write) {
            memcpy(bounce + skip, p, n);
            if (!request(VIRTIO_BLK_T_OUT, off - skip, span))
                break;
        } else {
            memcpy(p, bounce + skip, n);
        }
        off += n;
        p += n;
        len -= n;
    }
    adaptive_release(&disk_lock);
    return len == 0;
}
