/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The memory devices, major 1: /dev/null (minor 3) and /dev/zero
 * (minor 5), the first file_ops (files/INVARIANTS.md, "Devices").
 * The operations over the kernel buffer are emitted from
 * files/mem.lean (mem.c, with zero_in_bounds); this file is the
 * glue: the table per minor, the open that picks it, and lseek,
 * which on these devices succeeds and says 0 as Linux's does.
 * Trusted C. */
#include <stddef.h>
#include "files/vfs.h"
#include "files/mem.h"
#include "syscall/syscall.h"
#include "memory_management/page_alloc/frame.h"
#include "vm/kstack.h"
#include "vm/space.h"
#include "concurrency/xcall.h"
#include "threads/thread.h"
#include "scheduler/sched.h"
#include "time/tick.h"
#include "lib/string.h"

static uint64_t null_read(struct file *f, void *buf, uint64_t n)
{
    (void)f;
    return mem_null_read(buf, n);
}

static uint64_t zero_read(struct file *f, void *buf, uint64_t n)
{
    (void)f;
    return mem_zero_read(buf, n);
}

static uint64_t mem_dev_write(struct file *f, const void *buf, uint64_t n)
{
    (void)f;
    return mem_write(buf, n);
}

static uint64_t mem_lseek(struct file *f, uint64_t off, uint64_t whence)
{
    (void)f; (void)off; (void)whence;
    return 0;
}

/* MEM_GETFRAMES (mem.h): the free count and a census by owner, read
 * with no lock taken; a word another CPU changes meanwhile is read
 * before or after its change. MEM_GETTOUCH: three counts, likewise;
 * MEM_GETSCHED: four. */
static uint64_t null_ioctl(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    (void)f; (void)arg;
    if (req == MEM_GETTOUCH) {
        uint64_t t[MEM_TOUCH_WORDS] = { __atomic_load_n(&space_first_writes, __ATOMIC_RELAXED),
                                        __atomic_load_n(&space_first_reads, __ATOMIC_RELAXED),
                                        __atomic_load_n(&xcall_user_flushes, __ATOMIC_RELAXED) };
        memcpy(buf, t, sizeof t);
        return 0;
    }
    if (req == MEM_GETSCHED) {
        uint64_t t[MEM_SCHED_WORDS] = { ticks_read(), sched_below_ticks(), sched_kept_ticks(),
                                       sched_worse_picks() };
        memcpy(buf, t, sizeof t);
        return 0;
    }
    if (req != MEM_GETFRAMES)
        return ERR(ENOTTY);
    uint64_t w[MEM_FRAMES_WORDS] = { __atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) };
    for (uint64_t i = 0; i < frame_count; i++) {
        uint64_t o = __atomic_load_n(&frame_table[i].owner, __ATOMIC_RELAXED);
        if (o >= 1 && o <= 15)
            w[o]++;
    }
    w[16] = __atomic_load_n(&kstack_nfree, __ATOMIC_RELAXED);
    w[17] = __atomic_load_n(&thread_cache_free, __ATOMIC_RELAXED);
    w[18] = __atomic_load_n(&thread_live, __ATOMIC_RELAXED);
    memcpy(buf, w, sizeof w);
    return 0;
}

uint64_t mem_ioctl_len(uint64_t req)
{
    return req == MEM_GETFRAMES ? MEM_FRAMES_WORDS * 8 : req == MEM_GETTOUCH ? MEM_TOUCH_WORDS * 8 :
           req == MEM_GETSCHED ? MEM_SCHED_WORDS * 8 : 0;
}

static const struct file_ops null_ops = { .read = null_read, .write = mem_dev_write, .lseek = mem_lseek,
                                          .ioctl = null_ioctl };
static const struct file_ops zero_ops = { .read = zero_read, .write = mem_dev_write, .lseek = mem_lseek };

/* The major's open: the minor picks the table. */
static uint64_t mem_open(struct file *f)
{
    switch (vnode_minor(f->v)) {
    case MEM_MINOR_NULL: f->ops = &null_ops; return 0;
    case MEM_MINOR_ZERO: f->ops = &zero_ops; return 0;
    default: return ERR(ENXIO);
    }
}

static const struct file_ops mem_major_ops = { .open = mem_open };

void memdev_init(void)
{
    cdev_register(MEM_MAJOR, &mem_major_ops);
}
