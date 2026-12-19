/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Major 1: null, zero, random and urandom. mem.lean supplies the
 * null and zero reads and the common write. The random devices use
 * the kernel generator after boot seeding. Trusted C. */
#include <stddef.h>
#include "files/vfs.h"
#include "files/mem.h"
#include "random/random.h"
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

/* read_chunk bounds n. FILE_STREAM skips the position lock. */
_Static_assert(SYS_WRITE_MAX <= RANDOM_REQUEST_MAX, "random read chunk");

static uint64_t random_read(struct file *f, void *buf, uint64_t n)
{
    (void)f;
    random_bytes(buf, n);
    return n;
}

static uint64_t random_ioctl(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    (void)f; (void)req; (void)arg; (void)buf;
    return ERR(EINVAL);
}

/* Linux after seeding: random reports only input. urandom has no
 * poll method, so poll returns IN | OUT and epoll_ctl fails EPERM. */
static uint64_t random_poll(struct file *f)
{
    (void)f;
    return POLLIN;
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

/* Accept writes without feeding user bytes into the generator. */
static const struct file_ops random_ops = {
    .read = random_read, .write = mem_dev_write, .lseek = mem_lseek,
    .ioctl = random_ioctl, .poll = random_poll,
};
static const struct file_ops urandom_ops = {
    .read = random_read, .write = mem_dev_write, .lseek = mem_lseek,
    .ioctl = random_ioctl,
};

/* The major's open: the minor picks the table. */
static uint64_t mem_open(struct file *f)
{
    switch (vnode_minor(f->v)) {
    case MEM_MINOR_NULL: f->ops = &null_ops; return 0;
    case MEM_MINOR_ZERO: f->ops = &zero_ops; return 0;
    case MEM_MINOR_RANDOM: f->ops = &random_ops; return 0;
    case MEM_MINOR_URANDOM: f->ops = &urandom_ops; return 0;
    default: return ERR(ENXIO);
    }
}

static const struct file_ops mem_major_ops = { .open = mem_open };

void memdev_init(void)
{
    cdev_register(MEM_MAJOR, &mem_major_ops);
}
