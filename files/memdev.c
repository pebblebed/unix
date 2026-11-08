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

static const struct file_ops null_ops = { .read = null_read, .write = mem_dev_write, .lseek = mem_lseek };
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
