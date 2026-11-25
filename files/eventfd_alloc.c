/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted half of an eventfd (arch/x86_64/INVARIANTS.md): its
 * making and its free, the file_ops table that calls the emitted
 * operations of files/eventfd.c (files/eventfd.lean), and
 * sys_eventfd2. The record lives as long as its open file: it is
 * made here with the file, and freed by the file's release, which
 * files/vnode.c runs when the last reference is dropped; a caller
 * inside an operation holds one (files/fdg.lean), so no operation
 * runs on a freed record. The model's eventfds are there from the
 * start for that reason.
 *
 * A read hands the count back as eight bytes in host order, a write
 * takes eight; a buffer shorter than eight bytes is EINVAL, as is a
 * write of any other length (Linux 6.12's). */
#include <stdbool.h>
#include <stddef.h>
#include "files/vfs.h"
#include "files/fd.h"
#include "files/fdtab_prims.h"
#include "files/eventfd.h"
#include "files/eventfd_prims.h"
#include "syscall/syscall.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"

_Static_assert(EFD_CLOEXEC == O_CLOEXEC && EFD_NONBLOCK == O_NONBLOCK, "eventfd2's flags are open's");

static uint64_t read_op(struct file *f, void *buf, uint64_t n)
{
    if (n < sizeof(uint64_t))
        return ERR(EINVAL);
    uint64_t c = eventfd_read(f->priv, f->flags & O_NONBLOCK);
    if (c == 0)
        return ERR(EAGAIN);
    if (c == EVENTFD_INTR)
        return ERR(ERESTARTSYS);
    memcpy(buf, &c, sizeof c);
    return sizeof c;
}

static uint64_t write_op(struct file *f, const void *buf, uint64_t n)
{
    if (n != sizeof(uint64_t))
        return ERR(EINVAL);
    uint64_t v;
    memcpy(&v, buf, sizeof v);
    uint64_t r = eventfd_write(f->priv, v, f->flags & O_NONBLOCK);
    return r != 0 ? r : sizeof v;
}

static uint64_t poll_op(struct file *f) { return eventfd_poll(f->priv); }

/* The event generation (file_ops' gen): the sequence word, counted
 * up by eventfd_wake after every change of the count. */
static uint64_t gen_op(struct file *f)
{
    return __atomic_load_n(&((struct eventfd *)f->priv)->seq, __ATOMIC_ACQUIRE);
}

static void release_op(struct file *f) { kfree(f->priv); }

static const struct file_ops eventfd_ops = {
    .read = read_op, .write = write_op, .poll = poll_op, .release = release_op, .gen = gen_op,
};

uint64_t sys_eventfd2(uint64_t initval, uint64_t flags)
{
    if ((flags & ~(uint64_t)(EFD_CLOEXEC | EFD_NONBLOCK)) != 0)
        return ERR(EINVAL);             /* EFD_SEMAPHORE among them */
    struct fdtable *t = fd_table();
    if (t == NULL)
        return ERR(EPERM);
    struct eventfd *e = kmalloc(sizeof *e);
    if (e == NULL)
        return ERR(ENOMEM);
    e->count = (uint32_t)initval;       /* Linux's unsigned int */
    e->seq = 0;
    struct file *f = file_new(&eventfd_ops, O_RDWR | (flags & O_NONBLOCK) | FILE_READ | FILE_WRITE | FILE_STREAM | FILE_WHOLE, e);
    if (f == NULL) {
        kfree(e);
        return ERR(ENOMEM);
    }
    uint64_t r = fd_install(t, f, (flags & O_CLOEXEC) != 0, 0);
    if (IS_ERR(r))
        file_put(f);                    /* the last reference: release frees the record */
    return r;
}
