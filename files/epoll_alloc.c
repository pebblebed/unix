/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted half of an epoll (arch/x86_64/INVARIANTS.md): its
 * making and its free, its file_ops table, and sys_epoll_create1.
 * The record and its frame of slots live as long as the open file:
 * made here with it, freed by its release, which files/vnode.c runs
 * when the last reference is dropped; a caller inside an operation
 * holds one (files/fdg.lean). The model's epolls are there from the
 * start for that reason. An epoll's own poll operation is a scan
 * that takes nothing (epoll_wait_user with peek): POLLIN when a wait
 * would report. It has no generation and no read or write. */
#include <stdbool.h>
#include <stddef.h>
#include "files/vfs.h"
#include "files/fd.h"
#include "files/fdtab_prims.h"
#include "files/epoll.h"
#include "files/epoll_prims.h"
#include "syscall/syscall.h"
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/string.h"

static uint64_t poll_op(struct file *f)
{
    uint64_t n = epoll_wait_user(f->priv, 0, 1, 1, 1, 0, 0);
    return !IS_ERR(n) && n != 0 ? POLLIN : 0;
}

static void release_op(struct file *f)
{
    struct epoll *ep = f->priv;
    frame_free(ep->slot_frame);
    kfree(ep);
}

static const struct file_ops epoll_ops = {
    .poll = poll_op, .release = release_op,
};

struct epoll *epoll_of(struct file *f)
{
    return f->ops == &epoll_ops ? f->priv : NULL;
}

uint64_t sys_epoll_create1(uint64_t flags)
{
    if ((flags & ~(uint64_t)EPOLL_CLOEXEC) != 0)
        return ERR(EINVAL);
    struct fdtable *t = fd_table();
    if (t == NULL)
        return ERR(EPERM);
    struct epoll *ep = kmalloc(sizeof *ep);
    if (ep == NULL)
        return ERR(ENOMEM);
    memset(ep, 0, sizeof *ep);
    ep->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_EPOLL);
    ep->slot_frame = frame_alloc(FRAME_OWNER_EPOLL);
    if (ep->slot_frame == FRAME_NONE) {
        kfree(ep);
        return ERR(ENOMEM);
    }
    ep->slot = frame_virt(ep->slot_frame);
    memset(ep->slot, 0, FRAME_SIZE);    /* no slot in use */
    struct file *f = file_new(&epoll_ops, O_RDWR | FILE_STREAM, ep);
    if (f == NULL) {
        frame_free(ep->slot_frame);
        kfree(ep);
        return ERR(ENOMEM);
    }
    uint64_t r = fd_install(t, f, (flags & EPOLL_CLOEXEC) != 0, 0);
    if (IS_ERR(r))
        file_put(f);                    /* the last reference: release frees the record */
    return r;
}
