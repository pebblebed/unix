/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A tmpfs FIFO has a pipe for exactly the interval in which it has
 * open files (including opens waiting for a partner). The file pins
 * the vnode across open and release. fifo_lock serializes attaching,
 * detaching and the last wake. The ring lock protects the counts seen
 * by pipe.c. Neither lock is held over a wait. */
#include <stddef.h>
#include "files/vfs.h"
#include "files/tmpfs.h"
#include "files/fifo.h"
#include "files/pipe_prims.h"

static struct adaptive fifo_lock = ADAPTIVE_INIT(ADAPTIVE_FILE);

static uint64_t fifo_open(struct file *f)
{
    struct tmpfs_node *node = (struct tmpfs_node *)f->v;
    bool rd = f->flags & FILE_READ, wr = f->flags & FILE_WRITE;
    bool nb = f->flags & O_NONBLOCK;
    if (!rd && !wr)
        return ERR(EINVAL);
    adaptive_acquire(&fifo_lock);
    struct pipe *p = node->fifo;
    if (p == NULL) {
        if (wr && !rd && nb) {
            adaptive_release(&fifo_lock);
            return ERR(ENXIO);
        }
        p = pipe_alloc();
        if (p == NULL) {
            adaptive_release(&fifo_lock);
            return ERR(ENOMEM);
        }
        node->fifo = p;
    }
    adaptive_acquire(&p->lock);
    if (wr && !rd && nb && !p->readers) {
        adaptive_release(&p->lock);
        adaptive_release(&fifo_lock);
        return ERR(ENXIO);
    }
    f->priv = p;
    if (rd) {
        ++p->readers;
        ++p->read_opens;
    }
    if (wr) {
        ++p->writers;
        ++p->write_opens;
    }
    /* No HUP for a nonblocking reader until it has had a writer.
     * Streams have no offset, so keep the opening generation there. */
    f->pos = p->writers ? p->write_opens - 1 : p->write_opens;
    uint64_t seen = rd ? p->write_opens : p->read_opens;
    bool wait = !nb && !(rd ? p->writers : p->readers);
    adaptive_release(&p->lock);
    adaptive_release(&fifo_lock);
    if (rd)
        pipe_wake(pipe_wchan(p), &p->wseq);
    if (wr)
        pipe_wake(pipe_rchan(p), &p->rseq);

    /* A peer which already closed still completes the rendezvous. */
    uint64_t *seq = rd ? &p->rseq : &p->wseq;
    bool interrupted = false;
    while (wait) {
        adaptive_acquire(&p->lock);
        uint64_t sq = __atomic_load_n(seq, __ATOMIC_ACQUIRE);
        wait = seen == (rd ? p->write_opens : p->read_opens);
        adaptive_release(&p->lock);
        if (!wait)
            break;
        if (interrupted)
            return ERR(ERESTARTSYS); /* file_put rolls back the open */
        interrupted = sleepq_wait(rd ? pipe_rchan(p) : pipe_wchan(p), seq, sq, 0, 0) == SLEEPQ_INTR;
    }
    return 0;
}

static void fifo_release(struct file *f)
{
    struct pipe *p = f->priv;
    if (!p)
        return;
    adaptive_acquire(&fifo_lock);
    adaptive_acquire(&p->lock);
    bool last_r = (f->flags & FILE_READ) && --p->readers == 0;
    bool last_w = (f->flags & FILE_WRITE) && --p->writers == 0;
    bool empty = !p->readers && !p->writers;
    adaptive_release(&p->lock);
    if (empty)
        ((struct tmpfs_node *)f->v)->fifo = NULL;
    else if (last_r)
        pipe_wake(pipe_wchan(p), &p->wseq);
    else if (last_w)
        pipe_wake(pipe_rchan(p), &p->rseq);
    adaptive_release(&fifo_lock);
    if (empty)
        pipe_free(p);
}

static uint64_t fifo_poll(struct file *f)
{
    struct pipe *p = f->priv;
    uint64_t ev = 0;
    if (f->flags & FILE_READ) {
        adaptive_acquire(&p->lock);
        bool partnered = f->pos != p->write_opens;
        adaptive_release(&p->lock);
        ev = pipe_read_poll(p);
        if (!partnered)
            ev &= ~(uint64_t)POLLHUP;
    }
    if (f->flags & FILE_WRITE)
        ev |= pipe_write_poll(p);
    return ev;
}

static uint64_t fifo_gen(struct file *f)
{
    struct pipe *p = f->priv;
    return ((f->flags & FILE_READ) ? __atomic_load_n(&p->rseq, __ATOMIC_ACQUIRE) : 0) +
           ((f->flags & FILE_WRITE) ? __atomic_load_n(&p->wseq, __ATOMIC_ACQUIRE) : 0);
}

const struct file_ops fifo_ops = {
    .open = fifo_open, .release = fifo_release, .poll = fifo_poll, .gen = fifo_gen,
    .read = pipe_read_op, .peek = pipe_peek_op, .commit = pipe_commit_op,
    .write = pipe_write_op, .write_fault = pipe_write_fault_op,
    .call_begin = pipe_call_begin, .call_end = pipe_call_end, .ioctl = pipe_ioctl_op,
};
