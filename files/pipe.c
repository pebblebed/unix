/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Pipes: the first blocking kind of open file (files/INVARIANTS.md,
 * "file_ops", pipe; PLAN.md decision 16, slice 2). A pipe is a ring
 * of PIPE_SIZE bytes in a frame, under an adaptive lock (class pipe),
 * with a count of open read ends and write ends and two wait
 * channels on the sleep queue, one for readers and one for writers,
 * each with a sequence word in the shape of proc's wait channel: the
 * waker counts it up under the sleep queue's lock before it wakes,
 * the waiter reads it under the pipe lock when it finds nothing to
 * do, drops the pipe lock and sleeps comparing it under the sleep
 * queue's lock, so a wake between the test and the sleep is seen
 * (scheduler/sleepq.h; concurrency/INVARIANTS.md, "Sleep queue").
 *
 * read fills at most n bytes with what the ring holds and returns
 * the count; with the ring empty it reports the end of the file when
 * no write end is open, EAGAIN on a non-blocking end, and otherwise
 * sleeps, interruptibly, until a writer or the last writer's close
 * wakes it. write takes all n bytes, sleeping for room as it goes,
 * so each chunk the file layer hands it (at most SYS_WRITE_MAX,
 * files/rw.lean) goes in whole; with no read end open it raises
 * SIGPIPE in the caller's group and returns EPIPE (the count so far
 * when some bytes went); on a non-blocking end EAGAIN when nothing
 * fits. A whole write of up to PIPE_BUF is therefore atomic only per
 * chunk here, where Linux keeps the whole write together: observable
 * by concurrent writers alone (syscall/ABI.md). The last end closed
 * frees the pipe; closing the last read end wakes the writers
 * (EPIPE), the last write end the readers (end of file). The pipe
 * lock is held across no sleep and no wake: the wait and the wake
 * both follow its release, so nothing is nested under it
 * (concurrency/LOCKORDER); a closer's wake is therefore made with the
 * pipe pinned (end_release). Trusted C. */
#include <stddef.h>
#include "files/vfs.h"
#include "files/pipe.h"
#include "syscall/syscall.h"
#include "proc/proc.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sleepq.h"
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/string.h"
#include "scheduler/pollwait.h"
#include "lib/panic.h"

#define PIPE_SIZE FRAME_SIZE

struct pipe {
    struct adaptive lock;           /* class pipe: the ring, the counts */
    struct frame *ring_frame;
    uint8_t *ring;
    uint64_t head;                  /* the oldest byte's index */
    uint64_t len;                   /* bytes held */
    uint64_t readers, writers;      /* open ends */
    uint64_t pins;                  /* closers between their count's decrement and their wake */
    uint64_t rseq, wseq;            /* the channels' sequence words (see above) */
};

static struct wchan rchan(struct pipe *p) { return (struct wchan){ (uint64_t)p, 1 }; }
static struct wchan wchan(struct pipe *p) { return (struct wchan){ (uint64_t)p, 2 }; }

/* Count the channel's word up and wake everyone on it; no lock of
 * the file layer held. */
static void wake_all(struct wchan c, uint64_t *seq)
{
    sleepq_acquire(c);
    (*seq)++;
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
    poll_notify();                      /* a poll or select on this end may now be ready */
}

static uint64_t pipe_read(struct file *f, void *buf, uint64_t n)
{
    struct pipe *p = f->priv;
    for (;;) {
        adaptive_acquire(&p->lock);
        if (p->len > 0) {
            uint64_t got = n < p->len ? n : p->len;
            for (uint64_t i = 0; i < got; i++)
                ((uint8_t *)buf)[i] = p->ring[(p->head + i) % PIPE_SIZE];
            p->head = (p->head + got) % PIPE_SIZE;
            p->len -= got;
            adaptive_release(&p->lock);
            wake_all(wchan(p), &p->wseq);            /* room for the writers */
            return got;
        }
        if (p->writers == 0) {
            adaptive_release(&p->lock);
            return 0;                                /* the end of the file */
        }
        if (f->flags & O_NONBLOCK) {
            adaptive_release(&p->lock);
            return ERR(EAGAIN);
        }
        uint64_t seq = p->rseq;
        adaptive_release(&p->lock);
        if (sleepq_wait(rchan(p), &p->rseq, seq, 0, 0) == SLEEPQ_INTR)
            return ERR(ERESTARTSYS);                 /* EINTR, or a restart after the handler (SA_RESTART) */
    }
}

static uint64_t pipe_write(struct file *f, const void *buf, uint64_t n)
{
    struct pipe *p = f->priv;
    uint64_t done = 0;
    while (done < n) {
        adaptive_acquire(&p->lock);
        if (p->readers == 0) {
            adaptive_release(&p->lock);
            if (done != 0)
                return done;
            proc_send(me_proc(), SIGPIPE);           /* nobody will read: the caller's group is told */
            return ERR(EPIPE);
        }
        uint64_t room = PIPE_SIZE - p->len;
        if (room > 0) {
            uint64_t k = n - done < room ? n - done : room;
            for (uint64_t i = 0; i < k; i++)
                p->ring[(p->head + p->len + i) % PIPE_SIZE] = ((const uint8_t *)buf)[done + i];
            p->len += k;
            done += k;
            adaptive_release(&p->lock);
            wake_all(rchan(p), &p->rseq);            /* bytes for the readers */
            continue;
        }
        if (f->flags & O_NONBLOCK) {
            adaptive_release(&p->lock);
            return done != 0 ? done : ERR(EAGAIN);
        }
        uint64_t seq = p->wseq;
        adaptive_release(&p->lock);
        if (sleepq_wait(wchan(p), &p->wseq, seq, 0, 0) == SLEEPQ_INTR)
            return done != 0 ? done : ERR(ERESTARTSYS);
    }
    return done;
}

/* An end closes: its count down; an end that is not the last wakes
 * the other side, so it sees the end of the file or EPIPE, and the
 * pipe is freed by whoever finds no end open and no closer still on
 * its way to that wake. The wake follows the lock's release and reads
 * the pipe (its channel's sequence word), so a closer pins the pipe
 * across it: until 2026-11-12 it did not, and with one end closing on
 * each of two CPUs the second, finding itself last, freed the pipe
 * between the first's release and its wake, which then counted up a
 * word of freed memory. */
static void end_release(struct file *f, bool reader)
{
    struct pipe *p = f->priv;
    adaptive_acquire(&p->lock);
    if (reader)
        p->readers--;
    else
        p->writers--;
    bool last = p->readers == 0 && p->writers == 0 && p->pins == 0;
    if (!last)
        p->pins++;
    adaptive_release(&p->lock);
    if (!last) {
        if (reader)
            wake_all(wchan(p), &p->wseq);
        else
            wake_all(rchan(p), &p->rseq);
        adaptive_acquire(&p->lock);
        p->pins--;
        last = p->readers == 0 && p->writers == 0 && p->pins == 0;
        adaptive_release(&p->lock);
    }
    if (last) {
        frame_free(p->ring_frame);
        kfree(p);
    }
}

static void read_release(struct file *f) { end_release(f, true); }
static void write_release(struct file *f) { end_release(f, false); }

static uint64_t pipe_no_read(struct file *f, void *buf, uint64_t n)
{
    (void)f; (void)buf; (void)n;
    return ERR(EBADF);
}

static uint64_t pipe_no_write(struct file *f, const void *buf, uint64_t n)
{
    (void)f; (void)buf; (void)n;
    return ERR(EBADF);
}

/* Readiness now: a read end with bytes, or with no writer (hang-up);
 * a write end with room, or with no reader (error). */
static uint64_t read_poll(struct file *f)
{
    struct pipe *p = f->priv;
    adaptive_acquire(&p->lock);
    uint64_t ev = (p->len > 0 ? POLLIN : 0) | (p->writers == 0 ? POLLHUP : 0);
    adaptive_release(&p->lock);
    return ev;
}

static uint64_t write_poll(struct file *f)
{
    struct pipe *p = f->priv;
    adaptive_acquire(&p->lock);
    uint64_t ev = (p->len < PIPE_SIZE ? POLLOUT : 0) | (p->readers == 0 ? POLLERR : 0);
    adaptive_release(&p->lock);
    return ev;
}

static const struct file_ops pipe_read_ops = {
    .read = pipe_read, .write = pipe_no_write, .poll = read_poll, .release = read_release,
};
static const struct file_ops pipe_write_ops = {
    .read = pipe_no_read, .write = pipe_write, .poll = write_poll, .release = write_release,
};

uint64_t pipe_create(uint64_t flags, struct file **rd, struct file **wr)
{
    struct pipe *p = kmalloc(sizeof *p);
    if (p == NULL)
        return ERR(ENOMEM);
    memset(p, 0, sizeof *p);
    p->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_PIPE);
    p->ring_frame = frame_alloc(FRAME_OWNER_PIPE);
    if (p->ring_frame == FRAME_NONE) {
        kfree(p);
        return ERR(ENOMEM);
    }
    p->ring = frame_virt(p->ring_frame);
    uint64_t nb = flags & O_NONBLOCK;
    struct file *r = file_new(&pipe_read_ops, O_RDONLY | nb | FILE_READ | FILE_STREAM, p);
    struct file *w = file_new(&pipe_write_ops, O_WRONLY | nb | FILE_WRITE | FILE_STREAM, p);
    if (r == NULL || w == NULL) {
        if (r != NULL)
            kfree(r);
        if (w != NULL)
            kfree(w);
        frame_free(p->ring_frame);
        kfree(p);
        return ERR(ENOMEM);
    }
    p->readers = 1;
    p->writers = 1;
    *rd = r;
    *wr = w;
    return 0;
}
