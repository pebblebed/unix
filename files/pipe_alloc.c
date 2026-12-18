/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted half of a pipe (arch/x86_64/INVARIANTS.md): its making
 * and its free, and the two file_ops tables that call the emitted
 * operations of files/pipe.c (files/pipe2.lean). pipe_create is the
 * model's `allocBody`: a record and the ring's frame, the ring empty,
 * no record (rhead and rcnt 0, by the memset), one end of each kind,
 * neither gone; the two open files are the
 * ends, each released once, which is what makes "the second closer"
 * the last (files/pipe2.lean, release). pipe_free is the model's
 * exchange of `plive` to 0: the closer whose count of `closed` makes
 * two calls it, outside the pipe's lock and after its own release
 * of it and its wake have returned, so no thread is inside a call of
 * the lock or reaches the pipe again (files/pipe2_safe.lean,
 * lock_outlives, free_alone, of both its locks). */
#include <stdbool.h>
#include <stddef.h>
#include "files/vfs.h"
#include "files/pipe.h"
#include "files/fifo.h"
#include "files/pipe_prims.h"
#include "syscall/syscall.h"
#include "devices/tty/tty.h"
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/string.h"

void pipe_free(struct pipe *p)
{
    if (p->drain != NULL)
        p->drain(p);                    /* a record pipe's unread messages (files/unix_glue.c) */
    frame_free(p->ring_frame);
    kfree(p);
}

uint64_t pipe_read_op(struct file *f, void *buf, uint64_t n)
{
    return pipe_read(f->priv, buf, n, f->flags & O_NONBLOCK);
}

/* The read end's file is read by pieces (files/vfs.c, file_read_peek and
 * file_read_commit; files/pipe2.lean, `peek` and `commit`), under the
 * call mutex its call holds (call_begin). */
uint64_t pipe_peek_op(struct file *f, void *buf, uint64_t off, uint64_t k, uint64_t want,
                        uint64_t first, uint64_t *end)
{
    return pipe_peek(f->priv, buf, off, k, want, first, f->flags & O_NONBLOCK, end);
}

void pipe_commit_op(struct file *f, uint64_t n) { pipe_commit(f->priv, n); }

/* The write end's file is written under the call mutex its call holds,
 * which pipe_write releases while it waits (`cm`); a write whose copy in
 * faulted is answered by pipe_write_fault, the same. */
uint64_t pipe_write_op(struct file *f, const void *buf, uint64_t n)
{
    return pipe_write(f->priv, buf, n, f->flags & O_NONBLOCK, 1);
}

uint64_t pipe_write_fault_op(struct file *f, uint64_t n)
{
    return pipe_write_fault(f->priv, n, f->flags & O_NONBLOCK, 1);
}

/* Both ends' calls hold the pipe's call mutex from start to end (files/
 * vfs.c, file_read_begin and file_write_begin). */
void pipe_call_begin(struct file *f)
{
    adaptive_acquire(&((struct pipe *)f->priv)->call);
    thread_self()->pipe_call = 1;
}

/* The call's end: the mutex given back, then a SIGPIPE pipe_sigpipe owed
 * inside the call sent (files/pipe_prims.h). */
void pipe_call_end(struct file *f)
{
    struct thread *t = thread_self();
    t->pipe_call = 0;
    adaptive_release(&((struct pipe *)f->priv)->call);
    if (t->sigpipe_due != 0) {
        t->sigpipe_due = 0;
        proc_send(me_proc(), SIGPIPE);
    }
}

static void read_release(struct file *f) { pipe_end_release(f->priv, 1); }
static void write_release(struct file *f) { pipe_end_release(f->priv, 0); }

uint64_t pipe_ioctl_op(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    (void)arg;
    if (req != FIONREAD)
        return ERR(ENOTTY);
    struct pipe *p = f->priv;
    adaptive_acquire(&p->lock);
    uint32_t n = (uint32_t)p->len;      /* at most PIPE_SIZE */
    adaptive_release(&p->lock);
    memcpy(buf, &n, sizeof n);
    return 0;
}

static uint64_t read_poll(struct file *f) { return pipe_read_poll(f->priv); }
static uint64_t write_poll(struct file *f) { return pipe_write_poll(f->priv); }

/* The ends' event generations (file_ops' gen; files/epoll.lean): the
 * wait word a waiter on that end compares, counted up by pipe_wake
 * at every write and every close of the other end (the read end's)
 * and every read and close of the other end (the write end's). An
 * atomic load of a word the emitted code only loads and counts up. */
static uint64_t read_gen(struct file *f)
{
    return __atomic_load_n(&((struct pipe *)f->priv)->rseq, __ATOMIC_ACQUIRE);
}

static uint64_t write_gen(struct file *f)
{
    return __atomic_load_n(&((struct pipe *)f->priv)->wseq, __ATOMIC_ACQUIRE);
}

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

static const struct file_ops pipe_read_ops = {
    .read = pipe_read_op, .write = pipe_no_write, .poll = read_poll, .release = read_release,
    .gen = read_gen, .peek = pipe_peek_op, .commit = pipe_commit_op, .call_begin = pipe_call_begin,
    .call_end = pipe_call_end, .ioctl = pipe_ioctl_op,
};
static const struct file_ops pipe_write_ops = {
    .read = pipe_no_read, .write = pipe_write_op, .poll = write_poll, .release = write_release,
    .gen = write_gen, .call_begin = pipe_call_begin, .call_end = pipe_call_end, .ioctl = pipe_ioctl_op,
    .write_fault = pipe_write_fault_op,
};

uint64_t pipe_serial(const struct file *f)
{
    if (f->ops != &pipe_read_ops && f->ops != &pipe_write_ops)
        return 0;
    const struct pipe *p = f->priv;
    return p->ino;
}

struct pipe *pipe_alloc(void)
{
    struct pipe *p = kmalloc(sizeof *p);
    if (p == NULL)
        return NULL;
    memset(p, 0, sizeof *p);
    p->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_PIPE);
    p->call = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_FILE);
    p->ring_frame = frame_alloc(FRAME_OWNER_PIPE);
    if (p->ring_frame == FRAME_NONE) {
        kfree(p);
        return NULL;
    }
    p->ring = frame_virt(p->ring_frame);
    return p;
}

uint64_t pipe_create(uint64_t flags, struct file **rd, struct file **wr)
{
    struct pipe *p = pipe_alloc();
    if (p == NULL)
        return ERR(ENOMEM);
    uint64_t nb = flags & O_NONBLOCK;
    struct file *r = file_new(&pipe_read_ops, O_RDONLY | nb | FILE_READ | FILE_STREAM, p);
    struct file *w = file_new(&pipe_write_ops, O_WRONLY | nb | FILE_WRITE | FILE_STREAM, p);
    if (r == NULL || w == NULL) {
        if (r != NULL)
            kfree(r);
        if (w != NULL)
            kfree(w);
        pipe_free(p);
        return ERR(ENOMEM);
    }
    p->ino = r->serial;
    p->readers = 1;
    p->writers = 1;
    /* The model's exchange (allocBody's last instruction): `closed` is
     * no plainly stored word, since two closers count it at once, so
     * its 0 is set by an instruction that drains this CPU's stores. */
    __atomic_store_n(&p->closed, 0, __ATOMIC_SEQ_CST);
    *rd = r;
    *wr = w;
    return 0;
}
