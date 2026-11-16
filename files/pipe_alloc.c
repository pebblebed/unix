/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted half of a pipe (arch/x86_64/INVARIANTS.md): its making
 * and its free, and the two file_ops tables that call the emitted
 * operations of files/pipe.c (files/pipe.lean). pipe_create is the
 * model's `allocBody`: a record and the ring's frame, the ring empty,
 * one end of each kind, no pin; the two open files are the ends.
 * pipe_free is the model's exchange of `plive` to 0: the last closer
 * (pipe_end_release, emitted) calls it when no end is open and no pin
 * is held, so no other CPU reaches the pipe again. */
#include <stdbool.h>
#include <stddef.h>
#include "files/vfs.h"
#include "files/pipe.h"
#include "files/pipe_prims.h"
#include "syscall/syscall.h"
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

static uint64_t read_op(struct file *f, void *buf, uint64_t n)
{
    return pipe_read(f->priv, buf, n, f->flags & O_NONBLOCK);
}

static uint64_t write_op(struct file *f, const void *buf, uint64_t n)
{
    return pipe_write(f->priv, buf, n, f->flags & O_NONBLOCK);
}

static void read_release(struct file *f) { pipe_end_release(f->priv, 1); }
static void write_release(struct file *f) { pipe_end_release(f->priv, 0); }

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
    .read = read_op, .write = pipe_no_write, .poll = read_poll, .release = read_release,
    .gen = read_gen,
};
static const struct file_ops pipe_write_ops = {
    .read = pipe_no_read, .write = write_op, .poll = write_poll, .release = write_release,
    .gen = write_gen,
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
        pipe_free(p);
        return ERR(ENOMEM);
    }
    p->readers = 1;
    p->writers = 1;
    *rd = r;
    *wr = w;
    return 0;
}
