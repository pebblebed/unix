/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted parts of a pipe beside the emitted files/pipe.c
 * (files/pipe2.lean names each by the text of its call; the axiom
 * lines are arch/x86_64/INVARIANTS.md's). A pipe is a ring of
 * PIPE_SIZE bytes in a frame and up to PIPE_RECS records of them under
 * an adaptive lock (class pipe), a second adaptive lock held across a
 * call of an end's file (the call mutex, class file), counts of open
 * read ends and write ends, a count of the ends gone, and two wait
 * channels on the sleep queue with a sequence word each
 * (files/INVARIANTS.md, "file_ops", pipe).
 *
 * pipe_wake(c, seq) is the model's one fetchAdd on the word: the word
 * counted up under the channel's sleep-queue lock, every sleeper on
 * the channel woken, and poll notified; it touches no other word of
 * the pipe. sleepq_wait (scheduler/sleepq.h) is the model's `waitBody`:
 * it returns SLEEPQ_INTR, or it returns, the word compared under the
 * sleep-queue lock, once the word may no longer be `seq`; the emitted
 * code loops back to the test whatever else it returns.
 * pipe_sigpipe() sends SIGPIPE to the caller's group, or owes it to
 * the end of the caller's call of an end's file (below), and touches
 * no word of a pipe. pipe_free(p) (pipe_alloc.c) frees the ring's frame
 * and the record: the model's exchange of `plive` to 0. A pipe with a
 * drain has it called first, on the pipe as its last closer left it:
 * no other CPU reaches the pipe then (files/pipe2_safe.lean), so the
 * drain reads head, len and the ring with no lock. */
#pragma once
#include <stdint.h>
#include "concurrency/adaptive.h"
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "memory_management/page_alloc/frame.h"
#include "proc/proc.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "syscall/syscall.h"

#define PIPE_SIZE FRAME_SIZE
#define PIPE_BUF  4096
#define PIPE_RECS 16                    /* the most records a pipe holds: the reference kernel's slots */

/* The values files/pipe2.lean reads (PSIZE, PBUF, PRECS). */
_Static_assert(PIPE_SIZE == 4096, "pipe2.lean's PSIZE");
_Static_assert(PIPE_BUF == 4096, "pipe2.lean's PBUF");
_Static_assert(PIPE_RECS == 16, "pipe2.lean's PRECS");

struct pipe {
    uint64_t ino;                   /* anonymous ends share the read file's serial */
    struct adaptive lock;           /* class pipe: the ring, the records, the counts */
    struct adaptive call;           /* class file: a read end's or a write end's file's whole
                                       call (files/vfs.c, file_read_begin), as the reference kernel's
                                       pipe mutex; a call releases it while it waits */
    struct frame *ring_frame;
    uint8_t *ring;
    uint64_t head;                  /* the oldest byte's index */
    uint64_t len;                   /* bytes held */
    uint64_t rhead;                 /* the oldest record's slot */
    uint64_t rcnt;                  /* records held, at most PIPE_RECS */
    uint64_t rlen[PIPE_RECS];       /* a record's bytes held: the records' sum is len */
    uint64_t rfill[PIPE_RECS];      /* a record's fill: all that was ever written to its page */
    uint64_t read_opens, write_opens; /* FIFO rendezvous generations */
    uint64_t readers, writers;      /* open ends */
    uint64_t closed;                /* ends gone: counted up atomically by a closer, outside the
                                       lock, when it is done with the pipe; the one that finds it
                                       1 frees (files/pipe2.lean, release; PLAN.md, p4) */
    uint64_t rseq, wseq;            /* the channels' sequence words */
    void (*drain)(struct pipe *);   /* NULL, or what pipe_free calls first: a local socket's record
                                       pipe frees the messages its ring still names (files/unix_glue.c).
                                       Written once, by the pipe's maker, before anyone else has it */
};

static inline struct wchan pipe_rchan(struct pipe *p) { return (struct wchan){ (uint64_t)p, 1 }; }
static inline struct wchan pipe_wchan(struct pipe *p) { return (struct wchan){ (uint64_t)p, 2 }; }

/* Count the channel's word up and wake everyone on it; no lock of the
 * file layer held. */
static inline void pipe_wake(struct wchan c, uint64_t *seq)
{
    sleepq_acquire(c);
    (void)__atomic_fetch_add(seq, 1, __ATOMIC_ACQ_REL);
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
    poll_notify();                      /* a poll or select on this end may now be ready */
}

/* Nobody will read: the caller's group is told. Inside a call of a
 * pipe's end file the call mutex is held (class file), under which the
 * proc lock is not taken (concurrency/LOCKORDER), so the signal is owed
 * and sent at the call's end, the mutex given back (files/pipe_alloc.c,
 * call_end); the caller's call returns EPIPE first, as it would. */
static inline void pipe_sigpipe(void)
{
    struct thread *t = thread_self();
    if (t->pipe_call != 0)
        t->sigpipe_due = 1;
    else
        proc_send(me_proc(), SIGPIPE);
}

void pipe_free(struct pipe *p);

/* The emitted operations (pipe.c). p is a pipe the caller holds an
 * end of; buf holds at least n bytes; nb is nonzero on a non-blocking
 * end. rdr is nonzero for the read end. */
uint64_t pipe_peek(struct pipe *p, void *buf, uint64_t off, uint64_t k, uint64_t want,
                   uint64_t first, uint64_t nb, uint64_t *endp);
void pipe_commit(struct pipe *p, uint64_t m);
uint64_t pipe_read(struct pipe *p, void *buf, uint64_t n, uint64_t nb);
uint64_t pipe_write(struct pipe *p, const void *buf, uint64_t n, uint64_t nb, uint64_t cm);
uint64_t pipe_write_fault(struct pipe *p, uint64_t n, uint64_t nb, uint64_t cm);
void pipe_end_release(struct pipe *p, uint64_t rdr);
uint64_t pipe_read_poll(struct pipe *p);
uint64_t pipe_write_poll(struct pipe *p);
