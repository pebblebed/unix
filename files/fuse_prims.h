/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted parts of a FUSE connection beside the emitted
 * files/fuse.c (files/fuse.lean names each by the text of its call;
 * the axiom lines are arch/x86_64/INVARIANTS.md's).
 *
 * A connection is FUSE_REQ_MAX request slots. The emitted code owns a
 * slot's word, `state[i]`, and the connection's other words (mounted,
 * abort, ctr, rseq, seq[i]): each is loaded, exchanged,
 * compared-and-swapped or counted, never stored plainly. This file
 * owns a slot's fields, `slot[i]`, plain memory: the emitted code
 * calls the four functions that touch them only in a phase that gives
 * the calling CPU the slot (fuse_inv.lean, `Hold`; fuse_step.lean,
 * `own_excl`), and enters and leaves each such phase by a locked
 * instruction, which under x86-TSO drains the stores made here before
 * the next owner can read them. That argument is not a theorem: the
 * fields are not in the model.
 *
 * fuse_wake_readers(c), fuse_wake_slot(c, i) are the model's fetchAdd
 * on `rseq` and on `seq[i]`: the word counted up under its channel's
 * sleep-queue lock and every sleeper on the channel woken (the
 * readers' also notifies poll). fuse_wait_readers is sleepq_wait, the
 * model's `waitBody`: SLEEPQ_INTR, or back once the word may no
 * longer be `sq`, compared under the sleep-queue lock.
 * fuse_wait_slot is the sender's: a signal the thread catches must
 * not end its wait and a fatal one must, at once. sleepq_wait's plain
 * form returns SLEEPQ_INTR for any pending signal and is free of lost
 * wakeups against a kick (scheduler/sleepq.h); its uninterruptible
 * form ignores them and can miss a kick that arrives before it is
 * queued. So: the plain form first; if it answers SLEEPQ_INTR, the
 * uninterruptible form for at most FUSE_SIG_TICKS, and back to the
 * emitted loop, which asks fuse_fatal() and waits again. A thread
 * with a caught signal pending therefore looks at its request once
 * every FUSE_SIG_TICKS until it returns to user mode, and a dying
 * thread leaves within FUSE_SIG_TICKS of its kick. Final mapped
 * writeback after leaving the group has only the timed wait and
 * checks its deadline in fuse_fatal. The emitted code
 * asks of both waits only what `waitBody` says. */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/fuse.h"
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "syscall/syscall.h"

#define FUSE_REQ_MAX   64               /* the slots of a connection: its requests in flight */
#define FUSE_UNIQ_STEP 1024             /* a ticket's unit in a word: 16 phases of FUSE_REQ_MAX */
#define FUSE_FILL   (1 * FUSE_REQ_MAX)  /* the phases (files/fuse.lean) */
#define FUSE_PEND   (2 * FUSE_REQ_MAX)
#define FUSE_PENDN  (3 * FUSE_REQ_MAX)
#define FUSE_READ   (4 * FUSE_REQ_MAX)
#define FUSE_READN  (5 * FUSE_REQ_MAX)
#define FUSE_SENT   (6 * FUSE_REQ_MAX)
#define FUSE_ANSW   (7 * FUSE_REQ_MAX)
#define FUSE_DONE   (8 * FUSE_REQ_MAX)
#define FUSE_DONEA  (9 * FUSE_REQ_MAX)
#define FUSE_TO_READ       (FUSE_READ - FUSE_PEND)
#define FUSE_PEND_TO_SENT  (FUSE_SENT - FUSE_PEND)
#define FUSE_PEND_TO_DONEA (FUSE_DONEA - FUSE_PEND)
#define FUSE_SENT_TO_DONEA (FUSE_DONEA - FUSE_SENT)
#define FUSE_SIG_TICKS 1                /* see above */

/* The values files/fuse.lean reads. */
_Static_assert(FUSE_REQ_MAX == 64 && FUSE_UNIQ_STEP == 1024, "fuse.lean's RM, K");
_Static_assert(FUSE_FILL == 64 && FUSE_PEND == 128 && FUSE_PENDN == 192 && FUSE_SENT == 384 &&
               FUSE_ANSW == 448 && FUSE_DONE == 512 && FUSE_DONEA == 576, "fuse.lean's phases");
_Static_assert(FUSE_TO_READ == 128 && FUSE_READN - FUSE_PENDN == 128 && FUSE_PEND_TO_SENT == 256 &&
               FUSE_PEND_TO_DONEA == 448 && FUSE_SENT_TO_DONEA == 192, "fuse.lean's moves");
_Static_assert(SLEEPQ_WOKEN == 1 && SLEEPQ_INTR == 3, "fuse.lean's sqWOKEN, sqINTR");
_Static_assert(POLLIN == 1 && POLLOUT == 4 && POLLERR == 8, "fuse.lean's poll events");
_Static_assert(ERR(EPERM) == 18446744073709551615u && ERR(ENOENT) == 18446744073709551614u &&
               ERR(EINTR) == 18446744073709551612u && ERR(ENODEV) == 18446744073709551597u &&
               ERR(ENOTCONN) == 18446744073709551509u && ERR(ERESTARTSYS) == 18446744073709551104u,
               "fuse.lean's errors");

/* The protocol's two headers (Linux's include/uapi/linux/fuse.h). */
struct fuse_in_header {
    uint32_t len;
    uint32_t opcode;
    uint64_t unique;
    uint64_t nodeid;
    uint32_t uid;
    uint32_t gid;
    uint32_t pid;
    uint16_t total_extlen;
    uint16_t padding;
};
struct fuse_out_header {
    uint32_t len;
    int32_t error;
    uint64_t unique;
};
_Static_assert(sizeof(struct fuse_in_header) == 40 && sizeof(struct fuse_out_header) == 16, "the ABI's");

/* A slot's fields: the request as its sender gave it, and its
 * answer. Written by fuse_slot_fill (the sender, FILL), read by
 * fuse_slot_out (the reader, READ or READN), answered by
 * fuse_slot_in (the writer, ANSW), collected by fuse_slot_result
 * (the sender, DONE). fuse_slot_out also sets a waiting sender's
 * fuse_req.taken, in READ, where that sender cannot have returned. */
struct fuse_slot {
    uint64_t unique;
    uint64_t nodeid;
    uint32_t opcode;
    uint32_t pid;
    const void *arg;                    /* the sender's, or `keep` for a request with no reply */
    uint64_t arglen;
    void *reply;
    uint64_t cap;
    uint64_t effective;
    uint32_t rlen;                      /* bounded by the wire length */
    uint32_t err;                       /* the answer's errno, 0 for none */
    union {
        uint8_t keep[FUSE_NOREPLY_MAX];
        struct {
            struct fuse_payload payload;    /* only a waiting sender can lend frames */
            uint32_t *taken;                /* and only one is told its request was read */
        };
    };
};

#define FUSE_SLOT_BLK 16
_Static_assert(sizeof(struct fuse_slot) == 128 && FUSE_REQ_MAX % FUSE_SLOT_BLK == 0, "a block is 2048 bytes");

struct fuse_conn {
    uint64_t max_write;                 /* daemon read requirement after INIT */
    uint64_t devices;                   /* bound /dev/fuse open files, counted separately from refs */
    uint64_t test_page;                 /* one-page record limit during the boot ioctl only */
    uint64_t mounted;                   /* 0, then 1 for good */
    uint64_t abort;                     /* 0, then 1 for good */
    uint64_t ctr;                       /* the tickets drawn */
    uint64_t rseq;                      /* the readers' wait word */
    uint64_t refs;                      /* the open file's, the mount's, a caller's; RMW; freed at zero */
    uint64_t state[FUSE_REQ_MAX];
    uint64_t seq[FUSE_REQ_MAX];         /* slot i's sender's wait word */
    struct fuse_slot *blk[FUSE_REQ_MAX / FUSE_SLOT_BLK];    /* the slots' fields, FUSE_SLOT_BLK to a
                                                               block: each block and this record are
                                                               one kmalloc object (KMALLOC_MAX) */
};

static inline struct fuse_slot *fuse_slot_at(struct fuse_conn *c, uint64_t i)
{
    return &c->blk[i / FUSE_SLOT_BLK][i % FUSE_SLOT_BLK];
}

static inline struct wchan fuse_chan_readers(struct fuse_conn *c) { return (struct wchan){ (uint64_t)c, 1 }; }
static inline struct wchan fuse_chan_slot(struct fuse_conn *c, uint64_t i)
{
    return (struct wchan){ (uint64_t)c, 2 + i };
}

static inline void fuse_wake_readers(struct fuse_conn *c)
{
    struct wchan w = fuse_chan_readers(c);
    sleepq_acquire(w);
    (void)__atomic_fetch_add(&c->rseq, 1, __ATOMIC_ACQ_REL);
    (void)sleepq_wake_locked(w, ~UINT64_C(0));
    sleepq_release(w);
    poll_notify();                      /* a poll, select or epoll on the descriptor may now be ready */
}

static inline void fuse_wake_slot(struct fuse_conn *c, uint64_t i)
{
    struct wchan w = fuse_chan_slot(c, i);
    sleepq_acquire(w);
    (void)__atomic_fetch_add(&c->seq[i], 1, __ATOMIC_ACQ_REL);
    (void)sleepq_wake_locked(w, ~UINT64_C(0));
    sleepq_release(w);
}

static inline uint64_t fuse_wait_readers(struct fuse_conn *c, uint64_t sq)
{
    return sleepq_wait(fuse_chan_readers(c), &c->rseq, sq, 0, 0);
}

bool fuse_exit_write(void);

static inline void fuse_wait_slot(struct fuse_conn *c, uint64_t i, uint64_t sq)
{
    if (fuse_exit_write() ||
        sleepq_wait(fuse_chan_slot(c, i), &c->seq[i], sq, 0, 0) == SLEEPQ_INTR)
        (void)sleepq_wait(fuse_chan_slot(c, i), &c->seq[i], sq, FUSE_SIG_TICKS, SLEEPQ_UNINTERRUPTIBLE);
}

/* Whether the calling thread is dying: its group has a fatal signal,
 * is exiting, or is being replaced by an exec (proc/signal.c's
 * `leaving`); any of these has kicked the thread out of its wait
 * (proc/proc.c, kick_threads). Also true during the last thread's
 * drops after it left the group except during bounded writeback.
 * Never for a kernel thread, but the one
 * the boot's selftest names. */
uint64_t fuse_fatal(void);
/* A tick's sleep: every slot of the connection is taken. */
void fuse_pause(void);

/* Slot i's fields (fuse_glue.c); the phases above. fuse_slot_out
 * copies the header and inline argument and pins any WRITE pages
 * for the caller. fuse_slot_in takes a reply, buf[0..len), its header
 * checked by the caller: the request's answer recorded, the reply's
 * bytes copied to the sender's buffer; its return is the write's
 * (len, or ERR(EINVAL) for a body with an error or longer than the
 * sender's buffer, the request then answered EIO). */
void fuse_slot_fill(struct fuse_conn *c, uint64_t i, uint64_t uq, struct fuse_req *q);
void fuse_slot_out(struct fuse_conn *c, uint64_t i);
uint64_t fuse_slot_in(struct fuse_conn *c, uint64_t i, const void *buf, uint64_t len);
uint64_t fuse_slot_result(struct fuse_conn *c, uint64_t i, struct fuse_req *q);

/* The emitted operations (fuse.c). fuse_send: the request sent, nr
 * nonzero for one that expects no reply; fuse.h's fuse_request and
 * fuse_request_noreply are it behind their checks. fuse_take(c, nb):
 * 1, a request in the caller's stage; 0, none queued and nb nonzero;
 * ERR(ERESTARTSYS); ERR(EPERM) before the mount; ERR(ENODEV) once
 * aborted. fuse_reply(c, uq, buf, len): fuse_slot_in's answer for
 * the request uq names while it is with the daemon, ERR(ENOENT) for
 * any other id, ERR(EPERM) before the mount. fuse_poll: POLLERR
 * before the mount and after the abort, else POLLOUT, with POLLIN
 * when a request is queued. */
uint64_t fuse_send(struct fuse_conn *c, struct fuse_req *q, uint64_t nr);
uint64_t fuse_take(struct fuse_conn *c, uint64_t nb);
uint64_t fuse_reply(struct fuse_conn *c, uint64_t uq, const void *buf, uint64_t len);
uint64_t fuse_poll(struct fuse_conn *c);
