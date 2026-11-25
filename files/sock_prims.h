/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted parts of a socket table beside the emitted files/sock.c
 * (files/sock.lean names each by the text of its call; the axiom
 * lines are arch/x86_64/INVARIANTS.md's). A table is what one open of
 * /dev/netsock makes (files/sock_glue.c): NETSOCK_SOCK_MAX slots, a
 * slot five words. The emitted code owns every word here: each is
 * loaded, exchanged, compared-and-swapped or counted, never stored
 * plainly.
 *
 * sock_wake(n, i) is the model's one fetchAdd on `wseq[i]`: the word
 * counted up under the channel's sleep-queue lock, every sleeper on
 * the channel woken, and poll notified; it touches no other word.
 * sleepq_wait (scheduler/sleepq.h) is the model's `waitBody`: it
 * returns SLEEPQ_INTR, or it returns, the word compared under the
 * sleep-queue lock, once the word may no longer be `sq`. */
#pragma once
#include <stdint.h>
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "syscall/syscall.h"

#define NETSOCK_SOCK_MAX 1024           /* the slots of a table: the sockets of a connection at one
                                           time; an id's modulus */
#define SOCK_SEQ_STEP    65536          /* a sequence number's unit in a readiness word; the mask
                                           is below it */
#define SOCK_CLAIM       1              /* st: a creator is making a socket in the slot */
#define SOCK_DEAD        ((UINT64_C(1) << 63) + 29)
                                        /* the word of a socket whose connection has ended: above
                                           every word a notification writes; its mask is
                                           POLLIN | POLLOUT | POLLERR | POLLHUP */
#define SOCK_SEQ_MAX     ((UINT64_C(1) << 47) - 1)      /* NETSOCK_SEQ_MAX (files/netsock.h) */

/* The values files/sock.lean reads (SM, KW, SQB, DEADV). */
_Static_assert(NETSOCK_SOCK_MAX == 1024 && SOCK_SEQ_STEP == 65536 && SOCK_CLAIM == 1, "sock.lean's SM, KW");
_Static_assert(SOCK_DEAD == 9223372036854775837u && SOCK_SEQ_MAX + 1 == 140737488355328u, "sock.lean's DEADV, SQB");
_Static_assert(SOCK_DEAD % SOCK_SEQ_STEP == (POLLIN | POLLOUT | POLLERR | POLLHUP), "a dead word's mask");
_Static_assert(SLEEPQ_WOKEN == 1 && SLEEPQ_INTR == 3, "sock.lean's sqWOKEN, sqINTR");
_Static_assert(ERR(ENOENT) == 18446744073709551614u && ERR(ERESTARTSYS) == 18446744073709551104u,
               "sock.lean's errors");

struct sock_slot {
    uint64_t st;                        /* 0 free, SOCK_CLAIM, or the socket's id */
    uint64_t word;                      /* the readiness: seq * SOCK_SEQ_STEP + mask, or SOCK_DEAD */
    uint64_t wseq;                      /* the channel's wait word, the file's event generation */
    uint64_t pin;                       /* notifications that entered the slot */
    uint64_t pout;                      /* and left it */
};

#define SOCK_SLOT_BLK 32                /* slots to a block: one kmalloc object (KMALLOC_MAX) */
struct fuse_conn;
struct netsock {
    uint64_t down;                      /* 0, then 1 for good: the connection has ended */
    uint64_t refs;                      /* the daemon's open file, every socket file, a caller; RMW */
    uint64_t ready;                     /* 0, then 1 once NOTIFY_INIT was taken (sock_glue.c) */
    uint64_t owner;                     /* the pid that opened /dev/netsock */
    struct fuse_conn *conn;             /* the connection, one reference */
    struct sock_slot *blk[NETSOCK_SOCK_MAX / SOCK_SLOT_BLK];
    uint64_t minor;                     /* the daemon's minor version, from NOTIFY_INIT (sock_glue.c) */
};
_Static_assert(NETSOCK_SOCK_MAX % SOCK_SLOT_BLK == 0, "whole blocks");

extern uint64_t netsock_ctr;            /* the tickets drawn, every table's (sock_glue.c) */

static inline struct sock_slot *sock_slot(struct netsock *n, uint64_t i)
{
    return &n->blk[i / SOCK_SLOT_BLK][i % SOCK_SLOT_BLK];
}

static inline struct wchan sock_chan(struct netsock *n, uint64_t i)
{
    return (struct wchan){ (uint64_t)n, 1 + i };
}
static inline uint64_t *sock_wseq(struct netsock *n, uint64_t i) { return &sock_slot(n, i)->wseq; }

/* Count the wait word up and wake everyone on the channel. */
static inline void sock_wake(struct netsock *n, uint64_t i)
{
    struct wchan c = sock_chan(n, i);
    sleepq_acquire(c);
    (void)__atomic_fetch_add(sock_wseq(n, i), 1, __ATOMIC_ACQ_REL);
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
    poll_notify();                      /* a poll, select or epoll on the socket may now be ready */
}

/* The emitted operations (sock.c). sock_alloc: a new socket's id
 * (never 0, at least NETSOCK_SOCK_MAX, its slot `id %
 * NETSOCK_SOCK_MAX`), its word 0, or dead on a table that is down;
 * 0 with no slot to be had. sock_free: by the one holder of the id,
 * once. sock_notify: the caller has checked 1 <= sq <= SOCK_SEQ_MAX
 * and m < SOCK_SEQ_STEP; 1, or ERR(ENOENT). sock_abort: idempotent.
 * sock_wait: 0 once slot i's word is not w0, or ERR(ERESTARTSYS). */
uint64_t sock_alloc(struct netsock *n);
void sock_free(struct netsock *n, uint64_t id);
uint64_t sock_notify(struct netsock *n, uint64_t id, uint64_t sq, uint64_t m);
void sock_abort(struct netsock *n);
uint64_t sock_wait(struct netsock *n, uint64_t i, uint64_t w0);
