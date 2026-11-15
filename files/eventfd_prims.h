/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted parts of an eventfd beside the emitted files/eventfd.c
 * (files/eventfd.lean names each by the text of its call; the axiom
 * lines are arch/x86_64/INVARIANTS.md's). An eventfd is a count of
 * at most EFD_MAX and a sequence word its one wait channel compares
 * (files/INVARIANTS.md, "file_ops", eventfd). No lock: the count is
 * loaded and exchanged, the sequence word loaded and counted up.
 *
 * eventfd_wake(e) is the model's one fetchAdd on `seq`: the word
 * counted up under the channel's sleep-queue lock, every sleeper on
 * the channel woken, and poll notified; it touches no other word of
 * the eventfd. sleepq_wait (scheduler/sleepq.h) is the model's
 * `waitBody`: it returns SLEEPQ_INTR, or it returns, the word
 * compared under the sleep-queue lock, once the word may no longer
 * be `sq`; the emitted code loops back to its load of the count
 * whatever else it returns. */
#pragma once
#include <stdint.h>
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "syscall/syscall.h"

#define EFD_MAX      (UINT64_MAX - 1)   /* the largest count, as Linux's */
#define EVENTFD_INTR UINT64_MAX         /* eventfd_read: a signal ended the sleep; no count is this */

/* The values files/eventfd.lean reads (EMAX, efdIntr). */
_Static_assert(EFD_MAX == 18446744073709551614u, "eventfd.lean's EMAX");
_Static_assert(EVENTFD_INTR == 18446744073709551615u, "eventfd.lean's efdIntr");

struct eventfd {
    uint64_t count;                 /* atomic: loaded, and changed by compare-and-exchange alone */
    uint64_t seq;                   /* the channel's sequence word: counted up by every wake */
};

static inline struct wchan eventfd_chan(struct eventfd *e) { return (struct wchan){ (uint64_t)e, 1 }; }

/* Count the sequence word up and wake everyone on the channel. */
static inline void eventfd_wake(struct eventfd *e)
{
    struct wchan c = eventfd_chan(e);
    sleepq_acquire(c);
    (void)__atomic_fetch_add(&e->seq, 1, __ATOMIC_ACQ_REL);
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
    poll_notify();                      /* a poll, select or epoll on it may now be ready */
}

/* The emitted operations (eventfd.c). e is an eventfd whose open file
 * the caller holds a reference to; nb is nonzero on a non-blocking
 * file. eventfd_read: the count taken, never zero; 0 for a count of
 * zero on a non-blocking file; EVENTFD_INTR. eventfd_write: 0,
 * ERR(EINVAL) for v == UINT64_MAX, ERR(EAGAIN), ERR(ERESTARTSYS). */
uint64_t eventfd_read(struct eventfd *e, uint64_t nb);
uint64_t eventfd_write(struct eventfd *e, uint64_t v, uint64_t nb);
uint64_t eventfd_poll(struct eventfd *e);
