/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted parts of an epoll beside the emitted files/epoll.c
 * (files/epoll.lean names each by the text of its call; the axiom
 * lines are arch/x86_64/INVARIANTS.md's). An epoll is an interest
 * list of EPOLL_WATCH_MAX slots in a frame under an adaptive lock
 * (class epoll) and a cursor (files/INVARIANTS.md, "file_ops",
 * epoll). A slot's words are written by atomic exchanges only.
 *
 * epoll_probe(fd, ev, &pid, &pgen): the caller's descriptor fd asked
 *   for again (files/calls.c): *pid its open file's serial, 0 when it
 *   is not open; *pgen the file's event generation (file_ops' gen; 0
 *   for a file with none), read before its poll operation; the answer
 *   the events ready among ev, EPOLLERR and EPOLLHUP. Takes the
 *   descriptor and puts it; holds no lock at its return.
 * epoll_event_put(m, d): the event (m as Linux's uint32 events, d
 *   its data) at the start of the calling thread's scratch area, the
 *   EPOLL_EVENT_LEN bytes copy_out_scratch then moves.
 * epoll_block(sq, deadline, forever): the poll wait
 *   (scheduler/pollwait.h) under the caller's deadline:
 *   SLEEPQ_TIMEOUT at or past the deadline, SLEEPQ_INTR for a signal,
 *   and otherwise a return once the poll sequence is no longer sq.
 * poll_seq and poll_notify are scheduler/pollwait.h's; to the model
 *   a load of the sequence and its count. */
#pragma once
#include <stdint.h>
#include "concurrency/adaptive.h"
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "memory_management/page_alloc/frame.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

/* The values files/epoll.lean reads (WMAX, evLen, the two
 * operations). */
_Static_assert(EPOLL_WATCH_MAX == 64, "epoll.lean's WMAX");
_Static_assert(EPOLL_EVENT_LEN == 12, "epoll.lean's evLen");
_Static_assert(EPOLL_CTL_ADD == 1 && EPOLL_CTL_MOD == 3, "epoll.lean's operations");

struct epoll_slot {                     /* every word: written by exchange under the lock */
    uint64_t used;                      /* nonzero: a registration */
    uint64_t sfd;                       /* the descriptor it is of */
    uint64_t sid;                       /* the serial of the file the descriptor named then */
    uint64_t sev;                       /* the events asked */
    uint64_t set;                       /* nonzero: edge-triggered */
    uint64_t sarm;                      /* edge-triggered and armed: report whatever the generation */
    uint64_t sdata;                     /* the caller's data */
    uint64_t sgen;                      /* the file's generation at the last report */
};
_Static_assert(sizeof(struct epoll_slot) * EPOLL_WATCH_MAX == FRAME_SIZE, "the slots are one frame");

struct epoll {
    struct adaptive lock;               /* class epoll: the slots */
    uint64_t cur;                       /* where the next scan starts: written by exchange */
    struct frame *slot_frame;
    struct epoll_slot *slot;
};

uint64_t epoll_probe(uint64_t fd, uint64_t ev, uint64_t *pid, uint64_t *pgen);
void epoll_event_put(uint64_t m, uint64_t d);
uint64_t epoll_block(uint64_t sq, uint64_t deadline, uint64_t forever);

/* The emitted operations (epoll.c). ep is an epoll whose open file
 * the caller holds a reference to. epoll_ctl_slot: op is
 * EPOLL_CTL_ADD, EPOLL_CTL_MOD or EPOLL_CTL_DEL, id the serial of the
 * file fd names, et nonzero for EPOLLET; 0, ERR(EEXIST), ERR(ENOENT)
 * or ERR(ENOSPC). epoll_wait_user: the events taken, at most max,
 * each copied to p + EPOLL_EVENT_LEN * its index, the dispatcher's
 * checked range; 0 at the deadline or with zero set; ERR(EFAULT);
 * ERR(ERESTARTNOHAND). With peek nothing is copied and no slot
 * disarmed. */
uint64_t epoll_ctl_slot(struct epoll *ep, uint64_t op, uint64_t fd, uint64_t id, uint64_t ev, uint64_t et,
                        uint64_t data);
uint64_t epoll_wait_user(struct epoll *ep, uint64_t p, uint64_t max, uint64_t zero, uint64_t peek,
                         uint64_t deadline, uint64_t forever);
