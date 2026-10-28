/* The per-CPU run queue under its core lock: a FIFO per priority
 * level, heads and tails indexed by q * NPRIO + p, links in the thread.
 * scheduler/INVARIANTS.md "Run queue", "Conservation". Implemented by
 * runqueue.c, generated from runqueue.lean, which proves that a thread
 * is on at most one FIFO, that RUNNABLE means on a FIFO, that the pop
 * takes the oldest thread at the highest non-empty priority, and that
 * every lock section is bounded by SECTION_MAX model steps. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/corelock.h"

/* Priority levels; lower is higher priority. NPRIO in runqueue.lean,
 * and arch/x86_64/INVARIANTS.md; the generated code carries the
 * number. */
#define NPRIO 4
#define RQ_IDX(q, p) ((q) * NPRIO + (p))

/* Guard: rq_lock[q] for the heads and tails of queue q. Move to the
 * CPU control block at milestone 4. */
extern uint64_t rq_head[MAX_CPUS * NPRIO];
extern uint64_t rq_tail[MAX_CPUS * NPRIO];
/* Lock class rq, concurrency/LOCKORDER. */
extern struct corelock rq_lock[MAX_CPUS];

/* Lock held. Append t at level p of queue q. */
void runqueue_insert(uint64_t q, uint64_t t, uint64_t p);
/* Lock held. Pop the head of the lowest non-empty level of queue q,
 * or 0. */
uint64_t runqueue_take(uint64_t q);

/* Take this CPU's lock, insert t at level p, make it RUNNABLE. t is
 * WAKING (from a wake-list drain) or RUNNING on this CPU (a yield). */
void sched_enqueue(uint64_t t, uint64_t p);
/* Take queue q's lock, pop its best thread and claim it (RUNNABLE ->
 * RUNNING); 0 if empty. q is this CPU, or another's when stealing. */
uint64_t sched_pick(uint64_t q);
