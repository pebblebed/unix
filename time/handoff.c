/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/handoff.lean by `lake build handoff_gen`. Do not
 * edit. The Lean file holds the model, the proof that the thread is
 * never blocked in its loop with a post pending, blocks only under
 * the mask with the flag clear, and is woken by a post only out of
 * that block, never out of one inside its handler; and the printer
 * that produced this text. The flag word has two bits: a post is
 * pending (1), and the thread is waiting in handoff_loop
 * (HANDOFF_WAITING), set and cleared by the thread under its mask.
 */
#include <stdint.h>
#include "time/handoff.h"
#include "time/handoff_prims.h"

#define HANDOFF_WAITING 2ul

void handoff_post(uint64_t *flag, struct thread *t)
{
  uint64_t old = __atomic_fetch_or(flag, 1, __ATOMIC_ACQ_REL);
  if (old & HANDOFF_WAITING)
    (void)sched_stub_wake(t, this_ccb());
}

void handoff_loop(uint64_t *flag, void (*handle)(void *), void *arg)
{
  uint64_t x;
  uint64_t y;
  while (1) {
    x = __atomic_exchange_n(flag, 0, __ATOMIC_ACQ_REL);
    while (x) {
      handle(arg);
      x = __atomic_exchange_n(flag, 0, __ATOMIC_ACQ_REL);
    }
    intr_disable();
    y = __atomic_load_n(flag, __ATOMIC_ACQUIRE);
    if (!y) {
      __atomic_store_n(flag, HANDOFF_WAITING, __ATOMIC_RELEASE);
      schedule(SCHED_BLOCK);
      (void)__atomic_fetch_and(flag, ~HANDOFF_WAITING, __ATOMIC_ACQ_REL);
    }
    intr_set(1);
  }
}
