/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/handoff.lean by `lake build handoff_gen`. Do not
 * edit. The Lean file holds the model, the proof that the thread is
 * never blocked with a post pending and blocks only under the mask
 * with the flag clear, and the printer that produced this text.
 */
#include <stdint.h>
#include "time/handoff.h"
#include "time/handoff_prims.h"

void handoff_post(uint64_t *flag, struct thread *t)
{
  __atomic_store_n(flag, 1, __ATOMIC_RELEASE);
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
      schedule(SCHED_BLOCK);
    }
    intr_set(1);
  }
}
