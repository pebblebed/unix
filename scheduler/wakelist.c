/* Generated from scheduler/wakelist.lean by `lake build wakelist_gen`.
 * Do not edit. The Lean file holds the model, the proofs that a thread
 * is on at most one list and every push is drained exactly once, and
 * the printer that produced this text.
 */
#include <stdint.h>
#include "scheduler/wakelist.h"
#include "scheduler/wakelist_prims.h"

void wakelist_push(uint64_t t, uint64_t d);
void wakelist_drain(void);

void wakelist_push(uint64_t t, uint64_t d)
{
    uint64_t prev;
    __atomic_store_n(&thread_wake_next[t], 65, __ATOMIC_RELEASE);
    prev = __atomic_exchange_n(&wake_head[d], t, __ATOMIC_ACQ_REL);
    __atomic_store_n(&thread_wake_next[t], prev, __ATOMIC_RELEASE);
}

void wakelist_drain(void)
{
    uint64_t cur;
    uint64_t nxt;
    cur = __atomic_exchange_n(&wake_head[cpu_id()], 0, __ATOMIC_ACQ_REL);
    while (cur != 0) {
        nxt = __atomic_load_n(&thread_wake_next[cur], __ATOMIC_ACQUIRE);
        while (nxt == 65) {
            nxt = __atomic_load_n(&thread_wake_next[cur], __ATOMIC_ACQUIRE);
        }
        __atomic_store_n(&thread_state[cur], 2, __ATOMIC_RELEASE);
        cur = nxt;
    }
}
