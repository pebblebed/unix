/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/xcall2.lean by `lake build xcall_gen`.
 * Do not edit. The Lean files hold the model and the proofs (every
 * counted mailbox runs the handler once, the wait returns after the
 * last run, a request is not read after its frame: xcall2.lean, read
 * back from xcall.lean); xcall2_irq.lean holds why the push window
 * and the wait's poll are masked, and xcall2_call.lean the bound on
 * a call.
 */
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/xcall.h"
#include "concurrency/xcall_prims.h"

void xcall_drain(void);
void xcall_poll(void);
void xcall_issue(struct xcall *r, enum xcall_op op, uint64_t arg, uint64_t arg2, uint64_t cpus);

void xcall_drain(void)
{
    struct ccb *m;
    struct xcall *cur;
    struct xcall *nxt;
    enum xcall_op o;
    uint64_t a1;
    uint64_t a2;
    m = this_ccb();
    cur = __atomic_exchange_n(&m->xcall_head, XCALL_NONE, __ATOMIC_ACQ_REL);
    while (cur != XCALL_NONE) {
        nxt = __atomic_load_n(&cur->next[ccb_index(m)], __ATOMIC_ACQUIRE);
        while (nxt == XCALL_LINK_PENDING) {
            pause();
            nxt = __atomic_load_n(&cur->next[ccb_index(m)], __ATOMIC_ACQUIRE);
        }
        o = cur->op;
        a1 = cur->arg;
        a2 = cur->arg2;
        xcall_run(o, a1, a2);
        (void)__atomic_fetch_add(&cur->done, 1, __ATOMIC_ACQ_REL);
        cur = nxt;
    }
}

void xcall_poll(void)
{
    bool was;
    struct ccb *m;
    struct xcall *cur;
    struct xcall *nxt;
    enum xcall_op o;
    uint64_t a1;
    uint64_t a2;
    m = this_ccb();
    was = intr_disable();
    cur = __atomic_exchange_n(&m->xcall_head, XCALL_NONE, __ATOMIC_ACQ_REL);
    while (cur != XCALL_NONE) {
        nxt = __atomic_load_n(&cur->next[ccb_index(m)], __ATOMIC_ACQUIRE);
        while (nxt == XCALL_LINK_PENDING) {
            pause();
            nxt = __atomic_load_n(&cur->next[ccb_index(m)], __ATOMIC_ACQUIRE);
        }
        o = cur->op;
        a1 = cur->arg;
        a2 = cur->arg2;
        xcall_run(o, a1, a2);
        (void)__atomic_fetch_add(&cur->done, 1, __ATOMIC_ACQ_REL);
        cur = nxt;
    }
    intr_set(was);
}

void xcall_issue(struct xcall *r, enum xcall_op op, uint64_t arg, uint64_t arg2, uint64_t cpus)
{
    uint64_t online;
    uint64_t inset;
    bool was;
    uint64_t k;
    uint64_t t;
    struct xcall *old;
    uint64_t d;
    preempt_disable();
    r->op = op;
    r->arg = arg;
    r->arg2 = arg2;
    __atomic_store_n(&r->done, 0, __ATOMIC_RELEASE);
    k = 0;
    online = smp_online();
    t = 0;
    while (t < online) {
        inset = xcall_member(cpus, t);
        if (t != cpu_id() && inset != 0) {
            k = k + 1;
            was = intr_disable();
            __atomic_store_n(&r->next[t], XCALL_LINK_PENDING, __ATOMIC_RELEASE);
            old = __atomic_exchange_n(&ccb_at(t)->xcall_head, r, __ATOMIC_ACQ_REL);
            __atomic_store_n(&r->next[t], old, __ATOMIC_RELEASE);
            intr_set(was);
            smp_send_xcall(ccb_at(t));
        }
        t = t + 1;
    }
    xcall_run_self(cpus, op, arg, arg2);
    d = __atomic_load_n(&r->done, __ATOMIC_ACQUIRE);
    while (d != k) {
        xcall_poll();
        pause();
        d = __atomic_load_n(&r->done, __ATOMIC_ACQUIRE);
    }
    preempt_enable();
}
