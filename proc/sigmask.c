/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/sigmask.lean by `lake build sigmask_gen`. Do
 * not edit. The Lean file holds every write of a thread's signal
 * mask, the proof that no value written has SIGKILL's bit or
 * SIGSTOP's and that it is otherwise the set asked for (put_clean,
 * put_rest), and the printer that produced this text.
 * (x) % (2 * B) - (x) % (B) is x & B. The primitives are
 * proc/sigmask_prims.h.
 */
#include <stdint.h>
#include "proc/sigmask_prims.h"

uint64_t sigmask_clean(uint64_t set);
void sigmask_set(struct thread *t, uint64_t set);
void sigmask_block(struct thread *t, uint64_t amask, uint64_t flags, uint64_t sig);
uint64_t sigmask_how(struct thread *t, uint64_t how, uint64_t set);
void sigmask_wait(struct thread *t, uint64_t set);
void sigmask_resume(struct thread *t);

uint64_t sigmask_clean(uint64_t set)
{
    uint64_t kb;
    uint64_t m;
    uint64_t sb;
    kb = (set) % (2 * SIGBIT(SIGKILL)) - (set) % (SIGBIT(SIGKILL));
    m = set - kb;
    sb = (m) % (2 * SIGBIT(SIGSTOP)) - (m) % (SIGBIT(SIGSTOP));
    m = m - sb;
    return m;
}

void sigmask_set(struct thread *t, uint64_t set)
{
    uint64_t m;
    m = sigmask_clean(set);
    sigmask_put(t, m);
}

void sigmask_block(struct thread *t, uint64_t amask, uint64_t flags, uint64_t sig)
{
    uint64_t nd;
    uint64_t add;
    uint64_t old;
    uint64_t set;
    uint64_t m;
    nd = (flags) % (2 * SA_NODEFER64) - (flags) % (SA_NODEFER64);
    if (nd == 0) {
        add = sigset_or(amask, SIGBIT(sig));
    } else {
        add = amask;
    }
    old = sigmask_get(t);
    set = sigset_or(old, add);
    m = sigmask_clean(set);
    sigmask_put(t, m);
}

uint64_t sigmask_how(struct thread *t, uint64_t how, uint64_t set)
{
    uint64_t old;
    uint64_t m;
    uint64_t r;
    r = 0;
    old = sigmask_get(t);
    if (how == SIG_BLOCK) {
        set = sigset_or(old, set);
        m = sigmask_clean(set);
        sigmask_put(t, m);
    } else {
        if (how == SIG_UNBLOCK) {
            set = sigset_minus(old, set);
            m = sigmask_clean(set);
            sigmask_put(t, m);
        } else {
            if (how == SIG_SETMASK) {
                m = sigmask_clean(set);
                sigmask_put(t, m);
            } else {
                r = ERR(EINVAL);
            }
        }
    }
    return r;
}

void sigmask_wait(struct thread *t, uint64_t set)
{
    uint64_t old;
    uint64_t m;
    old = sigmask_get(t);
    sigmask_save(t, old);
    m = sigmask_clean(set);
    sigmask_put(t, m);
}

void sigmask_resume(struct thread *t)
{
    uint64_t rs;
    uint64_t set;
    uint64_t m;
    rs = sigmask_saved_p(t);
    if (rs != 0) {
        set = sigmask_saved(t);
        m = sigmask_clean(set);
        sigmask_put(t, m);
        sigmask_unsave(t);
    }
}
