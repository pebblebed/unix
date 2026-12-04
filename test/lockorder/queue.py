# Copyright 2026 Pebblebed Management Company, LLC.
"""Exercise the returning queue paths counted by scheduler/whole4_checked.lean."""
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile


root = Path(__file__).resolve().parents[2]
checker = (root / "concurrency/lockorder.c").read_text()
prims = (root / "concurrency/corelock_prims.h").read_text()
core = (root / "concurrency/corelock.c").read_text()
ccb = (root / "scheduler/ccb.h").read_text()


def function(source, signature):
    start = source.index(signature + "\n{")
    return source[start:source.index("\n}", start) + 2]


def instrument(source, original, replacement):
    assert source.count(original) == 1, f"review counter at {original}"
    return source.replace(original, replacement)


def queue_prefix(signature, next_path):
    # Other core classes have a different admission cost. Fail if this
    # test of a queue lock ever takes one of their paths.
    body = function(checker, signature)
    return body[:body.index(next_path)] + "    abort();\n}"


defs = [re.search(r"(?m)^#define MAX_CPUS \d+.*$", ccb)[0],
        re.search(r"(?m)^#define CORE_DEPTH \d+$", checker)[0],
        re.search(r"(?m)^#define RQ_UNDER \d+$", checker)[0],
        re.search(r"(?m)^#define RQ_UNDER_LENT \d+$", checker)[0]]
setup = r"""
#include <assert.h>
#include <setjmp.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define NSLEEPQ 1
/* A panic aborts, but where the exercise expects one (catcher set). */
static jmp_buf *catcher;
static _Noreturn void panicked(void) { if (catcher != NULL) longjmp(*catcher, 1); abort(); }
#define panic(...) panicked()
#define SCHED_YIELD 1
struct corelock { uint64_t next, owner; };
struct ccb { struct corelock rq_lock, pin_lock; uint64_t preempt_count, need_resched, lender; };
static struct ccb ccb[MAX_CPUS];
static struct corelock sleepq_lock[NSLEEPQ + 1];
static unsigned me, tests, checks, looks, leaf_calls, probes, moves, masks, restores, schedules;
static bool enabled;
static uint64_t cpu_id(void) { return me; }
static bool intr_disable(void) { bool was = enabled; masks++; enabled = false; return was; }
static void intr_set(bool was) { assert(!enabled); restores++; enabled = was; }
static void schedule(unsigned why) { assert(why == SCHED_YIELD && !enabled); schedules++; }
static void pause(void) { abort(); }
"""
lookup = queue_prefix("static uint64_t core_class(struct corelock *l, void *caller)", "    if (l >= &sleepq_lock[0]")
for field in ["rq_lock", "pin_lock"]:
    expression = f"off == offsetof(struct ccb, {field})"
    lookup = instrument(lookup, expression, f"(tests++, {expression})")
mixed = queue_prefix("static void mixed_check(uint64_t c, void *caller)", "    struct thread *t")
check = function(checker, "static void core_check(struct core_held *h, struct corelock *l, uint64_t c, void *caller,\n"
                 "                       bool unmasked)")
check = instrument(check, "uint64_t d = h->cls[i]", "checks++; assert(!enabled); uint64_t d = h->cls[i]")
check = instrument(check, "lent = h->cls[k] == CORE_SLEEPQ;", "looks++, lent = h->cls[k] == CORE_SLEEPQ;")
leaf = function(checker, "static bool core_leaf(uint64_t c)")
leaf = instrument(leaf, "return core_key", "leaf_calls++; return core_key")
drop = function(checker, "static void core_drop(struct corelock *l, void *caller)")
drop = instrument(drop, "h->lock[i - 1] != l", "(probes++, h->lock[i - 1] != l)")
drop = instrument(drop, "h->cls[i - 1] = h->cls[i];", "h->cls[i - 1] = h->cls[i]; moves++;")

# Check the split at the actual atomic instructions. Neither the admission
# masks nor the post-release preemption restore belong to a peer's tenure.
acquire = function(core, "void corelock_acquire(struct corelock *l)")
acquire = instrument(acquire, "    t = __atomic_fetch_add", """    assert(masks == 3 && restores == 3);
    assert(ccb[me].preempt_count == core_held[me].n + 2 && schedules == 0);
    t = __atomic_fetch_add""")
release = function(core, "void corelock_release(struct corelock *l)")
release = instrument(release, "    (void)__atomic_fetch_add", """    assert(masks == 6 && restores == 6);
    assert(ccb[me].preempt_count == core_held[me].n + 1 && schedules == 0);
    (void)__atomic_fetch_add""")

parts = [*defs, setup, checker[checker.index("enum layer {"):checker.index("/* The bitmask of adaptive classes")],
         checker[checker.index("enum core_class {"):checker.index("static const char *const core_name")],
         checker[checker.index("#define CORE_KEY_KVAREGION"):checker.index("/* The adaptive classes whose being held")],
         leaf, lookup, checker[checker.index("struct core_held {"):checker.index("/* The first core lock")],
         mixed, check, function(prims, "static inline void preempt_disable(void)"),
         function(prims, "static inline void preempt_enable(void)"),
         acquire.replace("void corelock_acquire", "void __real_corelock_acquire"),
         release.replace("void corelock_release", "void __real_corelock_release"),
         function(core, "void corelock_serve(struct corelock *l)").replace(
             "void corelock_serve", "void __real_corelock_serve"),
         function(checker, "void __wrap_corelock_acquire(struct corelock *l)"), drop,
         function(checker, "void __wrap_corelock_release(struct corelock *l)"),
         function(checker, "void __wrap_corelock_serve(struct corelock *l)")]

exercise = r"""
int main(void) {
    struct corelock older[CORE_DEPTH] = {0};
    unsigned cases = 0, serves = 0, refused = 0;
    for (unsigned slot = 0; slot < MAX_CPUS; slot++)
    for (unsigned pin = 0; pin <= 1; pin++)
    for (unsigned depth = 0; depth < CORE_DEPTH; depth++)
    for (unsigned was = 0; was <= 1; was++) {
        if (depth > RQ_UNDER) {
            /* Over more than RQ_UNDER held the acquire panics, and
             * before its order check makes a trip. */
            me = (slot + 1) % MAX_CPUS;
            core_held[me].n = depth;
            /* Not all sleep-queue locks: no lender's (below). */
            for (unsigned i = 0; i < depth; i++)
                core_held[me].cls[i] = i % 2 ? CORE_SLEEPQ : CORE_CALLOUT;
            enabled = was;
            checks = 0;
            jmp_buf here;
            catcher = &here;
            if (setjmp(here) == 0) {
                __wrap_corelock_acquire(pin ? &ccb[slot].pin_lock : &ccb[slot].rq_lock);
                assert(!"a run-queue lock taken over more than RQ_UNDER");
            }
            catcher = NULL;
            assert(checks == 0);
            core_held[me].n = 0;
            refused++;
            continue;
        }
        me = (slot + 1) % MAX_CPUS;
        struct corelock *lock = pin ? &ccb[slot].pin_lock : &ccb[slot].rq_lock;
        struct core_held *h = &core_held[me];
        h->n = depth;
        for (unsigned i = 0; i < depth; i++) {
            h->lock[i] = &older[i];
            h->cls[i] = i % 2 ? CORE_SLEEPQ : CORE_CALLOUT;
        }
        ccb[me].preempt_count = depth;
        ccb[me].need_resched = 1;
        enabled = was;
        tests = checks = probes = moves = masks = restores = schedules = leaf_calls = 0;
        uint64_t ticket = lock->next;
        __wrap_corelock_acquire(lock);
        assert(tests == pin + 1 && checks == depth);
        assert(leaf_calls == 1 + depth + depth / 2);
        assert(enabled == (bool)was && masks == 5 && restores == 5 && schedules == 0);
        assert(ccb[me].preempt_count == depth + 1 && lock->owner == ticket && lock->next == ticket + 1);
        assert(h->n == depth + 1 && h->lock[depth] == lock && h->cls[depth] == CORE_RQ);
        __wrap_corelock_release(lock);
        assert(probes == 1 && moves == 0 && lock->owner == ticket + 1 && h->n == depth);
        for (unsigned i = 0; i < depth; i++)
            assert(h->lock[i] == &older[i] && h->cls[i] == (i % 2 ? CORE_SLEEPQ : CORE_CALLOUT));
        assert(enabled == (bool)was && masks == 7 && restores == 7);
        assert(ccb[me].preempt_count == depth && schedules == (depth == 0));
        cases++;
    }
    /* A lender's: over more than RQ_UNDER held, every one a
     * sleep-queue lock, the acquire returns when the caller is
     * a lender (its CPU's word set), masked, and at most
     * RQ_UNDER_LENT are held, after a look at each and an order
     * check of a trip each (lockorder_cost.lean, lentGate); with
     * the word not set, or unmasked, or over more, it panics before
     * its order check makes a trip. */
    unsigned lent = 0;
    for (unsigned slot = 0; slot < MAX_CPUS; slot++)
    for (unsigned pin = 0; pin <= 1; pin++)
    for (unsigned depth = RQ_UNDER + 1; depth <= RQ_UNDER_LENT + 1; depth++)
    for (unsigned word = 0; word <= 1; word++)
    for (unsigned was = 0; was <= 1; was++) {
        me = (slot + 1) % MAX_CPUS;
        ccb[me].lender = word;
        struct corelock *lock = pin ? &ccb[slot].pin_lock : &ccb[slot].rq_lock;
        struct core_held *h = &core_held[me];
        h->n = depth;
        for (unsigned i = 0; i < depth; i++) {
            h->lock[i] = &older[i];
            h->cls[i] = CORE_SLEEPQ;
        }
        ccb[me].preempt_count = depth;
        ccb[me].need_resched = 1;
        enabled = was;
        tests = checks = looks = masks = restores = schedules = leaf_calls = 0;
        jmp_buf here;
        catcher = &here;
        bool returned = false;
        if (setjmp(here) == 0) {
            __wrap_corelock_acquire(lock);
            returned = true;
        }
        catcher = NULL;
        assert(returned == (word == 1 && was == 0 && depth <= RQ_UNDER_LENT));
        if (returned) {
            assert(looks == depth && checks == depth && !enabled);
            assert(h->n == depth + 1 && h->lock[depth] == lock && h->cls[depth] == CORE_RQ);
            probes = moves = 0;
            __wrap_corelock_release(lock);
            assert(probes == 1 && moves == 0 && h->n == depth && !enabled);
            lent++;
        } else {
            assert(checks == 0);
            ccb[me].preempt_count = 0;
            refused++;
        }
        h->n = 0;
        ccb[me].preempt_count = 0;
        ccb[me].lender = 0;
    }
    /* The serve: the one lock held, served with one mask and no
     * search; anything else held, or another lock, panics. */
    for (unsigned held = 0; held <= 2; held++)
    for (unsigned other = 0; other <= 1; other++)
    for (unsigned was = 0; was <= 1; was++) {
        me = 0;
        struct core_held *h = &core_held[me];
        h->n = held;
        h->lock[0] = &sleepq_lock[other];
        h->cls[0] = CORE_SLEEPQ;
        h->lock[1] = &sleepq_lock[1 - other];
        h->cls[1] = CORE_SLEEPQ;
        enabled = was;
        masks = restores = 0;
        uint64_t owner = sleepq_lock[0].owner;
        jmp_buf here;
        catcher = &here;
        bool returned = false;
        if (setjmp(here) == 0) {
            __wrap_corelock_serve(&sleepq_lock[0]);
            returned = true;
        }
        catcher = NULL;
        assert(returned == (held == 1 && other == 0));
        if (returned) {
            assert(h->n == 0 && sleepq_lock[0].owner == owner + 1);
            assert(enabled == (bool)was && masks == 1 && restores == 1);
            serves++;
        } else {
            assert(sleepq_lock[0].owner == owner);
            refused++;
        }
    }
    printf("checked queues: %u paths, both lock kinds and interrupt states; %u serves of the one"
           " lock held; %u panics, over more than RQ_UNDER = %u held and at a serve not alone;"
           " %u lender's acquires over RQ_UNDER_LENT = %u sleep-queue locks, the word set and masked\n",
           cases, serves, refused, RQ_UNDER, lent, RQ_UNDER_LENT);
}
"""
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "queue.c"
    binary = Path(tmp) / "queue"
    source.write_text("\n".join([*parts, exercise]))
    compiler = shlex.split(os.environ.get("CC_FOR_BUILD", "cc"))
    subprocess.run([*compiler, "-std=c11", "-Wall", "-Werror", "-o", binary, source], check=True)
    subprocess.run([binary], check=True)
