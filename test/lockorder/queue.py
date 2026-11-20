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
        re.search(r"(?m)^#define CORE_DEPTH \d+$", checker)[0]]
setup = r"""
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define NSLEEPQ 1
#define panic(...) abort()
#define SCHED_YIELD 1
struct corelock { uint64_t next, owner; };
struct ccb { struct corelock rq_lock, pin_lock; uint64_t preempt_count, need_resched; };
static struct ccb ccb[MAX_CPUS];
static struct corelock sleepq_lock[NSLEEPQ + 1], callout_lock[MAX_CPUS];
static unsigned me, tests, checks, leaf_calls, probes, moves, masks, restores, schedules;
static bool enabled;
static uint64_t cpu_id(void) { return me; }
static bool intr_disable(void) { bool was = enabled; masks++; enabled = false; return was; }
static void intr_set(bool was) { assert(!enabled); restores++; enabled = was; }
static void schedule(unsigned why) { assert(why == SCHED_YIELD && !enabled); schedules++; }
static void pause(void) { abort(); }
"""
lookup = queue_prefix("static uint64_t core_class(struct corelock *l, void *caller)", "    if (l == &kva_region_lock)")
for field in ["rq_lock", "pin_lock"]:
    expression = f"l == &ccb[i].{field}"
    lookup = instrument(lookup, expression, f"(tests++, {expression})")
mixed = queue_prefix("static void mixed_check(uint64_t c, void *caller)", "    struct thread *t")
check = function(checker, "static void core_check(struct core_held *h, struct corelock *l, uint64_t c, void *caller)")
check = instrument(check, "uint64_t d = h->cls[i]", "checks++; assert(!enabled); uint64_t d = h->cls[i]")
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

parts = [*defs, setup, checker[checker.index("enum layer {"):checker.index("static const uint64_t class_key")],
         checker[checker.index("enum core_class {"):checker.index("static const char *const core_name")],
         checker[checker.index("static const uint64_t core_key"):checker.index("/* The scheduler's core classes")],
         leaf, lookup, checker[checker.index("struct core_held {"):checker.index("/* The first core lock")],
         mixed, check, function(prims, "static inline void preempt_disable(void)"),
         function(prims, "static inline void preempt_enable(void)"),
         acquire.replace("void corelock_acquire", "void __real_corelock_acquire"),
         release.replace("void corelock_release", "void __real_corelock_release"),
         function(checker, "void __wrap_corelock_acquire(struct corelock *l)"), drop,
         function(checker, "void __wrap_corelock_release(struct corelock *l)")]

exercise = r"""
int main(void) {
    struct corelock older[CORE_DEPTH] = {0};
    unsigned cases = 0;
    for (unsigned slot = 0; slot < MAX_CPUS; slot++)
    for (unsigned pin = 0; pin <= 1; pin++)
    for (unsigned depth = 0; depth < CORE_DEPTH; depth++)
    for (unsigned was = 0; was <= 1; was++) {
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
        assert(tests == 2 * slot + pin + 1 && checks == depth);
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
    printf("checked queues: %u paths, both lock kinds and interrupt states\n", cases);
}
"""
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / "queue.c"
    binary = Path(tmp) / "queue"
    source.write_text("\n".join([*parts, exercise]))
    compiler = shlex.split(os.environ.get("CC_FOR_BUILD", "cc"))
    subprocess.run([*compiler, "-std=c11", "-Wall", "-Werror", "-o", binary, source], check=True)
    subprocess.run([binary], check=True)
