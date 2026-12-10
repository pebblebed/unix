# Copyright 2026 Pebblebed Management Company, LLC.
"""Walk the core-lock checker at random against concurrency/lockorder_held.lean."""
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile


root = Path(__file__).resolve().parents[2]
checker = (root / "concurrency/lockorder.c").read_text()
prims = (root / "concurrency/corelock_prims.h").read_text()
ccb = (root / "scheduler/ccb.h").read_text()
sleepq = (root / "scheduler/sleepq.h").read_text()
virtq = (root / "devices/virtio/virtq.h").read_text()
model = (root / "concurrency/lockorder_held.lean").read_text()


def function(source, signature):
    start = source.index(signature + "\n{")
    return source[start:source.index("\n}", start) + 2]


def instrument(source, original, replacement):
    assert source.count(original) == 1, f"review the judge at {original}"
    return source.replace(original, replacement)


# The model's classes are enum core_class's, in its order, and its
# leaves are core_leaf's. The walk checks core_leaf against the list.
enum = re.search(r"enum core_class \{([^}]*)\}", checker)[1]
c_classes = [name.strip()[len("CORE_"):].lower() for name in enum.split(",")]
assert c_classes.pop() == "nclass"
constructors = re.search(r"inductive CoreClass where\n((?:  \|.*\n)+)", model)[1]
lean_classes = re.findall(r"\| (\w+)", constructors)
assert c_classes == lean_classes, f"enum core_class {c_classes} against CoreClass {lean_classes}"
for i, name in enumerate(lean_classes):
    assert re.search(rf"\b{name} => {i}\b", model), f"CoreClass.rank of {name}"
leaf_line = re.search(r"def CoreClass\.leaf : CoreClass → Bool\n  \| ([\w |]+) => true", model)[1]
leaves = [name.strip() for name in leaf_line.split("|")]

defs = [re.search(r"(?m)^#define MAX_CPUS \d+.*$", ccb)[0],
        re.search(r"(?m)^#define NSLEEPQ \d+.*$", sleepq)[0],
        re.search(r"(?m)^#define VIRTQ_LOCKS\s+\d+.*$", virtq)[0],
        re.search(r"(?m)^#define CORE_DEPTH \d+$", checker)[0],
        re.search(r"(?m)^#define RQ_UNDER \d+$", checker)[0],
        re.search(r"(?m)^#define RQ_UNDER_LENT \d+$", checker)[0]]
assert re.search(r"def RQ_UNDER : Nat := (\d+)", model)[1] == defs[-2].split()[-1], "RQ_UNDER"
assert re.search(r"def RQ_UNDER_LENT : Nat := (\d+)", model)[1] == defs[-1].split()[-1], "RQ_UNDER_LENT"
# Every enum adaptive_class before ADAPTIVE_NCLASS must be listed in
# CORE_FORBID (also checked at compile time by _Static_assert).
adaptive = (root / "concurrency/adaptive.h").read_text()
names = re.search(r"enum adaptive_class \{([^}]*)\}", adaptive)[1]
names = [x.split("=")[0].strip() for x in re.sub(r"/\*.*?\*/", "", names, flags=re.S).split(",")]
names = [x for x in names if x]
assert names[-1] == "ADAPTIVE_NCLASS", names
forbid_block = re.search(r"#define CORE_FORBID\(ckey\) \((.*?)\)\n", checker, flags=re.S)[1]
forbid_names = re.findall(r"FORBID_IF\((\w+),", forbid_block)
assert set(forbid_names) == set(names[:-1]) and len(forbid_names) == len(names) - 1, (
    f"CORE_FORBID {forbid_names} against enum adaptive_class {names[:-1]}"
)
setup = r"""
#include <assert.h>
#include <setjmp.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SCHED_YIELD 1
static jmp_buf *catcher;
#define panic(...) longjmp(*catcher, 1)
struct corelock { bool held; };
struct ccb { struct corelock rq_lock, pin_lock; uint64_t preempt_count, need_resched, lender; };
static struct ccb ccb[MAX_CPUS];
static struct corelock sleepq_lock[NSLEEPQ + 1], callout_lock[MAX_CPUS], virtq_lock[VIRTQ_LOCKS];
static struct corelock kva_region_lock, kstack_lock, thread_cache_lock, console_lock,
    random_lock, pci_cfg_lock, arena_lock[3];
static bool slot_arena_owns_lock(const struct corelock *l)
{
    return l >= &arena_lock[0] && l < &arena_lock[3];
}
static unsigned me, probes, moves;
static bool enabled, in_stub;
static uint64_t cpu_id(void) { return me; }
static bool intr_disable(void) { bool was = enabled; enabled = false; return was; }
static void intr_set(bool was) { assert(!enabled); enabled = was; }
static void schedule(unsigned why) { (void)why; abort(); }
/* The adaptive classes' check returns or panics and writes nothing here:
 * returning always walks more executions. */
static void mixed_check(uint64_t c, void *caller) { (void)c; (void)caller; }
static void stub(struct corelock *pending);
static inline void preempt_disable(void);
static inline void preempt_enable(void);
/* corelock.c's halves as the checker sees them: a preemption reference
 * held from acquire to release, and a spin a stub may interrupt. */
static void __real_corelock_acquire(struct corelock *l)
{
    preempt_disable();
    stub(l);
    assert(!l->held);
    l->held = true;
}
static void __real_corelock_release(struct corelock *l)
{
    assert(l->held);
    l->held = false;
    preempt_enable();
}
/* The serve leaves the count to the scheduler (corelock.c). */
static void __real_corelock_serve(struct corelock *l)
{
    assert(l->held);
    l->held = false;
}
"""

walk = r"""
static uint64_t rng = 0x9e3779b97f4a7c15u;
static uint64_t draw(uint64_t below)
{
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    return rng % below;
}

#define CPUS (MAX_CPUS < 4 ? MAX_CPUS : 4)
#define POOL_MAX ((NSLEEPQ + 1) + 3 * CPUS + VIRTQ_LOCKS + 9)
static struct corelock *pool[POOL_MAX];
static unsigned npool;
static void add(struct corelock *l, unsigned count) { while (count--) { assert(npool < POOL_MAX); pool[npool++] = l++; } }

static unsigned walks, acquires, refused, queue_drops, deepest, deepest_under, stubs, serves, lent_takes;

static void fail(const char *what)
{
    printf("core_held: %s, cpu %u, walk %u\n", what, me, walks);
    exit(1);
}

/* lockorder_held.lean's refuses, of a held entry i and a lock taken. */
static bool refuses(uint64_t d, struct corelock *held, uint64_t c, struct corelock *l)
{
    return c < d || (d == c && (c != CORE_SLEEPQ || l <= held)) || (LEAF(d) && !LEAF(c));
}

static void check_record(unsigned cpu)
{
    struct core_held *h = &core_held[cpu];
    if (h->n > CORE_DEPTH)
        fail("more entries than CORE_DEPTH");
    for (unsigned j = 0; j < h->n; j++) {
        for (unsigned i = 0; i < j; i++)
            if (refuses(h->cls[i], h->lock[i], h->cls[j], h->lock[j]))
                fail("an older entry refuses a newer one");
        if (h->cls[j] == CORE_RQ && j + 1 != h->n)
            fail("an entry newer than a run-queue lock");
    }
    if (h->n > deepest)
        deepest = h->n;
}

/* One attempt, as the walk or a stub: an acquire (take 1), a release
 * (0) or a serve (2). Returns whether it returned; a panic leaves no
 * trace, as the walk follows executions that return. */
static bool attempt(int take, struct corelock *l)
{
    struct core_held saved = core_held[me];
    struct ccb counts = ccb[me];
    bool was = enabled, held[POOL_MAX];
    for (unsigned i = 0; i < npool; i++)
        held[i] = pool[i]->held;
    jmp_buf here, *outer = catcher;
    catcher = &here;
    if (setjmp(here) != 0) {
        catcher = outer;
        core_held[me] = saved;
        ccb[me] = counts;
        enabled = was;
        for (unsigned i = 0; i < npool; i++)
            pool[i]->held = held[i];
        refused++;
        return false;
    }
    uint64_t c = core_class(l, NULL);
    uint64_t below = core_held[me].n;
    probes = moves = 0;
    if (take == 1)
        __wrap_corelock_acquire(l);
    else if (take == 0)
        __wrap_corelock_release(l);
    else
        __wrap_corelock_serve(l);
    catcher = outer;
    if (take == 2) {
        /* lockorder_held.lean's drop of the one entry: HeldReach [l]
         * to HeldReach []. */
        if (below != 1 || saved.lock[0] != l || core_held[me].n != 0)
            fail("a serve returned of a lock not held alone");
        if (enabled != was || ccb[me].preempt_count != counts.preempt_count)
            fail("the flag or the count changed at a serve");
        serves++;
        return true;
    }
    if (take) {
        acquires++;
        if (c == CORE_RQ && below > RQ_UNDER) {
            /* lockorder_held.lean's acquire, its last premise: over
             * more than RQ_UNDER only a lender's (its CPU's word
             * set, which the model does not have: the C's test),
             * masked, over at most RQ_UNDER_LENT, every one a
             * sleep-queue lock. */
            bool lent = counts.lender != 0 && !was && below <= RQ_UNDER_LENT;
            for (unsigned i = 0; i < below; i++)
                lent = lent && saved.cls[i] == CORE_SLEEPQ;
            if (!lent)
                fail("a run-queue lock taken over more than RQ_UNDER and not as a lender's");
            lent_takes++;
        }
        if (c == CORE_RQ && below > deepest_under)
            deepest_under = below;
    } else if (c == CORE_RQ) {
        queue_drops++;
        if (probes != 1 || moves != 0)
            fail("a run-queue lock's drop searched or moved");
    }
    if (enabled != was || ccb[me].preempt_count != counts.preempt_count + (take ? 1 : -1))
        fail("the flag or the count changed");
    check_record(me);
    return true;
}

static struct corelock *free_lock(struct corelock *except)
{
    for (unsigned tries = 0; tries < 8; tries++) {
        struct corelock *l = pool[draw(npool)];
        if (!l->held && l != except)
            return l;
    }
    return NULL;
}

/* A sleep-queue lock above every one this CPU holds, as a requeue
 * nests them: the walk's way to fill the record to CORE_DEPTH. */
static struct corelock *climb(struct core_held *h)
{
    unsigned start = 0;
    for (unsigned i = 0; i < h->n; i++)
        if (h->cls[i] == CORE_SLEEPQ && (unsigned)(h->lock[i] - sleepq_lock) + 1 > start)
            start = (unsigned)(h->lock[i] - sleepq_lock) + 1;
    for (unsigned k = start; k <= NSLEEPQ; k++)
        if (!sleepq_lock[k].held)
            return &sleepq_lock[k];
    return NULL;
}

/* An interrupt stub during an acquire's spin: masked, it takes some
 * locks and releases each before it returns (a stub holds nothing). */
static void stub(struct corelock *pending)
{
    if (in_stub || !enabled || draw(4) != 0)
        return;
    struct core_held before = core_held[me];
    bool was = intr_disable();
    in_stub = true;
    stubs++;
    struct corelock *mine[CORE_DEPTH];
    unsigned taken = 0, want = (unsigned)draw(4);
    for (unsigned k = 0; k < want; k++) {
        struct corelock *l = free_lock(pending);
        if (l != NULL && attempt(true, l))
            mine[taken++] = l;
    }
    while (taken > 0) {
        unsigned k = (unsigned)draw(taken);
        if (!attempt(false, mine[k]))
            fail("a stub's release panicked");
        mine[k] = mine[--taken];
    }
    in_stub = false;
    intr_set(was);
    struct core_held *after = &core_held[me];
    if (after->n != before.n || memcmp(after->lock, before.lock, before.n * sizeof *before.lock) != 0 ||
        memcmp(after->cls, before.cls, before.n) != 0)
        fail("a stub left the record changed");
}

int main(void)
{
    for (unsigned i = 0; i < CORE_NCLASS; i++)
        if (core_leaf(i) != LEAF(i))
            fail("core_leaf against CoreClass.leaf");
    /* A non-lock field inside ccb[] must not match CORE_RQ. */
    {
        jmp_buf here;
        catcher = &here;
        if (setjmp(here) == 0) {
            (void)core_class((struct corelock *)&ccb[0].preempt_count, NULL);
            fail("core_class accepted a non-lock address inside ccb[]");
        }
        catcher = NULL;
    }
    add(sleepq_lock, NSLEEPQ + 1);
    add(callout_lock, CPUS);
    for (unsigned i = 0; i < CPUS; i++) {
        add(&ccb[i].rq_lock, 1);
        add(&ccb[i].pin_lock, 1);
    }
    add(virtq_lock, VIRTQ_LOCKS);
    add(&kva_region_lock, 1); add(&kstack_lock, 1); add(arena_lock, 3);
    add(&thread_cache_lock, 1); add(&console_lock, 1); add(&random_lock, 1);
    add(&pci_cfg_lock, 1);
    for (walks = 0; walks < 2000; walks++) {
        memset(core_held, 0, sizeof core_held);
        for (unsigned i = 0; i < npool; i++)
            pool[i]->held = false;
        unsigned rate = (unsigned)draw(4);    /* releases, in tenths: some walks only fill */
        unsigned cpus = 1 + (unsigned)draw(CPUS);
        for (unsigned step = 0; step < 300; step++) {
            me = (unsigned)draw(cpus);
            enabled = draw(2);
            ccb[me].lender = draw(2);       /* a lender's bracket or not; unmasked with it is refused */
            struct core_held *h = &core_held[me];
            if (h->n > 0 && draw(16) == 0) {
                struct corelock *l = h->lock[draw(h->n)];
                bool alone = h->n == 1;
                if (attempt(2, l) != alone)
                    fail("a serve of the one lock held panicked");
            } else if (h->n > 0 && draw(10) < rate) {
                if (!attempt(false, h->lock[draw(h->n)]))
                    fail("a release of a held lock panicked");
            } else {
                struct corelock *l = draw(2) == 0 ? climb(h) : free_lock(NULL);
                if (l != NULL)
                    attempt(true, l);
            }
        }
    }
    printf("core_held: %u walks, %u acquires returned and %u refused, %u in stubs;"
           " %u run-queue drops, each the newest entry; %u serves, each of the one lock held;"
           " deepest %u, under a run-queue lock %u; %u run-queue locks taken as a lender's,"
           " the word set and masked, over RQ_UNDER_LENT sleep-queue locks\n",
           walks, acquires, refused, stubs, queue_drops, serves, deepest, deepest_under, lent_takes);
    if (lent_takes == 0)
        fail("no walk took a run-queue lock as a lender does");
}
"""

leaf_test = " || ".join(f"(c) == CORE_{name.upper()}" for name in leaves)
parts = [*defs, setup, f"#define LEAF(c) ({leaf_test})",
         checker[checker.index("enum layer {"):checker.index("/* The bitmask of adaptive classes")],
         checker[checker.index("enum core_class {"):checker.index("static const char *const core_name")],
         checker[checker.index("#define CORE_KEY_KVAREGION"):checker.index("/* The adaptive classes whose being held")],
         function(checker, "static bool core_leaf(uint64_t c)"),
         function(checker, "static uint64_t core_class(struct corelock *l, void *caller)"),
         checker[checker.index("struct core_held {"):checker.index("/* The first core lock")],
         "@CHECK@",
         function(prims, "static inline void preempt_disable(void)"),
         function(prims, "static inline void preempt_enable(void)"),
         function(checker, "void __wrap_corelock_acquire(struct corelock *l)"),
         instrument(instrument(function(checker, "static void core_drop(struct corelock *l, void *caller)"),
                               "h->lock[i - 1] != l", "(probes++, h->lock[i - 1] != l)"),
                    "h->cls[i - 1] = h->cls[i];", "h->cls[i - 1] = h->cls[i]; moves++;"),
         function(checker, "void __wrap_corelock_release(struct corelock *l)"),
         "@SERVE@",
         walk]
check = function(checker, "static void core_check(struct core_held *h, struct corelock *l, uint64_t c, void *caller,\n"
                 "                       bool unmasked)")

# Each mutant weakens one clause of core_check that the claim needs.
serve = function(checker, "void __wrap_corelock_serve(struct corelock *l)")

mutants = {
    "under": ("if (c == CORE_RQ && h->n > RQ_UNDER)", "if (c == CORE_RQ && h->n > RQ_UNDER + 1)"),
    "word": ("bool lent = ccb[cpu_id()].lender != 0 && h->n <= RQ_UNDER_LENT;", "bool lent = h->n <= RQ_UNDER_LENT;"),
    "unmasked": ("if (unmasked)\n            panic(\"lock order: a lender's rq taken", "if (false)\n            panic(\"lock order: a lender's rq taken"),
    "deeper": ("bool lent = ccb[cpu_id()].lender != 0 && h->n <= RQ_UNDER_LENT;",
               "bool lent = ccb[cpu_id()].lender != 0 && h->n <= RQ_UNDER_LENT + 1;"),
    "chains": ("lent = h->cls[k] == CORE_SLEEPQ;", "lent = true;"),
    "leaf": ("d > c || (d == c && (c != CORE_SLEEPQ || h->lock[i] >= l)) ||\n"
             "                   (core_leaf(d) && !core_leaf(c))",
             "d > c || (d == c && (c != CORE_SLEEPQ || h->lock[i] >= l))"),
    "same": ("(d == c && (c != CORE_SLEEPQ || h->lock[i] >= l))",
             "(d == c && c == CORE_SLEEPQ && h->lock[i] >= l)"),
    "after": ("d > c ||", "d > c + 1 ||"),
}


def run(tmp, name, body, serve_body=serve):
    source = Path(tmp) / f"{name}.c"
    exe = Path(tmp) / name
    source.write_text("\n".join(parts).replace("@CHECK@", body).replace("@SERVE@", serve_body))
    # This judge runs on the build host (including macOS), like run.py.
    cc = shlex.split(os.environ.get("CC_FOR_BUILD", "cc"))
    subprocess.run([*cc, "-std=c11", "-O1", "-Wall", "-Werror", "-o", exe, source], check=True)
    return subprocess.run([exe], capture_output=True, text=True)


with tempfile.TemporaryDirectory() as tmp:
    real = run(tmp, "held", check)
    sys.stdout.write(real.stdout)
    if real.returncode != 0:
        sys.exit("core_held: the checker as written fails the model")
    caught = []
    for name, (original, weaker) in mutants.items():
        result = run(tmp, name, instrument(check, original, weaker))
        if result.returncode == 0:
            sys.exit(f"core_held: mutant {name} not caught")
        caught.append(f"{name} ({result.stdout.strip().removeprefix('core_held: ').split(',')[0]})")
    alone = instrument(serve, "h->n != 1 || h->lock[0] != l", "h->lock[0] != l")
    result = run(tmp, "alone", check, alone)
    if result.returncode == 0:
        sys.exit("core_held: mutant alone not caught")
    caught.append(f"alone ({result.stdout.strip().removeprefix('core_held: ').split(',')[0]})")
    print("core_held: mutants caught: " + "; ".join(caught))
