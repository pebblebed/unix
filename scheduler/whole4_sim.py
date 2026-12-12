# Copyright 2026 Pebblebed Management Company, LLC.
"""Run the two scheduler listings side by side with lending off (G8p).
Usage: python3 -B scheduler/whole4_sim.py

The earlier loop chooses the thread's priority before taking the ticket.
Supply the thread's base at that choice. Publish the earlier program's
qof after its link, exactly where its own instructions put it. Compare
the queue links, lock words, wake lists and thread states at every step.

The whole pass (G8p, Part 2; scheduler/whole4_pass.lean has the
theorem). `mu` is the ranking of a CPU's pass through `schedule`, from
the remainder's exchange (83) to the return (298), in steps of the CPU
awaited and, with the permanent lock-order checker, the checker's
source steps charged to those steps: the admission at the caller's own
acquire entry (ADM), the record at the successful poll's edge (REC),
the drop at a release (DROP), and the drop inside the finish's serve of
a sleep-queue lock (SERVE). No step of any CPU raises it; a step of
the awaited CPU lowers it by one and by what the step is charged. Run
with every charge 0 it is the plain ranking. A pass's cost is counted
along the execution and compared with the bound at the program's own
batch (2) and at the kernel's (DRAIN_BATCH).
"""
from collections import Counter
from pathlib import Path
import random

import whole3_sim as sim


PROG = sim.load_prog(Path(__file__).with_name("whole4.lean"))
# From each exchange of qof to the corresponding ticket release.
SECTIONS = (47, 107, 259)
SCAN_END = {p + 12 for p in SECTIONS}
OLD_CHOICES = {33, 82, 208}
OLD_PUBLICATIONS = {58, 107, 233}
LIMIT = (142, 156)              # the pick's limit: runqueue3.lean, `limit`
OLD_LIMIT_CHOICE = 137          # whole3.lean: `choose lw`
LIMIT_MAX = 25                  # whole4_live.lean: 7 + 6 * (NPRIO - 1)


def old_pc(p):
    if p < 30:
        return p
    if p < 32:
        return 30
    if p < 35:
        return p - 2
    for first, old_first in zip(SECTIONS, (46, 95, 221)):
        if p < first:
            return old_first - (first - p)
        if p < first + 13:
            return old_first
        if p < first + 25:
            return old_first + (p - first - 13)
        # At the next site's priority choice the mapping skips one
        # instruction. In between, all instructions agree in order.
        next_choice = {47: 95, 107: 247, 259: len(PROG)}[first]
        if p < next_choice:
            # The pick's limit (Linear PEB-726), 142 to 156, is no
            # instruction of the earlier loop: it waits at its choice
            # of the online count, where 157 maps.
            if first == 107 and p >= LIMIT[0]:
                p = max(p, LIMIT[1] + 1) - (LIMIT[1] + 1 - LIMIT[0])
            return old_first + (p - first - 12)
    return len(sim.PROG)


def initial(n):
    return {"g": {}, "cpu": [{"pc": 0, "id": k, "l": {}} for k in range(n)], "ctx": {}}


def compare(n, steps, counts):
    rng = random.Random(5004 + n)
    s, a = initial(n), initial(n)
    lengths = [0] * n
    for _ in range(steps):
        k = rng.randrange(n)
        c, other = s["cpu"][k], a["cpu"][k]
        pc = c["pc"]
        assert other["pc"] == old_pc(pc)
        ins = PROG[pc]
        v = rng.randrange(sim.ev(c, ins[2])) if ins[0] == ".choose" else 0
        stutter = (pc in (30, 31) or LIMIT[0] <= pc <= LIMIT[1] or
                   any(first <= pc < first + 13 for first in SECTIONS))
        sim.exec_generic(PROG, s, k, v)
        if not stutter:
            # The earlier loop has a choice of the limit where this one
            # clears `next`: it is given the limit this one computed.
            vo = c["l"].get("lw", 0) if other["pc"] == OLD_LIMIT_CHOICE else v
            sim.exec_generic(sim.PROG, a, k, vo)
            q = other["pc"]
            if q in OLD_CHOICES:
                t = other["l"]["et"]
                sim.exec_generic(sim.PROG, a, k, sim.gget(s["g"], ("prio", t)))
            elif q in OLD_PUBLICATIONS:
                sim.exec_generic(sim.PROG, a, k, 0)
        assert other["pc"] == old_pc(c["pc"]), (pc, c["pc"], other["pc"])
        if pc in SCAN_END:
            assert other["l"]["ep"] == c["l"]["ep"]
        # For each write to a shared word whose timing is preserved,
        # compare at the address just written. Its index locals are
        # unchanged by these instructions.
        if ins[0] in (".store", ".cas", ".fetchAdd", ".xchg"):
            ref = ins[1] if ins[0] == ".store" else ins[2]
            if ref[1] not in ("prio", "qof"):
                addr = sim.ref(c, ref)
                assert sim.gget(s["g"], addr) == sim.gget(a["g"], addr), (pc, addr)
        for first in SECTIONS:
            if first <= pc <= first + 26:
                if pc == first:
                    lengths[k] = 0
                lengths[k] += 1
                assert lengths[k] <= 34
                if pc == first + 26:
                    counts[first, lengths[k]] += 1
                    t = c["l"]["et"]
                    assert s["g"]["qlv", t] == s["g"]["prio", t]
                    assert s["g"]["qof", t] == a["g"]["qof", t] == c["l"]["eq"] + 1


def step_cpu(s, k, rng):
    c = s["cpu"][k]
    ins = PROG[c["pc"]]
    v = rng.randrange(sim.ev(c, ins[2])) if ins[0] == ".choose" else 0
    sim.exec_generic(PROG, s, k, v)


def stale_ticket():
    """Serve a queued ticket just after its CPU loaded an earlier owner."""
    rng = random.Random(4801)
    s = initial(4)
    for _ in range(100000):
        k = rng.randrange(4)
        c = s["cpu"][k]
        for first in SECTIONS:
            if c["pc"] != first - 1:
                continue
            local = c["l"]
            if local["es"] == local["ek"] or sim.gget(s["g"], ("prio", local["et"])) != 3:
                continue
            # Leave the waiter at its backwards jump. Its full base
            # scan and a stale poll can occur in the very same enqueue.
            for _ in range(1024):
                if sim.gget(s["g"], ("lk_owner", local["eq"])) == local["ek"]:
                    for count in range(1, 41):
                        releasing = c["pc"] == first + 26
                        step_cpu(s, k, rng)
                        if releasing:
                            assert count == 40
                            return first, count
                    raise AssertionError("served enqueue exceeded 40 steps")
                other = rng.randrange(3)
                step_cpu(s, other + (other >= k), rng)
        step_cpu(s, k, rng)
    raise AssertionError("no stale observation at a served ticket")


def all_tickets():
    """Three remote pickers draw queue zero's tickets before its local enqueue."""
    state = initial(4)

    def until(cpu, pc, queue_local):
        c = state["cpu"][cpu]
        choices = {21: int(cpu == 0), 30: 3, 157: 4}
        for steps in range(1, 1025):
            sim.exec_generic(PROG, state, cpu, choices.get(c["pc"], 0))
            if c["pc"] == pc and c["l"][queue_local] == 0:
                return steps
        raise AssertionError((cpu, pc, c))

    for cpu in (1, 2, 3):
        until(cpu, 170, "q")
        assert state["cpu"][cpu]["l"]["pk"] == cpu - 1
    until(0, 42, "eq")
    assert state["cpu"][0]["l"]["ek"] == 3
    assert sim.gget(state["g"], ("lk_owner", 0)) == 0
    assert sim.gget(state["g"], ("lk_next", 0)) == 4

    work = []
    for ticket, cpu in enumerate((1, 2, 3, 0)):
        assert sim.gget(state["g"], ("lk_owner", 0)) == ticket
        work.append(until(cpu, 198 if cpu else 74, "q" if cpu else "eq"))
        assert sim.gget(state["g"], ("lk_owner", 0)) == ticket + 1
    assert all(steps <= 53 for steps in work) and work[-1] <= 40
    return work



# ---------------------------------------------------------------------
# The whole pass.
PENDING = 65
BATCH = 2                       # the program's stand-in
DRAIN_BATCH = 16                # scheduler/wakelist.h
CORE = 53
ENQUEUE_MAX = 34
TAKES = (41, 101, 253)          # the enqueues' ticket fetches
PTAKE = 169                     # the pick's
ENTRIES = {40, 100, 168, 252}   # preempt_disable: the wrapper's entry
RELEASES = {73, 133, 197, 285}
SERVE = 294                     # corelock_serve of the sleep-queue lock


class Costs:
    """The charges of one build. `core` is a parameter: what a served
    tenure costs those behind it, at least the loop's own 53."""
    def __init__(self, adm=0, rec=0, drop=0, serve=0, core=CORE):
        self.adm, self.rec, self.drop, self.serve, self.core = adm, rec, drop, serve, core
        self.tenure = core + rec + drop

    def wait_max(self, n): return (n - 1) * self.tenure
    def lk_enq(self, n): return ENQUEUE_MAX + 6 + self.rec + self.drop + self.wait_max(n)
    def lk_pick(self, n): return 47 + 6 + self.rec + self.drop + self.wait_max(n)
    def fin0(self, n): return 35 + self.adm + self.lk_enq(n)
    def b207(self, n): return 25 + self.fin0(n)
    def rb(self, n): return 11 + self.adm + self.lk_pick(n)
    def b157(self, n): return self.b207(n) + 5 * self.rb(n) + 10
    # the pick's limit (Linear PEB-726), 142 to 156: whole4_live's LIMIT_MAX
    def b142(self, n): return LIMIT_MAX + self.b157(n)
    def tb(self, n): return 19 + self.adm + self.lk_enq(n)
    def sched_max(self, n, batch=DRAIN_BATCH): return batch * self.tb(n) + 11 + self.b142(n)


PLAIN = Costs()
# concurrency/lockorder_cost.lean: ADMISSION_RQ (constant-time lookup,
# and a run-queue-class lock is taken over at most RQ_UNDER = 1 core
# lock, or the checker panics), recordPath.length, QUEUE_DROP_MAX,
# servePath.length.
CHECKED = Costs(adm=54, rec=22, drop=18, serve=13)


def L(c, x): return c["l"].get(x, 0)


def site(pc):
    for a in TAKES:
        if a + 1 <= pc <= a + 32:
            return a
    if PTAKE + 1 <= pc <= PTAKE + 28:
        return PTAKE
    return None


def lock_of(c):
    if site(c["pc"]) == PTAKE:
        return L(c, "q"), L(c, "pk"), L(c, "ps")
    return L(c, "eq"), L(c, "ek"), L(c, "es")


def recorded(pc):
    a = site(pc)
    return a is not None and pc >= a + 6


def poll_rank(off, sv, tk):
    return {0: 2, 1: 1 if sv == tk else 5, 2: 4, 3: 3, 4: 2 if sv == tk else 6}[off]


def section_rest(d, bs, sq):
    m = lambda x: max(0, x)
    if d == 0: return ENQUEUE_MAX
    if d == 1: return ENQUEUE_MAX - 1
    if d == 2: return 14 + 6 * bs
    if d == 3: return 13 + 6 * m(bs - sq)
    if d in (4, 5, 6): return 22 - d + 6 * m(bs - (sq + 1))
    if d == 7: return 13
    if d == 8: return 12
    if d == 9: return 16 + 6 * m(bs - (sq + 1))
    if d == 10: return 15 + 6 * m(bs - (sq + 1))
    if d == 11: return 14 + 6 * m(bs - sq)
    if d <= 16: return 24 - d
    return 27 - d - (3 if d <= 19 else 0)


def pick_rank(c):
    pc = c["pc"]; pp = L(c, "pp"); hit = L(c, "ps") == L(c, "pk"); m = lambda x: max(0, x)
    table = {170: 49, 171: 47 + (1 if hit else 5), 172: 51, 173: 50, 174: 47 + (2 if hit else 6),
             175: 47, 176: 14 + 8 * m(4 - pp), 177: 13 + 8 * m(4 - pp),
             178: 2 + max(18, 16 + 8 * m(3 - pp)), 179: 1 + max(18, 16 + 8 * m(3 - pp)),
             180: max(18, 16 + 8 * m(3 - pp)), 181: 17, 182: 16, 183: 15 + 8 * m(4 - pp),
             184: 15 + 8 * m(3 - pp), 185: 14 + 8 * m(4 - pp)}
    return table[pc] if pc in table else 198 - pc


def owner_rank(c):
    """whole4_wait.lean's ownerRank: steps left in a served tenure."""
    a = site(c["pc"])
    if a == PTAKE:
        return pick_rank(c)
    off = c["pc"] - (a + 1)
    if off < 5:
        return ENQUEUE_MAX + poll_rank(off, L(c, "es"), L(c, "ek"))
    return section_rest(off - 5, L(c, "ebs"), L(c, "esq"))


def owner_cost(K, c):
    return owner_rank(c) + (0 if recorded(c["pc"]) else K.rec) + K.drop


def served(s, c):
    q, tk, _ = lock_of(c)
    return sim.gget(s["g"], ("lk_owner", q)) == tk


def linking(c, t): return c["pc"] == 79 and L(c, "t") == t


def lock_part(K, s, n, c):
    if site(c["pc"]) is None:
        return 0
    if served(s, c):
        return owner_cost(K, c)
    q, tk, _ = lock_of(c)
    o = sim.gget(s["g"], ("lk_owner", q))
    wait = 0
    for j in range(n):
        cj = s["cpu"][j]
        if site(cj["pc"]) is not None:
            qj, tj, _ = lock_of(cj)
            if qj == q and tj < tk:
                wait += owner_cost(K, cj) if tj == o else K.tenure
    assert wait <= K.wait_max(n), (wait, n)
    sec = 47 if site(c["pc"]) == PTAKE else ENQUEUE_MAX
    return sec + 6 + K.rec + K.drop + wait


def pn(s, c):
    pc = c["pc"]
    if not 90 <= pc <= 93:
        return 0
    if sim.gget(s["g"], ("wnext", L(c, "wc"))) == PENDING:
        return 6
    pending = L(c, "wn") == PENDING
    return {90: 2, 92: 3, 91: 4 if pending else 1, 93: 5 if pending else 2}[pc]


def rest(K, n, c):
    """What the CPU has left to do itself, every wait ahead at its worst."""
    pc = c["pc"]; m = lambda x: max(0, x)
    b142 = K.b142(n); b157 = K.b157(n); b207 = K.b207(n); rb = K.rb(n); tb = K.tb(n)
    if pc <= 88: return DRAIN_BATCH * tb + (94 - pc) + b142
    k = m(BATCH - L(c, "wi"))
    if pc == 89: return k * tb + 5 + b142
    trip = m(k - 1) * tb + b142
    if pc <= 93: return trip + 6 + 1 + K.adm + 1 + K.lk_enq(n) + 9
    if pc <= 99: return trip + (100 - pc) + 1 + K.adm + 1 + K.lk_enq(n) + 9
    if pc == 100: return trip + 1 + K.adm + 1 + K.lk_enq(n) + 9
    if pc == 101: return trip + 1 + K.lk_enq(n) + 9
    if pc <= 133: return trip + 9
    if pc <= 136: return trip + (143 - pc)
    if pc == 137: return k * tb + 6 + b142
    if pc <= 141: return (142 - pc) + b142
    # the limit: whole4_live.lean's `rest`, 142 to 156
    lsq = L(c, "lsq")
    if pc <= 145: return (150 - pc) + 17 + b157
    if pc <= 149: return 6 * m(3 - lsq) + (149 - pc) + b157
    if pc == 150: return 3 + b157
    if pc == 151: return 2 + b157
    if pc == 152: return 6 * m(3 - (lsq + 1)) + 6 + b157
    if pc == 153: return 6 * m(3 - (lsq + 1)) + 5 + b157
    if pc == 154: return 6 * m(3 - lsq) + 4 + b157
    if pc == 155: return 2 + b157
    if pc == 156: return 1 + b157
    if pc <= 165: return b207 + 5 * rb + 1 + (166 - pc)
    rounds = m(L(c, "lim") - L(c, "rnd"))
    if pc == 166: return b207 + rounds * rb + 1
    left = b207 + m(rounds - 1) * rb
    if pc == 167: return left + rb
    if pc == 168: return left + 1 + K.adm + 1 + K.lk_pick(n) + 8
    if pc == 169: return left + 1 + K.lk_pick(n) + 8
    if pc <= 197: return left + 8
    if pc <= 200: return left + (206 - pc)
    if pc <= 206: return b207 + rounds * rb + {201: 5, 202: 4, 203: 3, 204: 4, 205: 3, 206: 2}[pc]
    if pc <= 231: return (232 - pc) + K.fin0(n)
    if pc <= 251: return (252 - pc) + 1 + K.adm + 1 + 13 + K.lk_enq(n)
    if pc == 252: return 1 + K.adm + 1 + 13 + K.lk_enq(n)
    if pc == 253: return 1 + 13 + K.lk_enq(n)
    if pc <= 285: return 13
    return 299 - pc + (K.serve if 288 <= pc <= SERVE else 0)


def mu(K, s, n, d):
    c = s["cpu"][d]
    return rest(K, n, c) + pn(s, c) + lock_part(K, s, n, c)


def awaited(s, n, d):
    c = s["cpu"][d]
    if site(c["pc"]) is not None and not served(s, c):
        q, _, _ = lock_of(c)
        o = sim.gget(s["g"], ("lk_owner", q))
        return [j for j in range(n) if site(s["cpu"][j]["pc"]) is not None and
                lock_of(s["cpu"][j])[0] == q and lock_of(s["cpu"][j])[1] == o]
    if 90 <= c["pc"] <= 93 and sim.gget(s["g"], ("wnext", L(c, "wc"))) == PENDING:
        return [j for j in range(n) if linking(s["cpu"][j], L(c, "wc"))]
    return [d]


def rest_work(K, n, c):
    """One enqueue outside a pass (34 to 74): its own steps."""
    pc = c["pc"]
    if pc <= 40: return (40 - pc) + 3 + K.adm + K.lk_enq(n)
    if pc == 41: return 2 + K.lk_enq(n)
    return 1


def mu_work(K, s, n, d):
    c = s["cpu"][d]
    return rest_work(K, n, c) + lock_part(K, s, n, c)


def work_max(K, n): return 9 + K.adm + K.lk_enq(n)


def awaited_work(s, n, d):
    c = s["cpu"][d]
    if site(c["pc"]) is not None and not served(s, c):
        q, _, _ = lock_of(c)
        o = sim.gget(s["g"], ("lk_owner", q))
        return [j for j in range(n) if site(s["cpu"][j]["pc"]) is not None and
                lock_of(s["cpu"][j])[0] == q and lock_of(s["cpu"][j])[1] == o]
    return [d]


def charge(K, c):
    """The checker's source steps attached to this CPU's next step."""
    pc = c["pc"]
    if pc in ENTRIES: return K.adm
    if pc in RELEASES: return K.drop
    if pc == SERVE: return K.serve
    a = site(pc)
    if a is not None and pc == a + 2:
        _, tk, sv = lock_of(c)
        if sv == tk: return K.rec
    return 0


def in_sched(c): return 83 <= c["pc"] <= 298


def passes(n, steps, seed, tally, mode):
    """Random executions; the ranking checked at every step for both
    builds, and each whole pass's cost counted."""
    rng = random.Random(seed)
    s = initial(n)
    stall = [0] * n
    run = [None] * n            # per CPU: [plain cost, checked cost] of the pass in hand
    wrun = [None] * n           # the same of an arrival's enqueue
    for _ in range(steps):
        for k in range(n):
            if stall[k]: stall[k] -= 1
        live = [k for k in range(n) if not stall[k]] or list(range(n))
        k = rng.choice(live)
        c = s["cpu"][k]; pc = c["pc"]
        r = rng.random()
        if mode == "crowd" and pc in (42, 102, 170, 254) and r < 0.5:
            stall[k] = rng.randrange(40, 400)      # a ticket held back: others queue behind
        elif recorded(pc) and r < 0.05:
            stall[k] = rng.randrange(5, 80)
        elif pc == 79 and r < 0.3:
            stall[k] = rng.randrange(20, 300)      # pushed, the link not yet written
        elif r < 0.002:
            stall[k] = rng.randrange(50, 600)
        if stall[k]:
            continue
        ins = PROG[pc]
        v = 0
        if ins[0] == ".choose":
            v = rng.randrange(sim.ev(c, ins[2]))
            if mode != "plain":
                if ins[1] == "more" and rng.random() < 0.6: v = 1
                if ins[1] == "kind" and rng.random() < 0.6: v = 1
                if ins[1] == "d" and rng.random() < 0.7: v = 0
                if ins[1] == "nc" and rng.random() < 0.7: v = 4
                if ins[1] == "bp" and rng.random() < 0.6: v = 3
        before = {}
        for d in range(n):
            cd = s["cpu"][d]
            if in_sched(cd):
                aw = awaited(s, n, d)
                assert len(aw) == 1, (d, cd["pc"], aw)
                if 166 <= cd["pc"] <= 206: assert L(cd, "lim") <= 5
                before[d] = (aw[0], [mu(K, s, n, d) for K in (PLAIN, CHECKED)], cd["pc"])
                if cd["pc"] == 83:
                    for K, m in zip((PLAIN, CHECKED), before[d][1]):
                        assert m == K.sched_max(n), (m, K.sched_max(n))
                    run[d] = [0, 0]
        work = {}
        for d in range(n):
            cd = s["cpu"][d]
            if 34 <= cd["pc"] <= 74:
                aw = awaited_work(s, n, d)
                assert len(aw) == 1
                work[d] = (aw[0], [mu_work(K, s, n, d) for K in (PLAIN, CHECKED)])
                if cd["pc"] == 34:
                    assert work[d][1] == [work_max(PLAIN, n), work_max(CHECKED, n)]
                    wrun[d] = [0, 0]
        extra = charge(CHECKED, c)
        sim.exec_generic(PROG, s, k, v)
        for d, (aw, ms) in work.items():
            cd = s["cpu"][d]
            if aw == k:
                wrun[d][0] += 1
                wrun[d][1] += 1 + extra
            if 34 <= cd["pc"] <= 74:
                after = [mu_work(K, s, n, d) for K in (PLAIN, CHECKED)]
                assert after[0] <= ms[0] and after[1] <= ms[1], (d, k, pc, ms, after)
                if aw == k:
                    assert after[0] + 1 <= ms[0] and after[1] + 1 + extra <= ms[1], (d, pc, ms, after)
            else:
                assert aw == k == d and ms[0] >= 1 and ms[1] >= 1 + extra
                tally["enqueues"] += 1
                for i, name in enumerate(("work plain", "work checked")):
                    tally[name, n] = max(tally[name, n], wrun[d][i])
        for d, (aw, ms, at) in before.items():
            cd = s["cpu"][d]
            if aw == k:
                run[d][0] += 1
                run[d][1] += 1 + extra
            if in_sched(cd):
                after = [mu(K, s, n, d) for K in (PLAIN, CHECKED)]
                assert after[0] <= ms[0] and after[1] <= ms[1], (d, at, k, pc, ms, after)
                if aw == k:
                    assert after[0] + 1 <= ms[0], (d, at, k, pc, ms, after)
                    assert after[1] + 1 + extra <= ms[1], (d, at, k, pc, ms, after, extra)
                else:
                    assert awaited(s, n, d) == [aw], (d, at, k, pc)
            else:
                assert aw == k == d and at == 298
                assert ms[0] >= 1 and ms[1] >= 1
                tally["passes"] += 1
                for i, name in enumerate(("plain", "checked")):
                    tally[name, n] = max(tally[name, n], run[d][i])
                run[d] = None


def whole_pass():
    tally = Counter()
    for n in range(1, 5):
        for i, mode in enumerate(("plain", "storm", "crowd", "crowd")):
            passes(n, 150000, 7100 + 10 * n + i, tally, mode)
    return tally


if __name__ == "__main__":
    work = all_tickets()
    print(f"queue 0: three remote picks and local enqueue, {work} owner steps")
    counts = Counter()
    for n in range(1, 5):
        compare(n, 200000, counts)
    for first in SECTIONS:
        trips = sum(count for (p, _), count in counts.items() if p == first)
        assert counts[first, 34] > 0
        print(f"pc {first}: {trips} enqueues, maximum 34 owner steps")
    first, count = stale_ticket()
    print(f"pc {first}: stale poll through release, {count} owner steps")
    tally = whole_pass()
    print(f"{tally['passes']} whole passes: the ranking never rose, an awaited step lowered it "
          "by its charge")
    for n in range(1, 5):
        for name, K in (("plain", PLAIN), ("checked", CHECKED)):
            print(f"  n = {n}, {name}: the longest pass {tally[name, n]}; the bound at the "
                  f"program's batch {K.sched_max(n, BATCH)}, at DRAIN_BATCH {K.sched_max(n)}")
    print(f"{tally['enqueues']} arrivals' enqueues, ranked the same way")
    for n in range(1, 5):
        print(f"  n = {n}: the longest {tally['work plain', n]} plain (bound "
              f"{work_max(PLAIN, n)}), {tally['work checked', n]} checked (bound "
              f"{work_max(CHECKED, n)})")

