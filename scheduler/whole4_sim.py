# Copyright 2026 Pebblebed Management Company, LLC.
"""Run the two scheduler listings side by side with lending off (G8p).
Usage: python3 -B scheduler/whole4_sim.py

The earlier loop chooses the thread's priority before taking the ticket.
Supply the thread's base at that choice. Publish the earlier program's
qof after its link, exactly where its own instructions put it. Compare
the queue links, lock words, wake lists and thread states at every step.
"""
from collections import Counter
from pathlib import Path
import random

import whole3_sim as sim


PROG = sim.load_prog(Path(__file__).with_name("whole4.lean"))
# From each exchange of qof to the corresponding ticket release.
SECTIONS = (47, 107, 244)
SCAN_END = {p + 12 for p in SECTIONS}
OLD_CHOICES = {33, 82, 208}
OLD_PUBLICATIONS = {58, 107, 233}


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
        next_choice = {47: 95, 107: 232, 244: len(PROG)}[first]
        if p < next_choice:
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
        stutter = pc in (30, 31) or any(first <= pc < first + 13 for first in SECTIONS)
        sim.exec_generic(PROG, s, k, v)
        if not stutter:
            sim.exec_generic(sim.PROG, a, k, v)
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
        choices = {21: int(cpu == 0), 30: 3, 142: 4}
        for steps in range(1, 1025):
            sim.exec_generic(PROG, state, cpu, choices.get(c["pc"], 0))
            if c["pc"] == pc and c["l"][queue_local] == 0:
                return steps
        raise AssertionError((cpu, pc, c))

    for cpu in (1, 2, 3):
        until(cpu, 155, "q")
        assert state["cpu"][cpu]["l"]["pk"] == cpu - 1
    until(0, 42, "eq")
    assert state["cpu"][0]["l"]["ek"] == 3
    assert sim.gget(state["g"], ("lk_owner", 0)) == 0
    assert sim.gget(state["g"], ("lk_next", 0)) == 4

    work = []
    for ticket, cpu in enumerate((1, 2, 3, 0)):
        assert sim.gget(state["g"], ("lk_owner", 0)) == ticket
        work.append(until(cpu, 183 if cpu else 74, "q" if cpu else "eq"))
        assert sim.gget(state["g"], ("lk_owner", 0)) == ticket + 1
    assert all(steps <= 53 for steps in work) and work[-1] <= 40
    return work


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
