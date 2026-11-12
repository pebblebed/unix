# Copyright 2026 Pebblebed Management Company, LLC.
# The cross-call's second family on the machine of model/TSOIrq.lean:
# x86-TSO under xcall2_irq.lean's interrupt discipline (the push window
# and the wait's poll masked) with one store buffer per CPU, shared by
# its thread level and its stub (model/tso_irq_sim.py is the machine).
# xcall_tso_irq_sim.py ported to xcall2.lean's program by grain C2.5
# (PLAN.md, row C2), every pc moved by C2.2's table, and kept in step
# with concurrency/xcall2_tso_irq.lean.
#
# After every step:
#   - the machine's own checks: memory and every load agree with the
#     machine in which each agent has a buffer of its own;
#   - xcall.lean's invariant (xcall2_sim.check, each agent at the old
#     pc it stands for) of the drained view, a drain that holds a stale
#     pending link taken as at its load;
#   - a stub's first access drained the buffer: a stub past its
#     exchange (56..68) has none of its thread level's stores pending,
#     and a stub that is idle, or anywhere but at its acknowledgement
#     (66), has none of its own;
#   - return_drained: a thread level at its return (52) that counted a
#     mailbox has none of its stores pending;
#   - the spin: a drain that reads pending in memory waits on a
#     thread level at its link store whose stub is idle, or on a store
#     in a buffer.
# No load is ever forwarded across levels (`cross` is zero), and none is
# made with the other level's stores pending at all (`partner_at_load`).
# The run must have tried the thing: stubs that start with stores of
# the code under them pending, and read-modify-writes that drain them.
#
# `lax` is the same with the push window open and the poll masked
# (xcall2_irq.lean's `pollOnly`): the deadlock is reached under TSO as
# under SC.
#
# From the root:  python3 -B concurrency/xcall2_tso_irq_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import xcall2_sim
import xcall_sim
import tso_irq_sim as T

PROG = xcall2_sim.PROG
PENDING, L, slot = xcall_sim.PENDING, xcall_sim.L, xcall_sim.slot
MASKED = xcall2_sim.MASKED
POLL = xcall2_sim.POLL


def allowed(masked):
    def f(m):
        out = []
        for c in range(m.n):
            thr, stub = m.cpus[c], m.cpus[m.n + c]
            if stub['pc'] == 0:
                out.append(c)
                if thr['pc'] not in masked: out.append(m.n + c)
            else:
                out.append(m.n + c)
        return out
    return f


def chooser(rng):
    def f(m, a):
        c = m.cpus[a]; val = rng.randrange(m.n + 1)
        if a < m.n:
            if c['pc'] == 1: val = 0
        else:
            if c['pc'] == 1: val = 1
            if c['pc'] == 54: val = a - m.n
            if c['pc'] == 0 and rng.random() < 0.9: return None
        return val
    return f


def sc_cpus(m, view):
    """wait_view's SC agents: a drain in its spin that holds the stale
    pending value, the link written since, is at the load."""
    out = []
    for c in m.cpus:
        p = c['pc']; d = c
        for b in (36, 57):
            stale = L(c, 'nxt') == PENDING and \
                view.get(('next', slot(L(c, 'cur'), L(c, 'm'))), 0) != PENDING
            if (p in (b + 1, b + 4) and stale) or p == b + 2:
                d = {'pc': b + 3, 'id': c['id'], 'l': c['l']}
        out.append(d)
    return out


def after(m):
    n = m.n; view = m.view()
    xcall2_sim.check(view, sc_cpus(m, view), n + 1)
    for c in range(n):
        thr, stub, buf = m.cpus[c], m.cpus[n + c], m.buf[c]
        mine = [e for e in buf if e[2] == 0]; stubs = [e for e in buf if e[2] == 1]
        sp = stub['pc']
        assert sp in (0, 1, 2) or 54 <= sp <= 69, 'a stub outside the drain'
        if 56 <= sp <= 68: assert not mine, 'stub past its exchange, thread stores pending'
        if sp != 66: assert not stubs, 'stub store pending away from its acknowledgement'
        if sp != 0: assert thr['pc'] not in MASKED_NOW[0], 'stub over a masked pc'
        if thr['pc'] == 52 and L(thr, 'k') != 0:
            assert not mine, 'return_drained'
            if sp != 66: assert not buf
    for d in m.cpus:
        p = d['pc']
        if p in (37, 38, 39, 40, 58, 59, 60, 61):
            key = ('next', slot(L(d, 'cur'), L(d, 'm')))
            if m.g.get(key, 0) == PENDING:
                lk = L(d, 'cur') - 2
                buffered = any(e[0] == key for b in m.buf for e in b)
                at_store = lk < n and m.cpus[lk]['pc'] == 23 and L(m.cpus[lk], 't') == L(d, 'm')
                assert buffered or at_store, 'pending in memory: no store and no linker'
                if not buffered:
                    if m.cpus[n + lk]['pc'] != 0: raise Frozen()


class Frozen(Exception):
    pass


MASKED_NOW = [MASKED]


def one(rng, n, steps, masked, pflush):
    MASKED_NOW[0] = masked
    m = T.Shared(PROG, n)
    try:
        T.run(m, rng, steps, allowed(masked), chooser(rng), after, pflush)
    except Frozen:
        return m, True
    return m, False


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(20261111)
    tot = {}
    for i in range(runs):
        n = rng.randrange(2, 5)
        m, frozen = one(rng, n, 30000, MASKED, rng.choice((0.02, 0.1, 0.3, 0.6)))
        assert not frozen, 'masked window: a drain waits on a frozen linker'
        for k, v in m.count.items(): tot[k] = tot.get(k, 0) + v
    assert tot['cross'] == 0, 'a load was forwarded across levels'
    assert tot['partner_at_load'] == 0, 'a load with the other level\'s stores pending'
    assert tot['stub_ends_pending'] == 0, 'a stub returned with a store pending'
    assert tot['stub_starts_pending'] > 0 and tot['rmw_drains_other'] > 0 and tot['fwd'] > 0, \
        ('the runs never had a stub over pending stores', tot)
    print(f'xcall2 tso-irq, window and poll masked: {runs} runs, every check held after every step')
    print('  ' + ', '.join(f'{k} {v}' for k, v in tot.items()))
    found = 0
    for i in range(runs * 3):
        n = rng.randrange(2, 5)
        m, frozen = one(rng, n, 30000, POLL, rng.choice((0.1, 0.3, 0.6)))
        found += frozen
    assert found, 'lax: expected the deadlock'
    print(f'xcall2 tso-irq, window open, poll masked: {found} of {runs * 3} runs reached a drain waiting on a '
          f'frozen linker')


if __name__ == '__main__':
    main()
