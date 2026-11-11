# Copyright 2026 Pebblebed Management Company, LLC.
# The wake list on the machine of model/TSOIrq.lean: x86-TSO under
# wakelist_irq.lean's interrupt discipline with one store buffer per
# CPU, shared by its thread level and its stub (model/tso_irq_sim.py is
# the machine). Run before scheduler/wakelist_tso_irq.lean was proved,
# and kept in step with it.
#
# Unlike the cross-call's stub, this one returns with a store pending:
# the push's link store is its last instruction and nothing after it
# drains. So the code under a stub resumes with the stub's store in its
# own buffer, and stores of both levels are pending together
# (`stub_ends_pending`, `both_levels_pending`: both must be seen).
#
# After every step:
#   - the machine's own checks: memory and every load agree with the
#     machine in which each agent has a buffer of its own;
#   - wakelist.lean's invariant of the drained view: the lists and the
#     drainers' chains are chains, without repeats and apart; a listed
#     thread is WAKING and a WAKING thread is listed or being pushed;
#     the per-pc clauses; one pusher a thread;
#   - a drainer past its exchange (19..26) has none of a stub's stores
#     pending, and a stub is never in the drain: so no load is made
#     with the other level's stores pending (`partner_at_load` zero);
#   - the spin: a drainer that reads PENDING in memory waits on one
#     agent at the link store, or on a store in a buffer.
#
# `lax` is the same with the drain unmasked. A stub then starts over a
# drainer, and the drainer resumes and loads with the stub's link store
# in its buffer (`partner_at_load` is seen); the load is still not of
# that word (`cross` stays zero), but that is the SC invariant's doing
# and not something the buffers' shape shows.
#
# From the root:  python3 scheduler/wakelist_tso_irq_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T

BLOCKED, RUNNING, RUNNABLE, WAKING = 0, 1, 2, 3
NTHREADS, NCPUS = 64, 8
PENDING = NTHREADS + 1
PROG = T.load_prog(os.path.join(HERE, 'wakelist.lean'),
                   consts=dict(BLOCKED=BLOCKED, RUNNING=RUNNING, RUNNABLE=RUNNABLE, WAKING=WAKING,
                               NTHREADS=NTHREADS, NCPUS=NCPUS, PENDING=PENDING),
                   refs=dict(stateOf='state', nextOf='next', headOf='head'))
assert len(PROG) == 28
MASKED = tuple(range(18, 27))
NT = 5          # the threads the runs use, so that wakes collide


def L(c, x): return c['l'].get(x, 0)


def preparing(c, t):
    return L(c, 't') == t and ((c['pc'] == 12 and L(c, 'old') == BLOCKED) or c['pc'] in (13, 14))


def linking(c, t): return L(c, 't') == t and c['pc'] == 15


def droot(c):
    p = c['pc']
    if 19 <= p <= 24 or p == 26: return L(c, 'cur')
    if p == 25: return L(c, 'nxt')
    return 0


def chain(g, cpus, root, what):
    out = []
    while root != 0:
        assert root not in out, (what, 'cycle', out, root)
        out.append(root)
        nx = g.get(('next', root), 0)
        if nx == PENDING:
            ls = [c for c in cpus if linking(c, root)]
            assert len(ls) == 1, (what, 'pending link without one linker', root)
            nx = L(ls[0], 'prev')
        root = nx
    return out


def check(g, cpus):
    LH = [chain(g, cpus, g.get(('head', d), 0), 'head') for d in range(NCPUS)]
    LD = [chain(g, cpus, droot(c), 'drain') for c in cpus]
    mem = [t for l in LH + LD for t in l]
    assert len(mem) == len(set(mem)), ('Sep', LH, LD)
    for t in mem:
        assert g.get(('state', t), 0) == WAKING, ('memW', t)
        assert t <= NTHREADS, 'memB'
        assert not any(preparing(c, t) for c in cpus), ('memP', t)
    for t in range(1, NTHREADS + 1):
        if g.get(('state', t), 0) == WAKING:
            assert t in mem or any(preparing(c, t) for c in cpus), ('wakI', t)
        ps = [c for c in cpus if preparing(c, t) or linking(c, t)]
        assert len(ps) <= 1, ('pushU', t)
        if ps: assert g.get(('state', t), 0) == WAKING, ('pushW', t)
    for c in cpus:
        p = c['pc']; nx = g.get(('next', L(c, 'cur')), 0)
        if p in (4, 9): assert L(c, 't') < NTHREADS
        if p == 5 or 10 <= p <= 15: assert 1 <= L(c, 't') <= NTHREADS
        if 20 <= p <= 24: assert L(c, 'cur') != 0
        if p in (21, 23): assert L(c, 'nxt') == PENDING or nx == L(c, 'nxt'), ('stale link', p)
        if p == 24: assert L(c, 'nxt') != PENDING and nx == L(c, 'nxt'), 'link at 24'
        if p == 14: assert g.get(('next', L(c, 't')), 0) == PENDING
        if p == 15: assert g.get(('next', L(c, 't')), 0) == PENDING and L(c, 'prev') <= NTHREADS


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
        c = m.cpus[a]; p = c['pc']
        if p == 1: return 1 if a >= m.n else rng.randrange(3)
        if p in (3, 8): return rng.randrange(NT)
        if p == 10: return rng.randrange(m.n)
        if a >= m.n and p == 0 and rng.random() < 0.8: return None
        return 0
    return f


def sc_cpus(m, view):
    """wait_view's SC CPUs: a drainer in its spin that holds the stale
    PENDING, the link written since, is at the load."""
    out = []
    for c in m.cpus:
        d = c
        if c['pc'] in (21, 23) and L(c, 'nxt') == PENDING and \
                view.get(('next', L(c, 'cur')), 0) != PENDING:
            d = {'pc': 22, 'id': c['id'], 'l': c['l']}
        out.append(d)
    return out


def after_of(masked):
    def after(m):
        n = m.n; view = m.view()
        check(view, sc_cpus(m, view))
        for c in range(n):
            thr, stub, buf = m.cpus[c], m.cpus[n + c], m.buf[c]
            sp = stub['pc']
            assert sp in (0, 1, 2, 7, 27) or 8 <= sp <= 17, 'a stub outside the wake'
            if sp != 0: assert thr['pc'] not in masked, 'stub over a masked pc'
            if masked and 19 <= thr['pc'] <= 26:
                assert not any(e[2] == 1 for e in buf), 'drainer with a stub store pending'
            if 12 <= sp <= 17 or sp == 27:
                assert not any(e[2] == 0 for e in buf), 'stub past its exchange, thread stores pending'
        for d in m.cpus:
            if 20 <= d['pc'] <= 23:
                key = ('next', L(d, 'cur'))
                if m.g.get(key, 0) == PENDING:
                    buffered = any(e[0] == key for b in m.buf for e in b)
                    ls = [i for i in m.cpus if linking(i, L(d, 'cur'))]
                    assert buffered or len(ls) == 1, 'pending in memory: no store and no linker'
    return after


def one(rng, n, steps, masked, pflush):
    m = T.Shared(PROG, n)
    T.run(m, rng, steps, allowed(masked), chooser(rng), after_of(masked), pflush)
    return m


def total(ms):
    tot = {}
    for m in ms:
        for k, v in m.count.items(): tot[k] = tot.get(k, 0) + v
    return tot


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(20261111)
    tot = total(one(rng, rng.randrange(2, 5), 20000, MASKED, rng.choice((0.02, 0.1, 0.3, 0.6)))
                for _ in range(runs))
    assert tot['cross'] == 0, 'a load was forwarded across levels'
    assert tot['partner_at_load'] == 0, 'a load with the other level\'s stores pending'
    for k in ('stub_starts_pending', 'stub_ends_pending', 'both_levels_pending',
              'rmw_drains_other', 'loads'):
        assert tot[k] > 0, ('the runs never tried', k, tot)
    print(f'tso-irq, drain masked: {runs} runs, every check held after every step')
    print('  ' + ', '.join(f'{k} {v}' for k, v in tot.items()))
    tot = total(one(rng, rng.randrange(2, 5), 20000, (), rng.choice((0.02, 0.1, 0.3)))
                for _ in range(runs))
    assert tot['partner_at_load'] > 0, 'lax: expected a load over a stub\'s pending store'
    print(f'tso-irq, drain unmasked: {runs} runs; {tot["partner_at_load"]} loads were made with '
          f'a stub\'s store pending, {tot["cross"]} of them of that word')


if __name__ == '__main__':
    main()
