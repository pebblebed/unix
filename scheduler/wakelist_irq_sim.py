# Copyright 2026 Pebblebed Management Company, LLC.
# The wake list under interrupts, on executions (HACKING.md, traps:
# check a claim on executions before proving it). The program is read
# from scheduler/wakelist.lean's prog_eq literal and run by
# model/Sem.lean's semantics, transliterated, under
# scheduler/wakelist_irq.lean's discipline: agents 0..n-1 are the
# CPUs' thread level, n..2n-1 their interrupt level; a stub starts
# only while its thread level is outside the drain (pcs 18..26), only
# wakes, and the thread level is frozen while it runs.
#
# Checked after every step: no stub is in the drain
# (stub_never_drains), and every drainer spinning on a PENDING link
# has one linker, which is allowed to step or is a thread level under
# a stub with at most STUB_WAKE_MAX steps to go (spin_awaits); and
# each stub returns to pc 0 within STUB_WAKE_MAX steps of starting,
# reading no link on the way.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 scheduler/wakelist_irq_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'wakelist.lean')
NAMED = {'NTHREADS': 64, 'NCPUS': 8, 'BLOCKED': 0, 'RUNNING': 1, 'RUNNABLE': 2,
         'WAKING': 3, 'PENDING': 65}
PENDING = NAMED['PENDING']
REFS = {'stateOf': 'state', 'nextOf': 'next', 'headOf': 'head'}
DRAIN = range(18, 27)
STUB_PCS = {0, 1, 2, 27} | set(range(7, 18))
STUB_WAKE_MAX = 14

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        head = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        if head in REFS:
            return ('ref', REFS[head], args[0]), i + 1
        return (head,) + tuple(args), i + 1
    if t.startswith('"'):
        return t[1:-1], i + 1
    if t.isdigit():
        return int(t), i + 1
    if t in NAMED:
        return NAMED[t], i + 1
    return (t,), i + 1

def load_prog():
    text = open(SRC).read()
    a = text.index('theorem prog_eq : prog =')
    b = text.index('\n', text.index('] := by', a))
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*\[?\s*(\.\w+.*?),?\s*\]?( := by)?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1)); i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(3)) == len(prog), (m.group(3), len(prog))
        prog.append((toks[0],) + tuple(args))
    return prog

PROG = load_prog()
assert len(PROG) == 28, len(PROG)
LINK_READS = {p for p, ins in enumerate(PROG) if ins[0] == '.load' and ins[2][1] == 'next'}
assert LINK_READS == {20, 22}, LINK_READS

def L(c, x): return c['l'].get(x, 0)

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return L(c, e[1])
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    raise ValueError(k)

def ref(c, r): return (r[1], ev(c, r[2]))

def step(g, c, val):
    ins = PROG[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.cas':
        k = ref(c, ins[2]); old = g.get(k, 0)
        if old == ev(c, ins[3]): g[k] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        k = ref(c, ins[2]); old = g.get(k, 0); g[k] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose': l[ins[1]] = val if val < ev(c, ins[2]) else 0
    elif h == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif h == '.jmp': nxt = ins[1]
    else: raise ValueError(ins)
    c['pc'] = nxt

# wakelist_irq.lean's wakeRank: the stub's steps left to pc 0
RANK = {0: 0, 27: 1, 17: 2, 16: 3, 15: 4, 14: 5, 13: 6, 12: 7, 11: 8, 10: 9,
        9: 10, 8: 11, 7: 12, 2: 13, 1: 14}
assert max(RANK.values()) == STUB_WAKE_MAX

def run(rng, n, steps, nthreads):
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(2 * n)]
    ran = [0] * n          # steps since each stub started
    spins = 0
    for _ in range(steps):
        allowed = []
        for c in range(n):
            if cpus[n + c]['pc'] == 0:
                allowed.append(c)
                if cpus[c]['pc'] not in DRAIN: allowed.append(n + c)
            else:
                allowed.append(n + c)
        k = rng.choice(allowed)
        c = cpus[k]
        p = c['pc']
        # small thread ids and targets, so pushes collide with drains
        if p in (3, 8): val = rng.randrange(nthreads)
        elif p == 10: val = rng.randrange(n)
        else: val = rng.randrange(3)
        if k >= n:
            if p == 1: val = 1
            if p == 0 and rng.random() < 0.7: continue
            assert p not in LINK_READS, 'a stub reads a link'
        step(g, c, val)
        if k >= n:
            s = k - n
            ran[s] = ran[s] + 1 if p != 0 else 1
            assert RANK[c['pc']] < RANK[p] or p == 0, ('rank', p, c['pc'])
            if c['pc'] == 0:
                assert ran[s] <= STUB_WAKE_MAX + 1, ('stub ran long', ran[s])
        for a, d in enumerate(cpus):
            if a >= n:
                assert d['pc'] in STUB_PCS, ('stub_never_drains', d['pc'])
                if d['pc'] in (2, 7): assert L(d, 'op') == 1
            if a >= n and d['pc'] != 0:
                assert cpus[a - n]['pc'] not in DRAIN, 'unmasked'
            if 20 <= d['pc'] <= 23 and g.get(('next', L(d, 'cur')), 0) == PENDING:
                spins += 1
                assert a < n, 'a stub drains'
                ls = [i for i, e in enumerate(cpus) if e['pc'] == 15 and L(e, 't') == L(d, 'cur')]
                assert len(ls) == 1, ('pending without one linker', ls)
                i = ls[0]
                if i < n and cpus[n + i]['pc'] != 0:
                    st = cpus[n + i]['pc']
                    assert 0 < RANK[st] <= STUB_WAKE_MAX, ('stub over the linker', st)
    return spins

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(20261111)
    total = 0
    for _ in range(runs):
        total += run(rng, rng.randrange(1, 5), 30000, rng.randrange(1, 5))
    assert total > 0, 'no drainer ever spun: the runs do not reach the case'
    print(f'irq: {runs} runs, no stub drained, every pending spin had a '
          f'linker that could move ({total} spinning states)')

if __name__ == '__main__':
    main()
