# Copyright 2026 Pebblebed Management Company, LLC.
# The cross-call's invariant on executions, and its deadlock (HACKING.md,
# traps: check an invariant on executions before proving it). The
# program is read from concurrency/xcall.lean's prog_eq literal and run
# by model/Sem.lean's semantics, transliterated.
#
#   plain   every agent steps at will and chooses at will (the model the
#           safety proof is about); the clauses of xcall.lean's Inv are
#           checked after every step.
#   irq     agents 0..n-1 are the CPUs' thread level and n..2n-1 their
#           interrupt level, under xcall_irq.lean's discipline: a stub
#           starts only while its CPU is unmasked, runs to its end, and
#           the thread level is frozen meanwhile. With the push window
#           masked (pcs 21..24) no spinning drainer ever waits on a
#           frozen linker; with it open (lax), the run stops at the
#           first state where two stubs wait on each other's CPU.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 concurrency/xcall_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'xcall.lean')
STRIDE, PENDING = 4096, 1

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        head = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        return (head,) + tuple(args), i + 1
    if t.startswith('"'):
        return t[1:-1], i + 1
    if t.isdigit():
        return int(t), i + 1
    return (t,), i + 1

def load_prog():
    text = open(SRC).read()
    a = text.index('theorem prog_eq : prog =')
    b = text.index('] := by', a)
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1)); i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((toks[0],) + tuple(args))
    return prog

PROG = load_prog()
assert len(PROG) == 68

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    if h == '.lt': return ev(c, k[1]) < ev(c, k[2])
    if h == '.and': return evc(c, k[1]) and evc(c, k[2])
    raise ValueError(k)

def ref(c, r): return (r[1], ev(c, r[2]))

def step(g, c, val):
    ins = PROG[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        k = ref(c, ins[2]); old = g.get(k, 0); g[k] = old + ev(c, ins[3])
        if ins[1] != '_': l[ins[1]] = old
    elif h == '.xchg':
        k = ref(c, ins[2]); old = g.get(k, 0); g[k] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose': l[ins[1]] = val if val < ev(c, ins[2]) else 0
    elif h == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h == '.prim': pass
    else: raise ValueError(ins)
    c['pc'] = nxt

# ---- the roles, as xcall.lean names them

def droot(c):
    p = c['pc']
    if 34 <= p <= 43 or p == 46 or 54 <= p <= 63 or p == 66: return c['l'].get('cur', 0)
    if p in (44, 45, 64, 65): return c['l'].get('nxt', 0)
    return 0

def L(c, x): return c['l'].get(x, 0)
def prep(c): return 19 <= c['pc'] <= 22
def link(c): return c['pc'] == 23
def hold(c, rho): return c['pc'] in (44, 64) and L(c, 'cur') == rho
def slot(r, m): return r * STRIDE + m

def chain(g, cpus, m, root, what):
    out = []
    while root != 0:
        assert root not in out, (what, 'cycle', out, root)
        out.append(root)
        nx = g.get(('next', slot(root, m)), 0)
        if nx == PENDING:
            ls = [c for c in cpus if link(c) and L(c, 'r') == root and L(c, 't') == m]
            assert len(ls) == 1, (what, 'pending link without one linker', root, m)
            nx = L(ls[0], 'old')
        root = nx
    return out

def check(g, cpus, nmail):
    n = len(cpus)
    LH = {m: chain(g, cpus, m, g.get(('head', m), 0), 'head') for m in range(nmail)}
    LD = [chain(g, cpus, L(c, 'm'), droot(c), 'drain') if droot(c) else [] for c in cpus]
    for m in range(nmail):
        on = list(LH[m])
        for c, ld in zip(cpus, LD):
            if ld and L(c, 'm') == m: on += ld
        assert len(on) == len(set(on)), ('Sep', m, on)
        for rho in on:
            assert 2 <= rho < n + 2, ('memB', rho)
            assert g.get(('owe', slot(rho, m)), 0) == 1, ('memO', rho, m)
            for c in cpus:
                assert not (prep(c) and L(c, 'r') == rho and L(c, 't') == m), ('memP', rho, m)
    for c in cpus:
        p = c['pc']; rho = c['id'] + 2
        if 4 <= p <= 51: assert L(c, 'r') == rho, 'self'
        cnt = sum(g.get(('owe', slot(rho, m)), 0) for m in range(nmail))
        sm = sum(1 for d in cpus if hold(d, rho))
        done = g.get(('done', rho), 0)
        if 13 <= p <= 49:
            assert done + cnt + sm == L(c, 'k') + (1 if p == 19 else 0), ('count', p)
        else:
            assert cnt == 0 and sm == 0, ('clean', p, cnt, sm)
        if p == 12: assert done == 0
        if p == 31: assert L(c, 'd') <= done
        if 13 <= p <= 28:
            lo = L(c, 't') + (1 if 19 <= p <= 27 else 0)
            assert all(g.get(('owe', slot(rho, m)), 0) == 0 for m in range(lo, nmail)), ('fresh', p)
        if 16 <= p <= 27: assert L(c, 't') < L(c, 'online') <= STRIDE
        if 9 <= p <= 51: assert g.get(('op', rho), 0) == L(c, 'op')
        if 10 <= p <= 51: assert g.get(('arg', rho), 0) == L(c, 'arg')
        if 11 <= p <= 51: assert g.get(('arg2', rho), 0) == L(c, 'arg2')
        if p in (22, 23): assert g.get(('next', slot(rho, L(c, 't'))), 0) == PENDING
        for b in (0, 20):
            q = p - b; cur = L(c, 'cur'); m = L(c, 'm')
            lk = g.get(('next', slot(cur, m)), 0)
            if 33 <= q <= 46: assert m < STRIDE
            if 35 <= q <= 43: assert cur != 0
            if q in (36, 39): assert L(c, 'nxt') == PENDING or lk == L(c, 'nxt')
            if 40 <= q <= 43: assert L(c, 'nxt') != PENDING and lk == L(c, 'nxt')
            if q == 44: assert 2 <= cur < n + 2
            if q in (35, 38) or 40 <= q <= 44:
                # the lifetime theorem: the request's frame is live
                i = cpus[cur - 2]
                assert 13 <= i['pc'] <= 49 and L(i, 'r') == cur, ('use after return', q)
            if 41 <= q <= 43: assert L(c, 'o') == L(cpus[cur - 2], 'op')
            if 42 <= q <= 43: assert L(c, 'a1') == L(cpus[cur - 2], 'arg')
            if q == 43:
                assert L(c, 'a2') == L(cpus[cur - 2], 'arg2')
                assert g.get(('owe', slot(cur, m)), 0) == 1, 'run owed'

def fresh(n):
    return {}, [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]

def run_plain(rng, n, steps):
    g, cpus = fresh(n)
    stall = {}
    for _ in range(steps):
        k = rng.randrange(n)
        if stall.get(k, 0) > 0:
            stall[k] -= 1; continue
        if rng.random() < 0.002: stall[k] = rng.randrange(300)
        step(g, cpus[k], rng.randrange(n + 1))
        check(g, cpus, n + 1)

def run_irq(rng, n, steps, masked):
    """Returns the step at which a stub waits on a frozen linker, or None."""
    g, cpus = fresh(2 * n)
    for s in range(steps):
        allowed = []
        for c in range(n):
            thr, stub = cpus[c], cpus[n + c]
            if stub['pc'] == 0:
                allowed.append(c)
                if thr['pc'] not in masked: allowed.append(n + c)
            else:
                allowed.append(n + c)
        k = rng.choice(allowed)
        c = cpus[k]
        val = rng.randrange(n + 1)
        if k < n:
            if c['pc'] == 1: val = 0
        else:
            if c['pc'] == 1: val = 1
            if c['pc'] == 52: val = k - n
            if c['pc'] == 0 and rng.random() < 0.9: continue   # interrupts are not that frequent
        step(g, c, val)
        for d in cpus:
            p = d['pc']
            if p in (36, 37, 38, 39, 56, 57, 58, 59):
                cur, m = L(d, 'cur'), L(d, 'm')
                if g.get(('next', slot(cur, m)), 0) == PENDING:
                    lk = cur - 2
                    assert cpus[lk]['pc'] == 23, 'pending without a linker'
                    if cpus[n + lk]['pc'] != 0:
                        return s
    return None

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(20261110)
    for i in range(runs):
        run_plain(rng, rng.randrange(2, 6), 6000)
    print(f'plain: {runs} runs, every clause held after every step')
    for i in range(runs):
        n = rng.randrange(2, 5)
        assert run_irq(rng, n, 40000, masked=(21, 22, 23, 24)) is None, 'masked window: a frozen linker'
    print(f'irq, window masked: {runs} runs, no drainer ever waited on a frozen linker')
    found = []
    for i in range(runs * 5):
        n = rng.randrange(2, 5)
        s = run_irq(rng, n, 40000, masked=())
        if s is not None: found.append(s)
    assert found, 'lax: expected the deadlock'
    print(f'irq, window open (the code before 2026-11-10): {len(found)} of {runs * 5} runs '
          f'reached a stub waiting on a frozen linker, the first after {min(found)} steps')

if __name__ == '__main__':
    main()
