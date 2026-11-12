# Copyright 2026 Pebblebed Management Company, LLC.
# Lending's walk on executions (concurrency/lend_walk.lean): the
# program is read from `prog_eq` there, run by model/Sem.lean's
# semantics on random schedules, and what the invariant will state is
# checked. Evidence, not proof; the proof is owed (lend_walk.lean's
# header). Checked at every step:
#   - lock order: a CPU draws a ticket for a chain only while every
#     chain it holds has a lower index, and holds at most two;
#   - a walk makes at most NLOCKS hops;
#   - lend_inherit refuses at most once a hop: after the lend_waive
#     that answers a refusal it accepts;
#   - lend.lean's counts: back <= lent, and a turnstile that names an
#     inheritor is counted at its level;
#   - a wake finds its thread BLOCKED.
#   - lend_walk_inv.lean's roles against the tickets actually held,
#     one holder a chain, and its clauses lAbove, ownsBelow, stackOK,
#     nbOK, asleepAbove, xAbove, l2Above and ownerPinned.
# And whenever every chain lock is free and no releaser stands between
# its clear of the owner and its chain lock:
#   A. a thread asleep on lock l, l owned: l's turnstile lends to the
#      owner, at a level at least the sleeper's;
#   B. an owner that is lent a level and is itself asleep is queued at
#      a level at least that (the walk's hop);
#   C. so the owner's effective priority, read from the counts, is at
#      least every such sleeper's level, along the whole chain.
# From the repository root:
#   python3 concurrency/lend_walk_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lend_walk.lean')
NPRIO, NLOCKS = 4, 3
BLOCKED, RUNNING, WAKING = 0, 1, 3

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        head = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        return (head,) + tuple(args), i + 1
    if t.startswith('"'): return t[1:-1], i + 1
    if t.isdigit(): return int(t), i + 1
    return (t,), i + 1

def load_prog():
    text = open(SRC).read()
    text = text[text.index('theorem prog_eq'):text.index('theorem prog_storeFree')]
    prog = []
    for line in text.splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = tokenize(m.group(1)); head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((head,) + tuple(args))
    return prog

PROG = load_prog(); N = len(PROG); assert N == 188, N

class Bad(Exception): pass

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

def exec1(s, k, v, stats):
    g, c = s['g'], s['cpu'][k]
    ins = PROG[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    if h == '.assign':
        if ins[1] == 'ok' and ev(c, ins[2]) == 0:
            c['refused'] += 1; stats['refused'] += 1
            if c['refused'] > 1: raise Bad('lend_inherit refused after a waive')
        if ins[1] == 'x':
            if ins[2] == ('.var', 'l'): c['hops'] = 0
            else: stats['hops'] += 1
        l[ins[1]] = ev(c, ins[2])
    elif h == '.load':
        if ins[1] == 'o':
            c['hops'] += 1; c['refused'] = 0
            if c['hops'] > NLOCKS: raise Bad('a walk of more than NLOCKS hops')
        l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'lk_next':
            if any(b >= r[1] for b in c['held']): raise Bad(f'chain {r[1]} wanted under {c["held"]}')
            c['held'].append(r[1]); c['clearing'] = 0
            if len(c['held']) > 2: raise Bad('three chain locks')
        if r[0] == 'lk_owner': c['held'].remove(r[1])
    elif h == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if r[0] == 'state' and old != BLOCKED: raise Bad(f'wake of a thread in state {old}')
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'owner': c['clearing'] = r[1]
        if r[0] == 'tpri' and ins[2][2] == ('.var', 'o'): stats['raised'] += 1
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def lent(g, t, p): return g.get(('lent', t * NPRIO + p), 0)
def back(g, t, p): return g.get(('back', t * NPRIO + p), 0)

def epri(g, t):
    b = g.get(('base', t), 0)
    for q in range(b):
        if back(g, t, q) != lent(g, t, q): return q
    return b

# lend_walk_inv.lean's roles and some of its clauses, by pc.
def L(c, x): return c['l'].get(x, 0)
def outer(c): return 23 <= c['pc'] <= 25 or 30 <= c['pc'] <= 141
def rel(c): return 165 <= c['pc'] <= 184
def hop_new(c): return 124 <= c['pc'] <= 126 or 130 <= c['pc'] <= 133 or c['pc'] in (136, 137)
def hop_old(c): return (c['pc'] == 138 or 47 <= c['pc'] <= 52 or 57 <= c['pc'] <= 110) and L(c, 'x') != L(c, 'l')
def holds(c):
    out = []
    if outer(c) or rel(c): out.append(L(c, 'l'))
    if hop_new(c): out.append(L(c, 'l2'))
    if hop_old(c): out.append(L(c, 'x'))
    return out
def waiting(c): return 18 <= c['pc'] <= 22 or 119 <= c['pc'] <= 123 or 160 <= c['pc'] <= 164
def blocking(c): return 31 <= c['pc'] <= 148
def pushing(c):
    return (c['pc'] in (11, 24) and L(c, 'old') == 0) or 12 <= c['pc'] <= 13 or 25 <= c['pc'] <= 28
def clearing(c): return 157 <= c['pc'] <= 164
def pinning(c): return c['pc'] == 49 or 57 <= c['pc'] <= 107

def check_inv(s, n):
    g = s['g']; cpus = s['cpu']
    seen = {}
    for c in cpus:
        hs = holds(c)
        if sorted(hs) != sorted(c['held'][:len(hs)]) and sorted(hs) != sorted(x for x in c['held'] if not waiting(c) or x != L(c, 'ch')):
            raise Bad(f'roles {hs} against tickets {c["held"]} at pc {c["pc"]}')
        for b in hs:
            if b in seen: raise Bad(f'chain {b} held twice')
            seen[b] = c['id']
            if waiting(c) and not b < L(c, 'ch'): raise Bad('LockOrder')
        if len(hs) == 2 and not (min(hs) == L(c, 'l') and outer(c)): raise Bad('TwoChains')
        me = c['id'] + 1
        if c['pc'] in (40, 56, 63, 81, 92, 115, 129, 169): raise Bad('a dead pc')
        if L(c, 'top') and (c['pc'] <= 156 or c['pc'] == 187) and g.get(('owner', L(c, 'top')), 0) != me: raise Bad('topOwned')
        if c['pc'] == 154 and not L(c, 'top'): raise Bad('topPos')
        if pushing(c) and g.get(('owner', L(c, 'l')), 0) != me: raise Bad('won')
        if c['pc'] in (13, 28) and g.get(('below', L(c, 'l')), 0) != L(c, 'top'): raise Bad('pushed')
        if 157 <= c['pc'] <= 186 and g.get(('owner', L(c, 'l')), 0) == me: raise Bad('gave')
        on_me = g.get(('on', me), 0)
        if c['pc'] == 149 and on_me: raise Bad('woke')
        if (51 <= c['pc'] <= 52 or 109 <= c['pc'] <= 110) and L(c, 'x') == L(c, 'l'): raise Bad('xNe')
        if c['pc'] in (52, 110) and L(c, 'ch') != L(c, 'x'): raise Bad('chDrop')
        if c['pc'] == 141 and L(c, 'ch') != L(c, 'l'): raise Bad('chOwn')
        if (10 <= c['pc'] <= 13 or 15 <= c['pc'] <= 28 or 30 <= c['pc'] <= 148) and not L(c, 'top') < L(c, 'l'):
            raise Bad('lAbove')
        for y in range(1, NLOCKS + 1):
            if g.get(('owner', y), 0) == me and not (y <= L(c, 'top') or (pushing(c) and y == L(c, 'l'))):
                raise Bad(f'ownsBelow: {me} owns {y} at pc {c["pc"]}')
        if g.get(('on', me), 0) and not (blocking(c) and g[('on', me)] == L(c, 'l')): raise Bad('asleepAbove')
        mine = [y for y in range(1, NLOCKS + 1) if g.get(('owner', y), 0) == me]
        for y in mine:
            if y <= L(c, 'top'):
                bl = g.get(('below', y), 0)
                if not (bl < y and (bl == 0 or bl in mine) and all(z <= bl for z in mine if z < y)):
                    raise Bad(f'stackOK at {y}')
        if 156 <= c['pc'] <= 186:
            nb = L(c, 'nb')
            if not (nb < L(c, 'l') and (nb == 0 or nb in mine) and all(z <= nb for z in mine if z < L(c, 'l'))):
                raise Bad('nbOK')
        if 47 <= c['pc'] <= 138 and not (L(c, 'l') <= L(c, 'x') <= NLOCKS): raise Bad('xAbove')
        if 108 <= c['pc'] <= 137 and not (L(c, 'l2') == 0 or L(c, 'x') < L(c, 'l2') <= NLOCKS): raise Bad('l2Above')
        if pinning(c) and L(c, 'o'):
            o = L(c, 'o'); co = cpus[o - 1]
            if not (g.get(('owner', L(c, 'x')), 0) == o or (clearing(co) and L(co, 'l') == L(c, 'x'))):
                raise Bad('ownerPinned')

def check(s, n, stats):
    g = s['g']
    check_inv(s, n)
    for t in range(1, n + 1):
        for p in range(NPRIO):
            if back(g, t, p) > lent(g, t, p): raise Bad(f'back above lent at {t},{p}')
    for l in range(1, NLOCKS + 1):
        t = g.get(('inh', l), 0)
        if t:
            p = g.get(('tepri', l), 0)
            if p >= NPRIO or back(g, t, p) >= lent(g, t, p): raise Bad(f'turnstile {l} lends uncounted')
    if any(g.get(('lk_owner', b), 0) != g.get(('lk_next', b), 0) for b in range(1, NLOCKS + 1)): return
    if any(c['clearing'] for c in s['cpu']): return
    stats['quiet'] += 1
    for t in range(1, n + 1):
        l = g.get(('on', t), 0)
        if not l: continue
        o = g.get(('owner', l), 0)
        if not o: continue
        if g.get(('inh', l), 0) != o: raise Bad(f'A: lock {l} owned by {o}, lends to {g.get(("inh", l), 0)}')
        if g.get(('tepri', l), 0) > g.get(('tpri', t), 0): raise Bad(f'A: lock {l} lends below sleeper {t}')
        l2 = g.get(('on', o), 0)
        if l2 and g.get(('tpri', o), 0) > g.get(('tepri', l), 0): raise Bad(f'B: owner {o} queued below what {l} lends')
        if epri(g, o) > g.get(('tpri', t), 0): raise Bad(f'C: owner {o} runs below sleeper {t}')
        stats['lends'] += 1

def run(seed, n, steps, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}, 'held': [], 'hops': 0, 'clearing': 0, 'refused': 0} for k in range(n)]}
    stall = [0] * n
    for st in range(steps):
        for k in range(n):
            if stall[k]: stall[k] -= 1
        ready = [k for k in range(n) if not stall[k]] or list(range(n))
        k = rnd.choice(ready)
        if rnd.random() < 0.003: stall[k] = rnd.randrange(30, 200)
        c = s['cpu'][k]; pc = c['pc']; ins = PROG[pc]
        v = rnd.randrange(0, 1 << 20)
        if ins[0] == '.choose':
            v = v % ev(c, ins[2])
            if ins[1] == 'op': v = rnd.choice([0, 0, 0, 1])     # hold locks long enough to be slept on
        try:
            exec1(s, k, v, stats); check(s, n, stats)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {st} cpu {k} pc {pc}: {e}')

if __name__ == '__main__':
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    stats = {'hops': 0, 'raised': 0, 'quiet': 0, 'lends': 0, 'refused': 0}
    for r in range(runs):
        run(2000 + r, 2 + r % 3, 80000, stats)
    if not (stats['hops'] and stats['raised'] and stats['lends']):
        print(f'nothing exercised: {stats}'); sys.exit(1)
    print(f'{runs} runs, {N} instructions, {stats}: every check held')
