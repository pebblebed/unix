# Copyright 2026 Pebblebed Management Company, LLC.
# The levelled turnstile on executions (concurrency/turnstile2.lean):
# the program is read from `prog_eq` there, run by model/Sem.lean's
# semantics on random schedules, and the structure the invariant will
# state is checked after every step. Evidence, not proof; the proof is
# owed (turnstile2.lean's header). Checked, of every lock whose chain
# lock is free (no CPU between its ticket being served and its serve
# of the next):
#   - each level's list, walked from its head through tnext, ends, has
#     no repeat, has tprev the mirror of tnext, and ends at its tail;
#   - a member's tpri is its level, its `on` is the lock, and it is
#     BLOCKED and its CPU is in the sleep;
#   - no thread is on two lists; a thread whose `on` names the lock is
#     on one of its lists;
#   - the count is the lists' total length; a lock with no turnstile
#     has no member, and a turnstile no lock names is empty;
#   - turnstile ownership is one to one among live threads.
# And at every step: a scan never loads a head at a level NPRIO or
# above, and a wake's compare-and-swap finds its thread BLOCKED.
# From the repository root:
#   python3 concurrency/turnstile2_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'turnstile2.lean')
NPRIO, NLOCKS, NCHAIN = 4, 2, 2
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
    text = text[text.index('theorem prog_eq'):]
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

PROG = load_prog(); N = len(PROG); assert N == 124, N

class Bad(Exception): pass

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    if h == '.mod':
        b = ev(c, e[2]); return ev(c, e[1]) % b if b else ev(c, e[1])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    raise ValueError(k)

def ref(c, r):
    assert r[0] == 'Ref.at'
    if r[1] in ('head', 'tail'):
        e = r[2]                       # (.add (.mul ts 4) q): the level is in range
        if ev(c, e[2]) >= NPRIO: raise Bad(f'level {ev(c, e[2])} at pc {c["pc"]}')
    return (r[1], ev(c, r[2]))

def exec1(s, k, v):
    g, c = s['g'], s['cpu'][k]
    ins = PROG[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if r[0] == 'state' and old != BLOCKED: raise Bad(f'wake of a thread in state {old}')
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

# The pcs of the sleep (the load and the pause loop of sched_block).
SLEEP = [i for i, x in enumerate(PROG) if x[0] == '.load' and x[1] == 'st2']
SLEEP_LO, SLEEP_HI = min(SLEEP), max(SLEEP) + 1

def walk(g, ts, p, n):
    out = []; x = g.get(('head', ts * NPRIO + p), 0); prev = 0
    while x:
        if x in out or len(out) > n: raise Bad(f'level {p} of {ts} repeats')
        if g.get(('tprev', x), 0) != prev: raise Bad(f'tprev of {x}')
        out.append(x); prev = x; x = g.get(('tnext', x), 0)
    if g.get(('tail', ts * NPRIO + p), 0) != (out[-1] if out else 0): raise Bad(f'tail of {ts} level {p}')
    return out

def check(s, n):
    g = s['g']
    live = [k + 1 for k in range(n) if s['cpu'][k]['pc'] >= 3]
    own = [g.get(('ts', t), 0) for t in live]
    busy = set()
    for b in range(1, NCHAIN + 1):
        if g.get(('lk_owner', b), 0) != g.get(('lk_next', b), 0): busy.add(b)
    if not busy and len(set(own)) != len(own): raise Bad('two threads own one turnstile')
    seen = {}
    named = set()
    for l in range(1, NLOCKS + 1):
        if l % NCHAIN + 1 in busy: continue
        ts = g.get(('lts', l), 0)
        total = 0
        if ts:
            named.add(ts)
            for p in range(NPRIO):
                for t in walk(g, ts, p, n):
                    if t in seen: raise Bad(f'thread {t} on two lists')
                    seen[t] = l; total += 1
                    if g.get(('tpri', t), 0) != p: raise Bad(f'tpri of {t}')
                    if g.get(('on', t), 0) != l: raise Bad(f'on of {t}')
                    if g.get(('state', t), 0) != BLOCKED: raise Bad(f'member {t} not BLOCKED')
                    pc = s['cpu'][t - 1]['pc']
                    if not (SLEEP_LO <= pc <= SLEEP_HI): raise Bad(f'member {t} at pc {pc}')
            if g.get(('cnt', ts), 0) != total: raise Bad(f'count of {ts}')
            if total == 0: raise Bad(f'lock {l} names an empty turnstile')
        for t in range(1, n + 1):
            if g.get(('on', t), 0) == l and seen.get(t) != l: raise Bad(f'thread {t} enrolled, not listed')
    if not busy:
        for u in range(1, n + 1):
            if u not in named and any(g.get(('head', u * NPRIO + p), 0) for p in range(NPRIO)):
                raise Bad(f'turnstile {u} unnamed and not empty')

def run(seed, n, steps, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)]}
    stall = [0] * n
    for st in range(steps):
        for k in range(n):
            if stall[k]: stall[k] -= 1
        ready = [k for k in range(n) if not stall[k]] or list(range(n))
        k = rnd.choice(ready)
        if rnd.random() < 0.002: stall[k] = rnd.randrange(50, 300)
        c = s['cpu'][k]; pc = c['pc']; ins = PROG[pc]
        v = rnd.randrange(0, 1 << 20)
        if ins[0] == '.choose':
            v = v % ev(c, ins[2])
            if ins[1] == 'op':
                # a wake of a lock with nobody on it finds no turnstile; steer the mix
                v = rnd.choice([0, 1, 1, 2, 2])
            if ins[1] == 't':
                # mostly a thread enrolled on the lock, so the move is exercised
                enr = [x for x in range(1, n + 1) if s['g'].get(('on', x), 0) == c['l'].get('l', 0)]
                if enr and rnd.random() < 0.8: v = rnd.choice(enr)
        before = (ins[0], ins[1] if len(ins) > 1 else None)
        try:
            exec1(s, k, v); check(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {st} cpu {k} pc {pc}: {e}')
        if ins[0] == '.cas' and ins[2][1] == 'state': stats['wakes'] += 1
        if ins[0] == '.store' and ins[1][1] == 'tpri': stats['appends'] += 1
        if ins[0] == '.br' and pc in MOVE_TEST and c['pc'] == pc + 1: stats['moves'] += 1
    return s

# The test of turnstile_change_pri: "q = p, return"; falling past its
# jump is a move.
MOVE_TEST = [i + 1 for i, x in enumerate(PROG) if x[0] == '.load' and x[1] == 'q' and x[2][1] == 'tpri']

if __name__ == '__main__':
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    stats = {'wakes': 0, 'appends': 0, 'moves': 0}
    for r in range(runs):
        run(1000 + r, 1 + r % 4, 60000, stats)
    if not (stats['wakes'] and stats['moves']):
        print(f'nothing exercised: {stats}'); sys.exit(1)
    print(f'{runs} runs, {N} instructions, {stats}: every check held')
