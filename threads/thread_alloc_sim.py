# Copyright 2026 Pebblebed Management Company, LLC.
# The thread cache's invariant on executions (HACKING.md, traps: check
# an invariant on executions before proving it). The program is read
# from threads/thread_alloc.lean's prog_eq literal and run by
# model/Sem.lean's semantics, transliterated: units made and cached,
# records handed out by thread_alloc, their links written as the
# zombie list writes them, and recycled by thread_free, across CPUs,
# one CPU now and then stalled for hundreds of steps.
#
# After every step:
#   the lock: no two CPUs in a section;
#   CpuOK: each CPU's facts by pc; the refill is reached only by a
#       caller that may block;
#   Stable, when no CPU is inside a section's body: the cached units
#       are a chain from the head with no repeats, each a record that
#       was made; a record in a hand was made, is not cached and is in
#       no other hand; the count is the chain's length;
#   Cap (thread_alloc_cap.lean): the live count is the CPUs with a
#       place and is at most the cap, the program's parameter (the
#       C's thread_cap), here chosen for the run, small in most so
#       that the cap is met; CapCpu's facts by pc.
# At every entry to a section: the CPU run alone reaches its release
#   within TCACHE_MAX steps and Stable holds there.
# The events the theorems are about are counted and a run fails if one
# never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 threads/thread_alloc_sim.py [runs] [steps]
import copy, os, re, random, sys

# THREAD_ALLOC_SRC names another copy of the program's text: a mutant,
# to see that the checks bite.
SRC = os.environ.get('THREAD_ALLOC_SRC') or os.path.join(os.path.dirname(os.path.abspath(__file__)), 'thread_alloc.lean')
NREC = 64
TCACHE_MAX = 8
CAP = [1]                    # the cap for the run

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.&][A-Za-z_.0-9&]*|\d+', s)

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
    a = text.index('theorem prog_eq (cap : Nat) : prog cap =')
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
assert len(PROG) == 119

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    if h == '.mod': return ev(c, e[1]) % ev(c, e[2]) if ev(c, e[2]) else ev(c, e[1])
    if h == '.cpu': return c['id']
    if h == '.sym': return CAP[0] if e[1] == 'thread_cap' else e[2]
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    if h == '.lt': return ev(c, k[1]) < ev(c, k[2])
    if h == '.and': return evc(c, k[1]) and evc(c, k[2])
    if h == '.or': return evc(c, k[1]) or evc(c, k[2])
    raise ValueError(k)

def ref(c, r):
    if r[0] == 'Ref.scalar': return (r[1], 0)
    return (r[1], ev(c, r[2]))

def step(g, c, v):
    """One instruction of CPU c on memory g; v is the environment's value."""
    if c['pc'] >= len(PROG):
        return
    ins = PROG[c['pc']]; op = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if op == '.assign': l[ins[1]] = ev(c, ins[2])
    elif op == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif op == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif op == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif op == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif op == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif op == '.choose': l[ins[1]] = v if v < ev(c, ins[2]) else 0
    elif op == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif op == '.jmp': nxt = ins[1]
    elif op in ('.label', '.prim'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

# Roles by pc and the view (thread_alloc_inv.lean).
def in_crit(pc):
    return (18 <= pc <= 23 or 34 <= pc <= 38 or 48 <= pc <= 56 or 78 <= pc <= 80 or
            98 <= pc <= 103 or 112 <= pc <= 114)
def crit_body(pc): return 18 <= pc <= 22 or 48 <= pc <= 55 or 98 <= pc <= 102
def rel_pc(pc): return pc in (23, 56, 103)
def held_pc(pc): return 4 <= pc <= 22 or 56 <= pc <= 83 or 85 <= pc <= 102

# The cap (thread_alloc_cap.lean).
def cnt(c):
    l = c['l']; pc = c['pc']
    if 38 <= pc <= 40: return 1 if l.get('nl', 0) < CAP[0] else 0
    if pc == 83 or 85 <= pc <= 87: return 0 if l.get('t', 0) == 0 else 1
    return 1 if pc == 37 or 41 <= pc <= 79 or 88 <= pc <= 113 else 0

def cap_ok(g, cpus):
    live = g.get(('clive', 0), 0)
    assert live == sum(cnt(x) for x in cpus), 'the live count is not the CPUs with a place'
    assert live <= CAP[0], 'more live threads than the cap'
    for x in cpus:
        l = x['l']; pc = x['pc']
        if pc in (35, 36, 79, 113): assert l.get('nl', 0) == live
        if pc in (36, 37): assert l.get('nl', 0) < CAP[0]
        if 71 <= pc <= 82: assert l.get('t', 0) == 0
        if pc in (79, 113): assert l.get('nl', 0) >= 1, 'a drop from zero'

def hold(c):
    l = c['l']; pc = c['pc']
    if (pc in (7, 65) and l.get('ub', 0) == 0) or pc in (8, 66): return l.get('u', 0)
    return l.get('t', 0) if held_pc(pc) else 0

def cpu_ok(g, c):
    l = c['l']; pc = c['pc']; L = lambda x: l.get(x, 0)
    assert pc <= 118
    if 4 <= pc <= 8 or 59 <= pc <= 66: assert L('t') == 0
    if 6 <= pc <= 8 or 64 <= pc <= 66: assert L('u') != 0
    if 11 <= pc <= 17 or 88 <= pc <= 97: assert L('t') != 0
    if 61 <= pc <= 68: assert L('mb') != 0, 'a refill by a caller that may not block'

def chain(g, h):
    out = []
    while h != 0:
        assert h not in out, 'chain loops'
        out.append(h); h = g.get(('cnext', h), 0)
    return out

def stable(g, V):
    L = chain(g, g.get(('chead', 0), 0))
    for t in L: assert g.get(('born', t), 0) == 1, 'a cached record that was never made'
    held = [v for v in V if v != 0]
    for t in held:
        assert g.get(('born', t), 0) == 1, 'a held record that was never made'
        assert t not in L, 'a record handed out is on the cache'
    assert len(set(held)) == len(held), 'a record in two hands'
    assert g.get(('cfree', 0), 0) == len(L), 'the count is not the list'
    return L

def run(seed, ncpu, steps, ev_count):
    rnd = random.Random(seed)
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(ncpu)]
    stalled, until = None, 0
    nrec = rnd.choice([2, 5, 40])
    CAP[0] = rnd.choice([1, 2, 3, 1024])
    for n in range(steps):
        if stalled is not None and n >= until: stalled = None
        if stalled is None and rnd.random() < 0.002:
            stalled, until = rnd.randrange(ncpu), n + rnd.randrange(50, 600)
        k = rnd.randrange(ncpu)
        if k == stalled: continue
        c = cpus[k]; pc = c['pc']
        v = rnd.randrange(1 << 20)
        if pc == 1: v = rnd.choice([0, 1, 1, 1])
        elif pc in (4, 62): v = rnd.randrange(nrec)
        elif pc == 59: v = rnd.randrange(2)
        elif pc == 89:
            objs = [x['l'].get('t', 0) for x in cpus] + [g.get(('chead', 0), 0)]
            v = rnd.choice(objs + [0, 1, rnd.randrange(1 << 64)])
        was_body = crit_body(pc)
        step(g, c, v)
        npc = c['pc']
        if pc == 6 and c['l']['ub'] == 0: ev_count['made'] += 1
        if pc == 64 and c['l']['ub'] == 0: ev_count['refill'] += 1
        if pc == 64 and c['l']['ub'] != 0: ev_count['nomem'] += 1
        if pc == 54: ev_count['pop'] += 1
        if pc == 49 and npc == 56: ev_count['empty'] += 1
        if pc == 40 and npc == 84: ev_count['capped'] += 1
        if pc == 36: ev_count['taken'] += 1
        if pc == 79: ev_count['givenback'] += 1
        if pc == 113: ev_count['dropped'] += 1
        if pc == 90: ev_count['scribble'] += 1
        if pc == 102: ev_count['free'] += 1
        if pc == 22: ev_count['push'] += 1
        if pc in (14, 30, 44, 74, 94, 108) and npc == pc + 1: ev_count['contended'] += 1
        ev_count['maxlive'] = max(ev_count['maxlive'], g.get(('clive', 0), 0) if CAP[0] < 1024 else 0)
        assert sum(1 for x in cpus if in_crit(x['pc'])) <= 1, 'two CPUs in a section'
        for x in cpus: cpu_ok(g, x)
        cap_ok(g, cpus)
        V = [hold(x) for x in cpus]
        if not any(crit_body(x['pc']) for x in cpus):
            stable(g, V)
        if crit_body(npc) and not was_body:
            g2 = copy.deepcopy(g); c2 = copy.deepcopy(c); m = 0
            while not rel_pc(c2['pc']):
                assert crit_body(c2['pc']), ('run left the body', c2['pc'])
                assert PROG[c2['pc']][0] in ('.assign', '.load', '.store', '.br', '.jmp'), c2['pc']
                step(g2, c2, 0); m += 1
                assert m <= TCACHE_MAX, 'section too long'
            ev_count['maxrun'] = max(ev_count['maxrun'], m)
            V2 = list(V); V2[k] = hold(c2)
            stable(g2, V2)

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    names = ['made', 'refill', 'nomem', 'pop', 'empty', 'capped', 'taken', 'givenback', 'dropped',
             'scribble', 'free', 'push', 'contended', 'maxrun', 'maxlive']
    ev_count = {x: 0 for x in names}
    for seed in range(runs):
        run(seed, 2 + seed % 4, steps, ev_count)
    print(ev_count)
    for x in names:
        assert ev_count[x] > 0, ('never happened', x)
    print('ok')

main()
