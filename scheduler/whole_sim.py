# Copyright 2026 Pebblebed Management Company, LLC.
# The combined scheduler program on executions (PLAN.md, 7b; HACKING.md,
# traps: check an invariant on executions before proving it). The
# program is read from scheduler/whole.lean's progL literal and run by
# model/Sem.lean's semantics, transliterated, contexts and switches
# included. What is checked after every step is what loop.lean,
# runqueue.lean and wakelist.lean prove of their own programs, stated
# of the one program: the properties 7b's composition must give, and
# the harness on which its abstraction relation is tried first.
# Random interleavings of 1 to 4 CPUs, a CPU now and then stalled for
# hundreds of steps. From the repository root:
#   python3 scheduler/whole_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'whole.lean')

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9«»]*|\d+', s)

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
    a = text.index('def progL : List Instr :=')
    b = text.index('theorem prog_eq')
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1))
        head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog), (m.group(2), len(prog))
        prog.append((head,) + tuple(args))
    return prog

PROG = load_prog()
N = len(PROG)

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
    if h == '.lt': return ev(c, k[1]) < ev(c, k[2])
    if h == '.and': return evc(c, k[1]) and evc(c, k[2])
    if h == '.or': return evc(c, k[1]) or evc(c, k[2])
    raise ValueError(k)

def ref(c, r):
    if r[0] == 'Ref.scalar': return (r[1], 0)
    assert r[0] == 'Ref.at'
    return (r[1], ev(c, r[2]))

def gget(g, k): return g.get(k, 0)

# The pcs the checks name, found in the text so a renumbering moves them.
def find(pred):
    return [i for i, ins in enumerate(PROG) if pred(ins)]

SWITCH = find(lambda i: i[0] == '.switch')[0]
ENTRY = SWITCH + 1
CLAIM = find(lambda i: i[0] == '.cas' and i[3] == ('.lit', 2) and i[4] == ('.lit', 1))
INIT_DONE = find(lambda i: i[0] == '.store' and i[1][1] == 'idle')[0] + 1
assert len(CLAIM) == 1, CLAIM
# The lock sections, from the ticket's fetch-add to the release's.
def sections(tk):
    out = []
    for a in find(lambda i: i[0] == '.fetchAdd' and i[1] == tk):
        b = next(j for j in range(a, len(PROG))
                 if PROG[j][0] == '.fetchAdd' and PROG[j][2][1] == 'lk_owner')
        out.append((a, b))
    return out
ENQ = sections('ek')
PICK = sections('pk')
assert len(ENQ) == 3 and len(PICK) == 1, (ENQ, PICK)
def inside(pc, secs): return any(a <= pc <= b for a, b in secs)
# The push's link store, after its exchange: where a pusher is stalled
# to open the PENDING window.
LINK = find(lambda i: i[0] == '.xchg' and i[1] == 'wp')[0] + 1

BLOCKED, RUNNING, RUNNABLE, WAKING = 0, 1, 2, 3
NCPU, NWORK, NPRIO, NQUEUES, PENDING = 4, 8, 4, 16, 65

class Bad(Exception):
    pass

def exec1(s, k, v):
    """One step of CPU k; model/Sem.lean's step."""
    g, c = s['g'], s['cpu'][k]
    if c['pc'] >= N:
        return
    ins = PROG[c['pc']]
    h = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if h == '.switch':
        a = ev(c, ins[1]); b = ev(c, ins[2])
        s['ctx'][a] = {'pc': c['pc'] + 1, 'l': dict(l)}
        tgt = s['ctx'].get(b, {'pc': 0, 'l': {}})
        c['pc'] = tgt['pc']; c['l'] = dict(tgt['l'])
        return
    if h == '.ctxinit':
        s['ctx'][ev(c, ins[1])] = {'pc': ins[2], 'l': dict(l)}
        c['pc'] = nxt
        return
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = gget(g, ref(c, ins[2]))
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = gget(g, r); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        r = ref(c, ins[2]); old = gget(g, r)
        if c['pc'] in CLAIM and old != RUNNABLE:
            raise Bad(f'claim_wins: cpu {k} claims {r} in state {old}')
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = gget(g, r); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose':
        # any value below the bound (model/Sem.lean takes `v` when it is
        # below and 0 otherwise); drawn evenly so every branch is reached
        b = ev(c, ins[2]); l[ins[1]] = v % b if b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label', '.fence'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def L_(c, x): return c['l'].get(x, 0)

def run(c):
    """The thread whose context this CPU runs (loop.lean's `run`)."""
    if c['pc'] in (ENTRY, ENTRY + 1) and L_(c, 'fresh') == 1:
        return L_(c, 't')
    return L_(c, 'self')

def chain(g, word, start, bound=40):
    out = []; x = start; seen = set()
    while x != 0 and x != PENDING:
        if x in seen or len(out) > bound:
            raise Bad(f'{word} chain from {start} loops: {out}')
        seen.add(x); out.append(x); x = gget(g, (word, x))
    return out, x

def check(s, n):
    g = s['g']; cpus = s['cpu']
    st = lambda t: gget(g, ('state', t))
    # runqueue.lean, queues_separate: the FIFOs are chains, duplicate-free, disjoint.
    where = {}
    for i in range(NQUEUES * NPRIO):
        q, _ = chain(g, 'qnext', gget(g, ('qhead', i)))
        for t in q:
            if t in where:
                raise Bad(f'queues_separate: {t} on FIFO {where[t]} and {i}')
            where[t] = i
    # wakelist.lean: each CPU's list is a chain of WAKING threads; lists are disjoint.
    wl = {}
    for d in range(NCPU):
        q, end = chain(g, 'wnext', gget(g, ('whead', d)))
        for t in q:
            if t in wl:
                raise Bad(f'wake lists: {t} on {wl[t]} and {d}')
            wl[t] = d
            if st(t) != WAKING:
                raise Bad(f'wake list {d}: {t} in state {st(t)}')
    # loop.lean: context_running, owner_unique (the running part), idle_honest,
    # current_running, preempt_one_at_switch.
    running = {}
    for k in range(n):
        c = cpus[k]
        if c['pc'] >= INIT_DONE - 2:        # past the idle's state store
            r = run(c)
            if st(r) != RUNNING:
                raise Bad(f'context_running: cpu {k} pc {c["pc"]} runs {r} in state {st(r)}')
            if r in running:
                raise Bad(f'owner_unique: {r} runs on cpu {running[r]} and {k}')
            running[r] = k
            if st(k + 1) != RUNNING:
                raise Bad(f'idle_honest: idle {k + 1} in state {st(k + 1)}')
        cur = gget(g, ('current', k))
        if cur != 0 and st(cur) != RUNNING:
            raise Bad(f'current_running: cpu {k} current {cur} in state {st(cur)}')
        if c['pc'] == SWITCH:
            if gget(g, ('pcount', k)) != 1:
                raise Bad(f'preempt_one_at_switch: cpu {k}')
            nx = L_(c, 'next')
            if st(nx) != RUNNING:
                raise Bad(f'switch: cpu {k} to {nx} in state {st(nx)}')
            if nx != L_(c, 'cur') and s['ctx'].get(nx, {'pc': 0})['pc'] != ENTRY:
                raise Bad(f'switch: cpu {k} to {nx} whose context is not prepared')
    for t in range(1, NCPU + 1):
        if t in where:
            raise Bad(f'idle_honest: idle {t} on FIFO {where[t]}')
    # runqueue.lean, runnable_iff (one direction each): a thread on a FIFO is
    # RUNNABLE unless a CPU is inserting it; a RUNNABLE worker is on a FIFO or
    # was just popped.
    for t, i in where.items():
        if st(t) != RUNNABLE and not any(L_(cpus[k], 'et') == t and inside(cpus[k]['pc'], ENQ)
                                          for k in range(n)):
            raise Bad(f'runnable_iff: {t} on FIFO {i} in state {st(t)}')
    for t in range(NCPU + 1, NCPU + NWORK + 1):
        if st(t) == RUNNABLE and t not in where and \
           not any(L_(cpus[k], 'next') == t and inside(cpus[k]['pc'], PICK) for k in range(n)):
            raise Bad(f'runnable_iff: RUNNABLE {t} on no FIFO and popped by nobody')

# The one account of who has a worker, by its state word (PLAN.md, 7b,
# stage 2b): the roles the combined invariant is written over, here by
# pc so that a wrong range fails on an execution.
SITES = [a for a in find(lambda i: i[0] == '.assign' and i[1] == 'et')]
ARRIVE_CAS, WAKE_CAS = find(lambda i: i[0] == '.cas' and i[3] == ('.lit', 0) and i[4] == ('.lit', 3))
PUSH = find(lambda i: i[0] == '.xchg' and i[1] == 'wp')[0]
DRAIN = find(lambda i: i[0] == '.xchg' and i[1] == 'wc')[0]
POP = find(lambda i: i[0] == '.store' and i[1][1] == 'qhead' and i[2] == ('.var', 'nx'))[0]
BLOCK_STORE = find(lambda i: i[0] == '.store' and i[1][1] == 'state' and i[2][0] == '.sym')[0]
assert SITES == [16, 78, 191] and (ARRIVE_CAS, WAKE_CAS, PUSH, DRAIN, POP) == (11, 48, 54, 72, 137)
STATE_STORE = [b + 23 for b in SITES]      # the enqueue's RUNNABLE store
assert all(PROG[x][0] == '.store' and PROG[x][1][1] == 'state' for x in STATE_STORE)

def arriving(c, t):
    "won the arrival's compare-and-swap, the home enqueue not yet done"
    pc = c['pc']
    return L_(c, 't') == t and ((pc == ARRIVE_CAS + 1 and L_(c, 'old') == BLOCKED) or
                                ARRIVE_CAS + 2 <= pc <= STATE_STORE[0])
def preparing(c, t):
    "won the wake's compare-and-swap, not yet exchanged the thread in"
    pc = c['pc']
    return L_(c, 't') == t and ((pc == WAKE_CAS + 1 and L_(c, 'old') == BLOCKED) or
                                WAKE_CAS + 2 <= pc <= PUSH)
def linking(c, t): return L_(c, 't') == t and c['pc'] == PUSH + 1
def droot(c):
    "the root of a drainer's private chain"
    pc = c['pc']
    if DRAIN + 1 <= pc <= STATE_STORE[1] or pc == STATE_STORE[1] + 4: return L_(c, 'wc')
    if STATE_STORE[1] + 1 <= pc <= STATE_STORE[1] + 3: return L_(c, 'wn')
    return 0
def inserted(c, t):
    "linked into a FIFO, the RUNNABLE store not yet done"
    return L_(c, 'et') == t and any(c['pc'] in (b + 19, b + 22, b + 23) for b in SITES)
def popped(c, t):
    "taken off its FIFO, the claim not yet done"
    return L_(c, 'next') == t and t != 0 and POP + 1 <= c['pc'] <= CLAIM[0]
SELECT_TOP = find(lambda i: i[0] == '.br' and i[1] == ('.lt', ('.var', 'rnd'), ('.var', 'lim')))[0]
def picked(c, t):
    "claimed, not yet switched to: after the claim, and at the select loop's head on later rounds"
    pc = c['pc']
    return L_(c, 'next') == t and (CLAIM[0] + 1 <= pc <= SWITCH or pc in (SELECT_TOP, SELECT_TOP + 1))
def switched(g, c, t):
    "switched away from, not yet published"
    pc = c['pc']
    return gget(g, ('prev', c['id'])) == t and (ENTRY <= pc <= STATE_STORE[2] or
                                                 BLOCK_STORE - 1 <= pc <= BLOCK_STORE)

def wchain(s, n, start):
    "a wake chain: through the link, or through its pusher's `wp` while the link reads PENDING"
    g = s['g']; out = []; x = start
    while x != 0:
        if x in out or len(out) > 40:
            raise Bad(f'wake chain from {start} loops: {out}')
        out.append(x)
        nx = gget(g, ('wnext', x))
        if nx == PENDING:
            ks = [k for k in range(n) if linking(s['cpu'][k], x)]
            if len(ks) != 1:
                raise Bad(f'wake chain: {x} reads PENDING with {len(ks)} linkers')
            nx = L_(s['cpu'][ks[0]], 'wp')
        x = nx
    return out

def check_owners(s, n):
    g = s['g']; cpus = s['cpu']
    st = lambda t: gget(g, ('state', t))
    fifo = {}
    for i in range(NQUEUES * NPRIO):
        for t in chain(g, 'qnext', gget(g, ('qhead', i)))[0]:
            fifo.setdefault(t, []).append(('fifo', i))
    wl = {}
    for d in range(NCPU):
        for t in wchain(s, n, gget(g, ('whead', d))):
            wl.setdefault(t, []).append(('list', d))
    for k in range(n):
        for t in wchain(s, n, droot(cpus[k])):
            wl.setdefault(t, []).append(('drain', k))
    for t in range(NCPU + 1, NCPU + NWORK + 1):
        on_fifo = fifo.get(t, [])
        ins = [k for k in range(n) if inserted(cpus[k], t)]
        wake = [('arrive', k) for k in range(n) if arriving(cpus[k], t)] + \
               [('prepare', k) for k in range(n) if preparing(cpus[k], t)] + wl.get(t, [])
        run_ = [('run', k) for k in range(n) if cpus[k]['pc'] >= 2 and run(cpus[k]) == t] + \
               [('picked', k) for k in range(n) if picked(cpus[k], t)] + \
               [('switched', k) for k in range(n) if switched(g, cpus[k], t)]
        pop = [k for k in range(n) if popped(cpus[k], t)]
        what = f'{t} state {st(t)}: fifo {on_fifo} ins {ins} wake {wake} run {run_} pop {pop}'
        if len(on_fifo) > 1: raise Bad('two FIFOs: ' + what)
        if st(t) == BLOCKED:
            if on_fifo or wake or run_ or pop: raise Bad('BLOCKED and held: ' + what)
        elif st(t) == WAKING:
            if len(wake) != 1 or run_ or pop: raise Bad('WAKING: ' + what)
            if on_fifo and not ins: raise Bad('WAKING on a FIFO, nobody inserting: ' + what)
        elif st(t) == RUNNABLE:
            if wake or run_ or ins: raise Bad('RUNNABLE and owned: ' + what)
            if len(on_fifo) + len(pop) != 1: raise Bad('RUNNABLE: ' + what)
        else:
            if len(run_) != 1 or wake or pop: raise Bad('RUNNING: ' + what)
            if on_fifo and not ins: raise Bad('RUNNING on a FIFO, nobody inserting: ' + what)

def one_run(seed, n, steps):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    stall = [0] * n
    seen_switch = 0
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        pc = s['cpu'][k]['pc']
        if rnd.random() < 0.002:
            stall[k] = rnd.randrange(50, 600)
        elif (inside(pc, ENQ) or inside(pc, PICK)) and rnd.random() < 0.03:
            stall[k] = rnd.randrange(5, 60)       # inside a lock section
        elif pc == LINK and rnd.random() < 0.3:
            stall[k] = rnd.randrange(20, 300)     # pushed, link not yet written
        if stall[k]:
            continue
        if s['cpu'][k]['pc'] == SWITCH:
            seen_switch += 1
        try:
            exec1(s, k, rnd.randrange(0, 1 << 20))
            check(s, n)
            check_owners(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step}: {e}')
    return seen_switch, s

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    switches = 0; states = set()
    for r in range(runs):
        n = 1 + r % NCPU
        sw, s = one_run(1000 + r, n, 60000)
        switches += sw
        states |= {v for (w, _), v in s['g'].items() if w == 'state'}
    print(f'{runs} runs, {N} instructions, {switches} switches: every check held')

if __name__ == '__main__':
    main()
