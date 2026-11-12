# Copyright 2026 Pebblebed Management Company, LLC.
# The scheduler loop over the doubly linked run queue, on executions
# (scheduler/whole2.lean; HACKING.md, traps: check an invariant on
# executions before proving it). scheduler/whole_sim.py's harness on
# the second family's program: the program is read from whole2.lean's
# progL literal and run by model/Sem.lean's semantics, transliterated,
# contexts and switches included. Checked after every step:
#   - what whole_sim.py checks of whole.lean's program and
#     scheduler/whole_j.lean, whole_w.lean and whole_r.lean prove of
#     it: the FIFOs and wake lists as chains, the one account of who
#     has a worker by its state word, and the simulation's relation
#     with scheduler/loop.lean's program run in lockstep (the abstract
#     pc of a pc is whole_sim.py's of the pc it came from, by
#     whole2.lean's table; a new instruction stands where the old one
#     after it does);
#   - what scheduler/runqueue2_sim.py checks of the new words, of
#     every queue with no CPU inside its lock section: qprev the
#     mirror of qnext, a non-empty list's tail its last thread, a
#     listed thread's qof and qlv naming its list, and a thread whose
#     qof names a queue on one of its lists.
# The longest lock section seen is printed: the constant the bound
# will state. The ranking of scheduler/whole_live.lean is not here:
# it is redone with that module's port (PLAN.md).
# Random interleavings of 1 to 4 CPUs, a CPU now and then stalled for
# hundreds of steps. From the repository root:
#   python3 scheduler/whole2_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'whole2.lean')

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

# whole2.lean's table: where whole.lean's pcs are here, and back (a new
# instruction's old pc is that of the old instruction after it).
GROWN = [int(x) for x in re.search(r'def grown : List Nat := \[([^\]]*)\]', open(SRC).read()).group(1).split(',')]
def old2new(p): return p + sum(1 for x in GROWN if x <= p)
NEW2OLD = {}
for _o in range(223, -1, -1):
    for _p in range(old2new(_o - 1) + 1 if _o else 0, old2new(_o) + 1):
        NEW2OLD[_p] = _o
assert N == old2new(223) == 239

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
        b = ev(c, ins[2]); l[ins[1]] = v % b if b else 0     # `v` is drawn below the bound by the caller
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
CAS = find(lambda i: i[0] == '.cas' and i[3] == ('.lit', 0) and i[4] == ('.lit', 3))[0]
PUSH = find(lambda i: i[0] == '.xchg' and i[1] == 'wp')[0]
DRAIN = find(lambda i: i[0] == '.xchg' and i[1] == 'wc')[0]
POP = find(lambda i: i[0] == '.store' and i[1][1] == 'qhead' and i[2] == ('.var', 'nx'))[0]
BLOCK_STORE = find(lambda i: i[0] == '.store' and i[1][1] == 'state' and i[2][0] == '.sym')[0]
assert SITES == [old2new(x) for x in (32, 72, 185)]
assert (CAS, PUSH, DRAIN, POP) == tuple(old2new(x) for x in (25, 61, 66, 131))
STATE_STORE = [b + 27 for b in SITES]      # the enqueue's RUNNABLE store
assert all(PROG[x][0] == '.store' and PROG[x][1][1] == 'state' for x in STATE_STORE)

def arriving(c, t):
    "won the compare-and-swap; enqueueing here, or not yet decided where"
    pc = c['pc']
    return L_(c, 't') == t and ((pc == CAS + 1 and L_(c, 'old') == BLOCKED) or
                                CAS + 2 <= pc <= STATE_STORE[0])
def preparing(c, t):
    "pushing to another CPU's list, not yet exchanged in"
    return L_(c, 't') == t and PUSH - 2 <= c['pc'] <= PUSH
def linking(c, t): return L_(c, 't') == t and c['pc'] == PUSH + 1
def droot(c):
    "the root of a drainer's private chain"
    pc = c['pc']
    if DRAIN + 1 <= pc <= STATE_STORE[1] or pc == STATE_STORE[1] + 4: return L_(c, 'wc')
    if STATE_STORE[1] + 1 <= pc <= STATE_STORE[1] + 3: return L_(c, 'wn')
    return 0
def inserted(c, t):
    "linked into a FIFO, the RUNNABLE store not yet done"
    return L_(c, 'et') == t and any(c['pc'] in (b + 20, b + 24, b + 25, b + 26, b + 27) for b in SITES)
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

# ---------------------------------------------------------------------
# The abstract program and the simulation (PLAN.md, 7b): loop.lean's
# program as it stands, run in lockstep with the real one. Each real
# step is answered by no abstract step (a stutter), by the same
# instruction (a match), or by the few steps a linearization point
# stands for; after every step the relation between the two states is
# checked. This is the design the Lean proof follows, tried first.
#
# To the abstract loop a wake to another CPU is an arrival: at the
# push's exchange the abstract CPU does its enqueue (both stores), so
# abstractly the thread is queued and RUNNABLE from then on. Really it
# is WAKING and on a wake list or a drainer's chain until the drain's
# enqueue stores RUNNABLE. The relation says so: a thread on a wake
# list or a chain is WAKING here and RUNNABLE there, and its
# membership word is set.
def load_abs():
    text = open(os.path.join(os.path.dirname(SRC), 'loop.lean')).read()
    a = text.index('theorem prog_eq : prog ='); b = text.index(':= by', a)
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = tokenize(m.group(1)); i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        prog.append((toks[0],) + tuple(args))
    assert len(prog) == 119
    return prog

APROG = load_abs()
A_ENTRY = [i for i, ins in enumerate(APROG) if ins[0] == '.switch'][0] + 1

def phi(p):
    "the abstract pc a real pc stands at: whole_sim.py's, of the pc it came from"
    return phi_old(NEW2OLD[p])

def phi_old(p):
    def site(b, inq_pc):
        o = p - b
        if 0 <= o <= 18 or o in (20, 21): return inq_pc
        if o in (19, 22, 23): return inq_pc + 1
        if o in (24, 25): return inq_pc + 2
        return None
    if p <= 29: return p
    if p in (30, 31): return 30                 # where the arrival ends: not yet decided
    if 32 <= p <= 57: return site(32, 30)
    if p == 58: return 32
    if 59 <= p <= 61: return 30                 # the push, up to its exchange
    if p in (62, 63): return 32
    if p in (64, 65): return p - 31
    if 66 <= p <= 99: return 35                 # the real drain: no abstract step
    if 100 <= p <= 110: return p - 65
    if 111 <= p <= 119: return 46
    if 120 <= p <= 134: return 47
    if 135 <= p <= 138: return 58
    if 139 <= p <= 184: return p - 80
    if 185 <= p <= 210: return site(185, 105)
    if p == 211: return 107
    return p - 104

def astep(s, k, v):
    saved = (PROG[:], )
    exec_generic(APROG, s, k, v)

def exec_generic(prog, s, k, v):
    g, c = s['g'], s['cpu'][k]
    if c['pc'] >= len(prog): return
    ins = prog[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    if h == '.switch':
        a = ev(c, ins[1]); b = ev(c, ins[2])
        s['ctx'][a] = {'pc': c['pc'] + 1, 'l': dict(l)}
        tgt = s['ctx'].get(b, {'pc': 0, 'l': {}})
        c['pc'] = tgt['pc']; c['l'] = dict(tgt['l']); return
    if h == '.ctxinit':
        s['ctx'][ev(c, ins[1])] = {'pc': ins[2], 'l': dict(l)}; c['pc'] = nxt; return
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = gget(g, ref(c, ins[2]))
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.cas':
        r = ref(c, ins[2]); old = gget(g, r)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0      # model/Sem.lean, exactly
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label', '.fence'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

V_ALL = ['me', 'self', 'fresh', 'more', 'cur', 'idl', 'nc', 'lim', 'q', 'off', 'rnd', 'keep', 'st',
         'dosw', 'op', 'sq', 'p', 'pst', 'n', 'lk']
KEPT_W = ['state', 'current', 'pcount', 'prev', 'prevst', 'next', 'idle', 'blk', 'need_resched', 'slice']

def answer(s, a, k, p, v):
    "the abstract steps that answer the real step CPU `k` just took from pc `p`"
    c = s['cpu'][k]; p2 = c['pc']
    if p == PUSH:                                   # the push's exchange: the abstract enqueue
        return [0, 0]
    if p == CLAIM[0] - 1 and p2 != CLAIM[0]:        # nothing taken: a pick that claims nothing
        return [0, 0, 0, 0, 0]
    if p == CLAIM[0]:                               # the claim: the abstract pick, whole
        t = L_(c, 'next')
        return [t - 1, 0, gget(a['g'], ('inq', t)) - 1, 0, 0, 0, 0, 0, 0, 0, 0]
    if phi(p2) == phi(p): return []
    return [v_last[0]]

v_last = [0]

def check_rel(s, a, n):
    g, ag = s['g'], a['g']
    fifo = set()
    for i in range(NQUEUES * NPRIO):
        fifo |= set(chain(g, 'qnext', gget(g, ('qhead', i)))[0])
    flight = set()
    for d in range(NCPU):
        flight |= set(wchain(s, n, gget(g, ('whead', d))))
    for k in range(n):
        flight |= set(wchain(s, n, droot(s['cpu'][k])))
    for (w, i) in set(g) | set(ag):
        if w not in KEPT_W: continue
        x, y = gget(g, (w, i)), gget(ag, (w, i))
        if w == 'state' and i in flight:
            if (x, y) != (WAKING, RUNNABLE):
                raise Bad(f'relation: {i} in flight, state real {x} abstract {y}')
        elif x != y:
            raise Bad(f'relation: word {w}[{i}] real {x} abstract {y}')
    for t in range(1, NCPU + NWORK + 1):
        pop = any(popped(s['cpu'][k], t) for k in range(n))
        if (gget(ag, ('inq', t)) != 0) != (t in fifo or pop or t in flight):
            raise Bad(f'relation: inq[{t}] = {gget(ag, ("inq", t))} but on a FIFO {t in fifo} '
                      f'popped {pop} in flight {t in flight}')
        if gget(ag, ('inq', t)) > NCPU: raise Bad(f'relation: inq[{t}] too large')
        if t in flight and (t in fifo) != any(inserted(s['cpu'][k], t) for k in range(n)):
            raise Bad(f'relation: {t} in flight and on a FIFO, or not, against its drainer')
        if t in flight and pop: raise Bad(f'relation: {t} in flight and popped')
    for k in range(n):
        c, ac = s['cpu'][k], a['cpu'][k]
        if c['pc'] < N and ac['pc'] != phi(c['pc']):
            raise Bad(f'relation: cpu {k} real pc {c["pc"]} abstract pc {ac["pc"]}, want {phi(c["pc"])}')
        check_locals(f'cpu {k} pc {c["pc"]}', c['pc'], c['l'], ac['l'])
    for t in set(s['ctx']) | set(a['ctx']):
        cx = s['ctx'].get(t); ax = a['ctx'].get(t)
        if cx is None or ax is None: raise Bad(f'relation: context {t} on one side only')
        if (cx['pc'], ax['pc']) != (ENTRY, A_ENTRY): raise Bad(f'relation: context {t} pcs')
        check_locals(f'context {t}', ENTRY, cx['l'], ax['l'])

def check_locals(what, pc, l, al):
    get = lambda m, x: m.get(x, 0)
    for x in V_ALL + ['t']:
        if get(l, x) != get(al, x): raise Bad(f'relation: {what}: {x} real {get(l, x)} abstract {get(al, x)}')
    if POP - 11 <= pc <= CLAIM[0]:                     # inside the scan: the abstract has taken nothing
        if get(al, 'next') != 0: raise Bad(f'relation: {what}: abstract next in the scan')
    elif get(l, 'next') != get(al, 'next'):
        raise Bad(f'relation: {what}: next real {get(l, "next")} abstract {get(al, "next")}')
    # `old` is not kept: a compare-and-swap on a thread in flight fails with
    # WAKING here and RUNNABLE there. What its branch tests agrees.
    if pc == CAS + 1 and (get(l, 'old') == 0) != (get(al, 'old') == 0):
        raise Bad(f'relation: {what}: old')

def section_q(c):
    "the queue whose lock section this CPU is inside, from the spin's exit to the release"
    pc = c['pc']
    for a, b in ENQ:
        if a + 6 <= pc <= b: return L_(c, 'eq')
    a, b = PICK[0]
    if a + 6 <= pc <= b: return L_(c, 'q')
    return None

def check_links(s, n):
    "runqueue2_sim.py's checks of qprev, qtail, qof and qlv, of the queues nobody is inside"
    g = s['g']
    busy = {}
    for k in range(n):
        q = section_q(s['cpu'][k])
        if q is not None:
            if q in busy: raise Bad(f'queue {q}: cpus {busy[q]} and {k} both inside')
            busy[q] = k
    on = {}
    for q in range(NQUEUES):
        if q in busy: continue
        for p in range(NPRIO):
            i = q * NPRIO + p
            L, _ = chain(g, 'qnext', gget(g, ('qhead', i)))
            prev = 0
            for t in L:
                on[t] = q
                if gget(g, ('qprev', t)) != prev:
                    raise Bad(f'list {i}: qprev[{t}] = {gget(g, ("qprev", t))}, not {prev}')
                if gget(g, ('qof', t)) != q + 1 or gget(g, ('qlv', t)) != p:
                    raise Bad(f'list {i}: thread {t} says queue {gget(g, ("qof", t))} level {gget(g, ("qlv", t))}')
                prev = t
            if L and gget(g, ('qtail', i)) != L[-1]:
                raise Bad(f'list {i}: tail {gget(g, ("qtail", i))}, last {L[-1]}')
    for t in range(1, NCPU + NWORK + 1):
        o = gget(g, ('qof', t))
        if o != 0 and o - 1 not in busy and on.get(t) != o - 1:
            raise Bad(f'thread {t} says queue {o - 1} and is on none of its lists')

SECTION = [0]

def one_run(seed, n, steps):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    a = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    stall = [0] * n
    insec = [0] * n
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
            v = rnd.randrange(0, 1 << 20)
            ins = PROG[pc] if pc < N else None
            if ins is not None and ins[0] == '.choose':
                # the model's value: below the bound, or 0 (the same in both programs)
                v = v % ev(s['cpu'][k], ins[2])
            v_last[0] = v
            exec1(s, k, v)
            insec[k] = insec[k] + 1 if section_q(s['cpu'][k]) is not None else 0
            SECTION[0] = max(SECTION[0], insec[k])
            check_links(s, n)
            check(s, n)
            check_owners(s, n)
            for av in answer(s, a, k, pc, v):
                exec_generic(APROG, a, k, av)
            check_rel(s, a, n)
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
    print(f'{runs} runs, {N} instructions, {switches} switches, longest lock section '
          f'{SECTION[0]} steps: every check held')

if __name__ == '__main__':
    main()
