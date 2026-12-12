# Copyright 2026 Pebblebed Management Company, LLC.
# The scheduler loop with the wake list's drain in batches, on
# executions (scheduler/whole3.lean; PLAN.md, X12b; HACKING.md, traps:
# check an invariant on executions before proving it).
# scheduler/whole2_sim.py's harness (deleted in X12g with the second
# family; in git before it) on the third family's program,
# its pcs moved by scheduler/whole3_renum.py's map: the program is
# read from whole3.lean's progL literal and run by model/Sem.lean's
# semantics, transliterated, contexts and switches included. Checked
# after every step:
#   - what whole2_sim.py checks of the second family's program, here
#     of this one (scheduler/whole3_j.lean, whole3_w.lean and
#     whole3_r.lean prove it): the FIFOs and wake lists as chains, a
#     remainder a wake list like any other (the heads' array at the
#     CPU's index plus MAX_CPUS); the one account of who has a worker
#     by its state word; the simulation's relation with
#     scheduler/loop.lean's program run in lockstep (the ten new
#     instructions stand where the drain does: no abstract step);
#     the run queue's second links;
#   - the ranking of a pass with the drain's trips counted by the
#     batch and not by the list (`mu`, TB 41 + 53 n, SCHED_MAX
#     without THREADS_MAX): raised by no step, lowered by every step
#     of the CPU awaited;
#   - the batches (`passes_before`, `passes_after`): a drain makes at
#     most BATCH threads runnable; it stores a remainder only into an
#     empty word and holds no chain outside the drain; it asks for
#     another pass only when it leaves a remainder or began with one;
#     and every thread put on a wake list is made runnable within
#     PASSES_MAX(T, BATCH) = ceil((T - 1) / BATCH) + ceil(T / BATCH)
#     passes of its list's CPU, T the threads that can be listed.
# The longest lock section seen is printed, and the batches' counts;
# a run in which no pass left a remainder would be a check of nothing
# and fails.
# Random interleavings of 1 to 4 CPUs, a CPU now and then stalled for
# hundreds of steps; every other run a storm of wakes onto CPU 0's
# list. From the repository root:
#   python3 scheduler/whole3_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'whole3.lean')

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

def load_prog(source=None):
    with open(source or SRC) as listing:
        text = listing.read()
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

# whole3.lean's table: where whole.lean's pcs are here, and back (a new
# instruction's old pc is that of the old instruction after it).
GROWN = [int(x) for x in re.search(r'def grown : List Nat :=\s*\[([^\]]*)\]', open(SRC).read()).group(1).split(',')]
def old2new(p): return p + sum(1 for x in GROWN if x <= p)
NEW2OLD = {}
for _o in range(223, -1, -1):
    for _p in range(old2new(_o - 1) + 1 if _o else 0, old2new(_o) + 1):
        NEW2OLD[_p] = _o
assert N == old2new(223) == 249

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
# The wake list's words: CPU d's list at whead[d], the remainder its
# last pass left at whead[d + MAX_CPUS] (PLAN.md, X12b).
MAX_CPUS = 8
WHEADS = list(range(NCPU)) + [MAX_CPUS + d for d in range(NCPU)]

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
        # The pick's limit (Linear PEB-726): this loop has a choice of it
        # where the kernel's computes it, and the discipline of its
        # liveness theorems (root_live3.lean, `sched`) has the choice
        # be the last level, so the pick scans every level. The exact
        # executor below (exec_generic) takes the value it is given.
        if ins[1] == 'lw' and b: l['lw'] = b - 1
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
    # runqueue2_thm.lean, queues_separate: the FIFOs are chains, duplicate-free, disjoint.
    where = {}
    for i in range(NQUEUES * NPRIO):
        q, _ = chain(g, 'qnext', gget(g, ('qhead', i)))
        for t in q:
            if t in where:
                raise Bad(f'queues_separate: {t} on FIFO {where[t]} and {i}')
            where[t] = i
    # wakelist.lean: each CPU's list is a chain of WAKING threads; lists are disjoint.
    wl = {}
    for d in WHEADS:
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
    # runqueue2_thm.lean, runnable_iff (one direction each): a thread on a FIFO is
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
TAKE_REST = find(lambda i: i[0] == '.xchg' and i[1] == 'wr')[0]   # the remainder taken: a pass begins
DRAIN = find(lambda i: i[0] == '.xchg' and i[1] == 'wc')[0]       # the list taken
LEAVE = find(lambda i: i[0] == '.xchg' and i[1] == '_')[0]      # the remainder stored
LOOP = find(lambda i: i[0] == '.br' and i[1][0] == '.and')[0]   # the drain's loop test
REARM = find(lambda i: i[0] == '.prim' and i[1] == 'wakelist_rearm')[0]
BATCH = PROG[LOOP][1][2][2][2]                                  # the program's DRAIN_BATCH
assert (TAKE_REST, LOOP, LEAVE, REARM) == (70, 76, 114, 116) and BATCH == 2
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
    if pc in (TAKE_REST + 1, DRAIN, DRAIN + 2): return L_(c, 'wr')   # the remainder, not yet `wc`
    if DRAIN + 1 <= pc <= STATE_STORE[1] or STATE_STORE[1] + 4 <= pc <= LEAVE: return L_(c, 'wc')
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
    for d in WHEADS:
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
    elif h in ('.fetchAdd', '.xchg'):
        r = ref(c, ins[2])
        old = gget(g, r)
        value = ev(c, ins[3])
        g[r] = old + value if h == '.fetchAdd' else value
        l[ins[1]] = old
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
    for d in WHEADS:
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

# ---------------------------------------------------------------------
# Liveness (PLAN.md, 7e): a CPU's trip through schedule, from the
# drain's exchange to the return, is bounded in the steps of whoever
# it is waiting on. `mu` is the ranking function
# scheduler/whole3_live.lean proves about (the lock sections are
# four steps longer than the first family's, so CORE is 53 where it
# was 49): no step of any CPU raises it, and every
# step of the awaited CPU lowers it. Awaited is the CPU
# itself, or the holder of the ticket being served while it spins for
# a lock, or the pusher about to write the link it reads as PENDING.
TAKES = [a for a, _ in ENQ]
PTAKE = PICK[0][0]
assert TAKES == [40, 89, 215] and PTAKE == 130 and PICK[0][1] == 158
CORE = 53
# scheduler/wakelist.lean: the drain's trips are budgeted at the batch
# (the kernel's DRAIN_BATCH; the program's is its stand-in, BATCH).
DRAIN_BATCH = 16
assert BATCH <= DRAIN_BATCH
def LOCKB(n): return n * CORE + 6
def site_of(pc):
    "the take pc of the lock code this pc is in, if it holds a ticket"
    for a in TAKES:
        if a + 1 <= pc <= a + 20: return a
    if PTAKE + 1 <= pc <= PTAKE + 28: return PTAKE
    return None
def lk(c):
    return (L_(c, 'q'), L_(c, 'pk'), L_(c, 'ps')) if 129 <= c['pc'] <= 160 else \
           (L_(c, 'eq'), L_(c, 'ek'), L_(c, 'es'))
def spinning(c):
    a = site_of(c['pc'])
    return a is not None and c['pc'] <= a + 5
def notice(c):
    "steps for a spinner whose ticket is being served to see it"
    a = site_of(c['pc']); o = c['pc'] - a; _, tk, sv = lk(c)
    if o == 1: return 2
    if o == 2: return 1 if sv == tk else 5
    if o == 3: return 4
    if o == 4: return 3
    return 2 if sv == tk else 6
def rk_sec(c):
    "steps left in the lock section, the release included"
    pc = c['pc']; a = site_of(pc)
    if a != PTAKE: return a + 21 - pc
    pp = L_(c, 'pp'); lv = 8 * max(0, 4 - pp)
    if pc == 136: return 47
    if pc == 137: return 46
    if pc == 138: return 13 + lv
    if pc == 139: return 12 + lv
    if pc == 140: return 11 + lv
    if pc == 141: return 10 + lv
    if pc == 142: return 17
    if pc == 143: return 16
    if pc == 144: return 15
    if pc == 145: return 15 + 8 * max(0, 3 - pp)
    if pc == 146: return 14 + lv
    return 159 - pc
def rk_owner(c):
    a = site_of(c['pc'])
    if c['pc'] >= a + 6: return rk_sec(c)
    return notice(c) + (47 if a == PTAKE else 15)
def turn(s, c):
    q, tk, _ = lk(c)
    return gget(s['g'], ('lk_owner', q)) == tk
def wlen(s, n, start):
    "the length of the wake chain from `start`, pending links read off their pushers"
    g = s['g']; x = start; out = 0
    while x != 0:
        out += 1
        if out > 40: raise Bad('wake chain loops')
        nx = gget(g, ('wnext', x))
        if nx == PENDING:
            ls = [k for k in range(n) if linking(s['cpu'][k], x)]
            if len(ls) != 1: raise Bad(f'pending link of {x} has linkers {ls}')
            nx = L_(s['cpu'][ls[0]], 'wp')
        x = nx
    return out
def mu(s, n, d):
    g = s['g']; c = s['cpu'][d]; pc = c['pc']
    LK = LOCKB(n); nC = n * CORE
    sp = spinning(c); tn = sp and turn(s, c)
    nt = (notice(c) if tn else 6) if sp else 0
    wait = 0
    if sp and not tn:
        q, tk, _ = lk(c); o = gget(g, ('lk_owner', q))
        for j in range(n):
            cj = s['cpu'][j]
            if site_of(cj['pc']) is not None:
                qj, tj, _ = lk(cj)
                if qj == q and tj < tk:
                    wait += rk_owner(cj) if tj == o else CORE
    F = 56 + LK
    b168 = 25 + F
    RB = 64 + nC
    b118 = b168 + 5 * RB + 10
    TB = 41 + nC
    T0 = 4 + b118                       # the remainder left and the call for the next pass
    if 193 <= pc <= 248:
        if pc <= 215: base = 249 - pc + LK
        elif pc <= 220: base = 28 + nt
        else: base = 249 - pc
    elif 168 <= pc <= 192:
        base = 193 - pc + F
    elif 127 <= pc <= 167:
        lim = L_(c, 'lim'); rnd = L_(c, 'rnd')
        if pc == 127: base = b168 + max(0, lim - rnd) * RB + 1
        elif pc >= 162:
            base = b168 + max(0, lim - rnd) * RB + {162: 5, 163: 4, 164: 3, 165: 4, 166: 3, 167: 2}[pc]
        else:
            if pc <= 130: r = 192 + nC - pc
            elif pc <= 135: r = 55 + nt
            elif pc <= 158: r = 8 + rk_sec(c)
            else: r = 167 - pc
            base = b168 + max(0, lim - rnd - 1) * RB + r
    elif 118 <= pc <= 126:
        base = b168 + 5 * RB + 1 + 127 - pc
    elif LOOP <= pc <= LOOP + 37:
        # a trip a thread, at most the batch: the count `wi` says how many are left
        K = max(0, BATCH - L_(c, 'wi'))
        if pc in (76, 113): base = K * TB + (1 if pc == 76 else 2) + T0
        else:
            if pc <= 80:
                if gget(g, ('wnext', L_(c, 'wc'))) == PENDING: r = 6
                elif pc == 77: r = 2
                elif pc == 79: r = 3
                elif pc == 78: r = 4 if L_(c, 'wn') == PENDING else 1
                else: r = 5 if L_(c, 'wn') == PENDING else 2
                r += 34 + nC
            elif pc <= 89: r = 26 + nC + 89 - pc
            elif pc <= 94: r = 19 + nt
            else: r = 114 - pc
            base = max(0, K - 1) * TB + r + 1 + T0
    elif 114 <= pc <= 117:
        base = 118 - pc + b118
    else:
        assert 70 <= pc <= 75
        base = DRAIN_BATCH * TB + 77 - pc + T0
    return base + wait
def SCHED_MAX(n):
    nC = n * CORE
    return DRAIN_BATCH * (41 + nC) + 11 + (25 + 56 + LOCKB(n)) + 5 * (64 + nC) + 10
def awaited(s, n, d):
    c = s['cpu'][d]; pc = c['pc']
    if spinning(c) and not turn(s, c):
        q, tk, _ = lk(c); o = gget(s['g'], ('lk_owner', q))
        return [j for j in range(n) if site_of(s['cpu'][j]['pc']) is not None and
                lk(s['cpu'][j])[0] == q and lk(s['cpu'][j])[1] == o]
    if 77 <= pc <= 80 and gget(s['g'], ('wnext', L_(c, 'wc'))) == PENDING:
        return [j for j in range(n) if linking(s['cpu'][j], L_(c, 'wc'))]
    return [d]
def in_sched(c): return 70 <= c['pc'] <= 248
def live_before(s, n):
    out = {}
    for d in range(n):
        c = s['cpu'][d]
        if in_sched(c):
            aw = awaited(s, n, d)
            if len(aw) != 1: raise Bad(f'liveness: cpu {d} pc {c["pc"]} awaits {aw}')
            m = mu(s, n, d)
            if c['pc'] == 70 and m > SCHED_MAX(n):
                raise Bad(f'liveness: cpu {d} enters with {m} > {SCHED_MAX(n)}')
            if 122 <= c['pc'] <= 167 and L_(c, 'lim') > 5: raise Bad('liveness: lim')
            out[d] = (m, aw[0], c['pc'])
    return out
def live_after(s, n, k, before):
    for d, (m, aw, pc) in before.items():
        c = s['cpu'][d]
        if not in_sched(c):
            continue
        m2 = mu(s, n, d)
        if m2 > m or (k == aw and m2 >= m):
            raise Bad(f'liveness: cpu {d} at {pc} awaiting {aw}: step of {k} took {m} to {m2} (pc {c["pc"]})')
        if k != aw and awaited(s, n, d) != [aw]:
            raise Bad(f'liveness: cpu {d} at {pc} awaited {aw}, a step of {k} changed it')

# ---------------------------------------------------------------------
# The drain in batches (PLAN.md, X12b): every thread put on a wake
# list is still made runnable, and within how many passes. A pass of
# CPU d begins at the remainder's exchange (TAKE_REST). Counted for
# each listed thread: the passes its list's CPU begins from the
# thread's push to the store that makes it RUNNABLE, that last pass
# included. The bound: the remainder at the push is drained first, at
# most T - 1 threads, BATCH a pass; the next pass takes the list, at
# most T threads with the thread among them, BATCH a pass. T is the
# number of threads that can be on a wake list (the workers here; the
# kernel's is THREADS_MAX).
def ceil_div(a, b): return -(-a // b)
def PASSES_MAX(T, B): return ceil_div(T - 1, B) + ceil_div(T, B)
LISTED = {}                 # thread -> [its list's CPU, passes begun since its push]
BATCHES = {'passes': 0, 'left': 0, 'longest': 0, 'most': 0, 'drained': 0, 'rearm': 0}
def passes_before(s, n, k, pc):
    c = s['cpu'][k]
    if pc == PUSH:
        LISTED[L_(c, 't')] = [L_(c, 'd'), 0, False]
    elif pc == DRAIN:
        for t, e in LISTED.items():
            if e[0] == k: e[2] = True            # taken with its list (if it is linked in)
    elif pc == TAKE_REST:
        BATCHES['passes'] += 1
        for t, e in LISTED.items():
            if e[0] == k:
                e[1] += 1
                if e[1] > PASSES_MAX(NWORK, BATCH):
                    raise Bad(f'batches: {t} on cpu {k}\'s list through {e[1]} passes, '
                              f'more than {PASSES_MAX(NWORK, BATCH)}')
    elif pc == STATE_STORE[1]:
        t = L_(c, 'wc')
        if t not in LISTED or LISTED[t][0] != k:
            raise Bad(f'batches: cpu {k} drains {t}, listed {LISTED.get(t)}')
        BATCHES['most'] = max(BATCHES['most'], LISTED.pop(t)[1])
        BATCHES['drained'] += 1
        if L_(c, 'wi') >= BATCH:
            raise Bad(f'batches: cpu {k} makes a thread runnable with the count at {L_(c, "wi")}')
    elif pc == LEAVE:
        m = wlen(s, n, L_(c, 'wc'))
        if m:
            BATCHES['left'] += 1; BATCHES['longest'] = max(BATCHES['longest'], m)
        elif L_(c, 'wr') == 0 and LISTED and any(e[0] == k and e[2] for e in LISTED.values()):
            raise Bad(f'batches: cpu {k} took its list and leaves a thread of it behind')
        if gget(s['g'], ('whead', MAX_CPUS + k)) != 0:
            raise Bad(f'batches: cpu {k} stores a remainder over one')
    elif pc == REARM:
        BATCHES['rearm'] += 1
        if gget(s['g'], ('whead', MAX_CPUS + k)) == 0 and L_(c, 'wr') == 0:
            raise Bad(f'batches: cpu {k} asks for a pass with no remainder and its list taken')
def passes_after(s, n):
    "every thread on a wake list, a remainder or a drainer's chain is one the count follows"
    on = set()
    for d in WHEADS:
        on |= set(wchain(s, n, gget(s['g'], ('whead', d))))
    for k in range(n):
        on |= set(wchain(s, n, droot(s['cpu'][k])))
    if on != set(LISTED):
        raise Bad(f'batches: listed {sorted(on)}, counted {sorted(LISTED)}')
    for k in range(n):
        # outside the drain the chain a CPU has taken is its remainder's word's
        c = s['cpu'][k]
        if not (TAKE_REST < c['pc'] <= LEAVE) and droot(c) != 0:
            raise Bad(f'batches: cpu {k} pc {c["pc"]} holds a chain outside the drain')
        if TAKE_REST < c['pc'] <= LEAVE and gget(s['g'], ('whead', MAX_CPUS + k)) != 0:
            raise Bad(f'batches: cpu {k} pc {c["pc"]} inside the drain with a remainder stored')

MORE = find(lambda i: i[0] == '.choose' and i[1] == 'more')
KIND = find(lambda i: i[0] == '.choose' and i[1] == 'kind')
DEST = find(lambda i: i[0] == '.choose' and i[1] == 'd')

def one_run(seed, n, steps):
    LISTED.clear()
    rnd = random.Random(seed)
    # A storm of wakes, every other run: arrivals keep coming, most of them
    # pushes onto CPU 0's list, and a CPU about to begin a pass is held
    # back, so that lists grow past the batch and passes leave remainders.
    storm = seed % 2 == 1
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
        elif storm and pc == TAKE_REST and n > 1 and rnd.random() < 0.1:
            stall[k] = rnd.randrange(200, 1500)   # held back before a pass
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
                if storm and pc in MORE and rnd.random() < 0.7: v = 1     # another arrival
                if storm and pc in KIND and rnd.random() < 0.7: v = 1     # a push
                if storm and pc in DEST and rnd.random() < 0.8: v = 0     # onto CPU 0's list
            v_last[0] = v
            before = live_before(s, n)
            passes_before(s, n, k, pc)
            exec1(s, k, v)
            passes_after(s, n)
            live_after(s, n, k, before)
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
    # a theorem about batches is about nothing if no pass leaves a remainder
    assert 0 < BATCHES['left'] <= BATCHES['rearm'], BATCHES
    assert BATCHES['most'] > 1, BATCHES
    print(f'{runs} runs, {N} instructions, {switches} switches, longest lock section '
          f'{SECTION[0]} steps: every check held')
    print(f'batches of {BATCH}: {BATCHES["passes"]} passes, {BATCHES["drained"]} threads made '
          f'runnable, {BATCHES["left"]} passes left a remainder (longest {BATCHES["longest"]}), '
          f'a listed thread runnable within {BATCHES["most"]} passes '
          f'(bound {PASSES_MAX(NWORK, BATCH)})')

if __name__ == '__main__':
    main()
