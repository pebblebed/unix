# Copyright 2026 Pebblebed Management Company, LLC.
# The run queue that reads a thread's level under its lock, on
# executions (scheduler/runqueue3.lean; PLAN.md, G8's list (c), G8o;
# HACKING.md: check an invariant on executions before proving it).
#
# A thread's effective level is its base (prio) or a better level
# lent to it: the first level below the base at which its two lending
# counts differ (concurrency/lend.lean's `best`). The counts move by
# one atomic add each, under chain locks the run queue knows nothing
# of, and after each move the mover calls lend_changed.
#
# Two programs are run. The mend is runqueue3.lean's listing, read
# from its prog_eq and run by model/Sem.lean's semantics,
# transliterated; with --tso by model/TSO.lean's (a plain store waits
# in its CPU's buffer; a load reads its own buffer first; fetch-add,
# compare-and-swap and exchange drain it), every check then being of
# memory with the buffers drained. The present text (--old) is
# runqueue2.lean's listing with the level read where the kernel's
# callers read it before G8r took lending out (dbc22b7: lend_changed
# is sched_requeue(t, lend_epri(t, t->prio)); sched_enqueue_home
# passes lend_epri(t, t->prio)): the scan before the queue's lock is
# taken, here in one step at the listing's choice of `p`.
#
# Checked after every step:
#   - LentQueued: a thread whose qof names a queue stands at the
#     level its base and its counts say now, whenever no CPU is
#     inside a requeue or an enqueue of it (inside: from the count's
#     add to the requeue's return; from the enqueue's exchange of qof
#     to its store of qlv);
#   - of the mend, the invariant behind it (Need implies Pend, below
#     under the names the proof uses), every clause of the list
#     invariant at this listing's pcs (runqueue2_inv.lean's, by the
#     map in runqueue3.lean's header), and that a releaser's CPU is
#     marked: need_resched is 1 from its store to its enqueue.
# Four schedules, each run on both programs; the present text must
# fail the first three and has no mark for the fourth:
#   1. two lenders on different chains: the first reads its level,
#      the second lends better and requeues, the first requeues with
#      the level it read;
#   2. a lender and an enqueue: the enqueue reads its level, the
#      lender lends and finds the thread on no list, the enqueue
#      inserts at the level it read;
#   3. a lender and a requeue in mid-move: the mover has unlinked the
#      thread (the present text clears qof there), the lender finds
#      it on no list, the mover links it at the level it read;
#   4. a releaser: a running thread gives back the level it was lent
#      and a better thread waits on its queue: its CPU must be marked
#      to reschedule, enqueue it at its base and pick the other.
# Mutants of the mend, which must fail (--mutant NAME):
#   plain    the enqueue's exchange of qof a plain store: fails under
#            x86-TSO only, on the second schedule (the store waits in
#            the buffer while the scan reads, and a lender reads qof
#            as 0; --schedules runs it; random runs seldom find it)
#   late     the enqueue's scan before its exchange of qof
#   clear    the removal clears qof, the insert sets it (the present
#            text's bodies under the new requeue)
# Random interleavings of 1 to 4 CPUs over six threads and three
# queues, a CPU now and then stalled for hundreds of steps. From the
# repository root:
#   python3 scheduler/runqueue3_sim.py [runs] [--tso] [--old]
#                                      [--mutant NAME] [--schedules]
import os, re, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))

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

def load_prog(name, length):
    text = open(os.path.join(HERE, name)).read()
    a = text.index('theorem prog_eq')
    prog = []
    for line in text[a:].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1))
        head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog), (m.group(2), len(prog))
        prog.append((head,) + tuple(args))
    assert len(prog) == length, len(prog)
    return prog

NEW = load_prog('runqueue3.lean', 191)
OLD = load_prog('runqueue2.lean', 143)

NPRIO, NQ, NT = 4, 3, 6
BLOCKED, RUNNING, RUNNABLE, WAKING = 0, 1, 2, 3

class Bad(Exception):
    pass

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    if h == '.lt': return ev(c, k[1]) < ev(c, k[2])
    if h == '.and': return evc(c, k[1]) and evc(c, k[2])
    raise ValueError(k)

def ref(c, r):
    assert r[0] == 'Ref.at'
    return (r[1], ev(c, r[2]))

def gget(g, k): return g.get(k, 0)
def L_(c, x): return c['l'].get(x, 0)
def rg(pc, a, b): return a <= pc <= b

# ---- the machine: SC, or x86-TSO with a store buffer a CPU ----

def rd(s, k, r):
    for a, v in reversed(s['buf'][k]):
        if a == r: return v
    return gget(s['g'], r)

def flush1(s, k):
    a, v = s['buf'][k].pop(0); s['g'][a] = v

def drain(s, k):
    while s['buf'][k]: flush1(s, k)

def exec1(prog, s, k, v):
    g, c = s['g'], s['cpu'][k]
    ins = prog[c['pc']]
    h = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = rd(s, k, ref(c, ins[2]))
    elif h == '.store':
        if s['tso']: s['buf'][k].append((ref(c, ins[1]), ev(c, ins[2])))
        else: g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        drain(s, k)
        r = ref(c, ins[2]); old = gget(g, r); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        drain(s, k)
        r = ref(c, ins[2]); old = gget(g, r)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        drain(s, k)
        r = ref(c, ins[2]); old = gget(g, r); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def view(s):
    "memory with every buffer drained, oldest first, CPU by CPU"
    if not any(s['buf']): return s['g']
    g = dict(s['g'])
    for b in s['buf']:
        for a, v in b: g[a] = v
    return g

def new_state(n, tso):
    return {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)],
            'buf': [[] for _ in range(n)], 'tso': tso}

def best(g, t, base):
    for q in range(base):
        if gget(g, ('back', t * NPRIO + q)) != gget(g, ('lent', t * NPRIO + q)):
            return q
    return base

def chain(g, i):
    out = []; t = gget(g, ('qhead', i))
    while t != 0:
        if t in out or len(out) > NT:
            raise Bad(f'list {i}: not a list: {out} then {t}')
        out.append(t); t = gget(g, ('qnext', t))
    return out

# ---- the mend: runqueue3.lean's roles and invariant ----

def holding(c):
    pc = c['pc']
    return rg(pc, 82, 89) or rg(pc, 94, 108) or rg(pc, 113, 143) or rg(pc, 21, 48) or rg(pc, 155, 186)
def fresh_sv(c): return c['pc'] in (83, 86, 22, 25, 156, 159)
def in_crit(c):
    pc = c['pc']
    return rg(pc, 87, 89) or rg(pc, 94, 108) or rg(pc, 113, 143) or rg(pc, 26, 48) or rg(pc, 160, 186)
def arr(c):
    pc = c['pc']
    return (pc == 11 and L_(c, 'old') == BLOCKED) or pc in (12, 13, 14) or (pc in (15, 17) and L_(c, 'mode') == 1)
def popped(c): return L_(c, 't') != 0 and rg(c['pc'], 40, 46)
def run(c):
    pc = c['pc']; m = L_(c, 'mode')
    return L_(c, 't') != 0 and (rg(pc, 47, 57) or pc == 60 or (pc == 61 and m in (1, 3))
                                 or (rg(pc, 63, 70) and m == 3)
                                 or (pc in (71, 72, 73, 149) and L_(c, 'self') == 1))
def pre(c): return c['pc'] in (63, 150, 151) and L_(c, 'mode') == 1
def enq(c): return rg(c['pc'], 152, 185)
def own(c): return arr(c) or popped(c) or run(c) or pre(c) or enq(c)
def ins_done(c): return c['pc'] in (179, 183, 184, 185)
def moving(c):
    pc = c['pc']
    return pc == 119 or rg(pc, 121, 130) or rg(pc, 132, 134)
def linking(c): return c['pc'] in (179, 183, 184, 131, 135, 136)
def publishing(c):
    pc = c['pc']
    return rg(pc, 161, 178) or rg(pc, 180, 182)
def unlinked(c): return rg(c['pc'], 40, 43) or moving(c) or publishing(c)
def stale(c):
    pc = c['pc']
    return pc in (179, 183, 131, 135, 122) or (pc in (119, 121) and L_(c, 'nx') == 0)
def prev_stale(c): return c['pc'] in (119, 121, 124, 40, 41)
def lender(c):
    "past the add of a count of a thread that is not its own"
    pc = c['pc']
    return (pc in (68, 70) and L_(c, 'mode') == 2) or (pc == 71 and L_(c, 'mode') == 2) \
        or (rg(pc, 74, 145) and L_(c, 'self') == 0)

def empty_below(g, q, m): return all(gget(g, ('qhead', q * NPRIO + x)) == 0 for x in range(m))
def found(g, c):
    return (L_(c, 't') != 0 and L_(c, 'p') == NPRIO and L_(c, 'lvl') < NPRIO
            and L_(c, 'i') == L_(c, 'q') * NPRIO + L_(c, 'lvl')
            and gget(g, ('qhead', L_(c, 'i'))) == L_(c, 't') and empty_below(g, L_(c, 'q'), L_(c, 'lvl')))
def not_found(g, c):
    return L_(c, 't') == 0 and L_(c, 'p') <= NPRIO and empty_below(g, L_(c, 'q'), L_(c, 'p'))

def scan_pcs(pc):
    "the scan's base in this CPU's call, or None: the requeue's (95), the enqueue's (162)"
    if rg(pc, 95, 105): return 95
    if rg(pc, 162, 172): return 162
    return None

def cpu_ok(g, Q, c):
    pc = c['pc']; l = lambda x: L_(c, x)
    t, q, p, i, lv, nx, pv = l('t'), l('q'), l('p'), l('i'), l('lv'), l('nx'), l('pv')
    G = lambda a, k: gget(g, (a, k))
    Qi = Q.get(i, [])
    last = Qi[-1] if Qi else None
    sb = scan_pcs(pc); so = pc - sb if sb is not None else -1
    def gap():
        return any((Qi[k - 1] if k else 0) == pv and (Qi[k] if k < len(Qi) else 0) == nx
                   for k in range(len(Qi) + 1))
    cl = [
        ('dead', True, lambda: pc not in (78, 93, 102, 112, 169)),
        ('mode150', pc == 150, lambda: l('mode') <= 1),
        ('mode3', pc in (6, 15, 17, 55, 59, 61, 63) or rg(pc, 64, 70), lambda: l('mode') <= 3),
        ('m17', pc in (15, 17), lambda: l('mode') <= 1),
        ('m6', pc == 6, lambda: l('mode') == 2),
        ('m55', pc == 55, lambda: l('mode') == 1),
        ('m59', pc == 59, lambda: l('mode') == 0),
        ('plB', pc in (66, 67, 69), lambda: l('pl') < NPRIO),
        ('m64', rg(pc, 64, 70), lambda: 2 <= l('mode')),
        ('selfM', pc == 71, lambda: l('self') + 2 == l('mode') and l('mode') <= 3),
        ('self1', pc in (72, 73), lambda: l('self') == 1),
        ('self0', rg(pc, 74, 148), lambda: l('self') == 0),
        ('selfB', pc == 149, lambda: l('self') <= 1),
        ('t4', pc in (4, 9), lambda: t < NT),
        ('t5', pc in (5, 6) or rg(pc, 10, 17) or rg(pc, 64, 150), lambda: 1 <= t),
        ('t63', pc == 63 and l('mode') > 1, lambda: 1 <= t),
        ('bp13', pc == 13, lambda: l('bp') < NPRIO),
        ('pRq', pc == 101 or rg(pc, 106, 145), lambda: p < NPRIO),
        ('on88', pc == 88 and l('on') == q + 1, lambda: G('qof', t) == q + 1),
        ('ofRq', rg(pc, 94, 108) or rg(pc, 113, 143), lambda: G('qof', t) == q + 1),
        ('ofEnq', rg(pc, 161, 185), lambda: G('qof', t) == q + 1),
        ('bsB', sb is not None, lambda: l('bs') < NPRIO),
        ('sqB', sb is not None and (2 <= so <= 5 or so == 8), lambda: l('sq') < l('bs')),
        ('lv107', pc in (107, 114), lambda: lv == G('qlv', t)),
        ('same', pc == 108, lambda: G('qlv', t) == p),
        ('iRm', rg(pc, 115, 124), lambda: i == q * NPRIO + lv and lv < NPRIO),
        ('inRm', rg(pc, 115, 118) or pc == 120, lambda: t in Qi),
        ('pvRm', pc in (116, 117, 118, 120), lambda: pv == G('qprev', t)),
        ('nxRm', pc in (117, 118, 120), lambda: nx == G('qnext', t)),
        ('pv118', pc == 118, lambda: pv == 0),
        ('pv120', pc == 120, lambda: pv != 0),
        ('gap', pc in (119, 121, 122, 124), gap),
        ('nx122', pc == 122, lambda: nx == 0),
        ('nx124', pc == 124, lambda: nx != 0),
        ('t151', pc in (63, 151) and l('mode') == 1, lambda: t != 0),
        ('tEnq', rg(pc, 152, 185), lambda: t != 0),
        ('tRun', rg(pc, 51, 61), lambda: t != 0),
        ('s21', pc in (28, 36), lambda: not_found(g, c) or found(g, c)),
        ('s22', pc == 29, lambda: not_found(g, c) and p < NPRIO),
        ('s23', pc == 30, lambda: not_found(g, c) and p < NPRIO and i == q * NPRIO + p),
        ('s24', pc in (31, 32), lambda: p < NPRIO and i == q * NPRIO + p and G('qhead', i) == t
                                         and empty_below(g, q, p)),
        ('s25', pc == 32, lambda: t != 0),
        ('s26', pc == 33, lambda: t != 0 and l('lvl') == p and p < NPRIO and i == q * NPRIO + l('lvl')
                                  and G('qhead', i) == t and empty_below(g, q, l('lvl'))),
        ('s27', pc == 34, lambda: found(g, c)),
        ('s28', pc == 35, lambda: t == 0 and p < NPRIO and empty_below(g, q, p + 1)),
        ('s30', pc == 37, lambda: t == 0 or found(g, c)),
        ('s31', pc == 38, lambda: found(g, c)),
        ('s32', pc == 39, lambda: found(g, c) and nx == G('qnext', t)),
        ('nx40', pc in (40, 41), lambda: G('qhead', i) == nx),
        ('nx41', pc == 41, lambda: nx != 0),
        ('iPop', pc in (40, 41), lambda: i == q * NPRIO + l('lvl') and l('lvl') < NPRIO),
        ('ofPop', rg(pc, 40, 43), lambda: G('qof', t) == q + 1),
        ('tPop', rg(pc, 40, 44) or pc == 46, lambda: t != 0),
        ('old47', pc == 47, lambda: l('old') == RUNNABLE),
        ('p27', pc == 27, lambda: p == 0),
        ('pIns', pc == 168 or rg(pc, 173, 185), lambda: p < NPRIO),
        ('iIns', rg(pc, 174, 185) or rg(pc, 126, 143), lambda: i == q * NPRIO + p),
        ('next0', rg(pc, 175, 185) or rg(pc, 127, 136), lambda: G('qnext', t) == 0),
        ('hh', pc in (176, 128), lambda: l('hh') == G('qhead', i)),
        ('head0', pc in (177, 178, 129, 130), lambda: G('qhead', i) == 0),
        ('prev0', pc in (178, 130), lambda: G('qprev', t) == 0),
        ('headNe', pc in (180, 181, 182, 132, 133, 134), lambda: G('qhead', i) != 0),
        ('tl', pc in (181, 182, 133, 134), lambda: l('tl') == G('qtail', i)),
        ('prevTl', pc in (182, 134), lambda: G('qprev', t) == l('tl')),
        ('last', pc in (179, 183, 184, 185, 131, 135, 136) or rg(pc, 137, 143), lambda: last == t),
        ('lvIns', pc == 185 or rg(pc, 137, 143), lambda: G('qlv', t) == p),
    ]
    for name, when, what in cl:
        if when and not what():
            raise Bad(f'CpuOK.{name} fails at pc {pc}: locals {c["l"]}')

def inv(g, cpus):
    G = lambda a, k: gget(g, (a, k))
    Q = {i: chain(g, i) for i in range(NQ * NPRIO)}
    where = {}
    for i, L in Q.items():
        for t in L:
            if t in where: raise Bad(f'QOK.disj: thread {t} on lists {where[t]} and {i}')
            where[t] = i
    T = lambda c: L_(c, 't')
    busy = {}
    for a, c in enumerate(cpus):
        if in_crit(c):
            q = L_(c, 'q')
            if q in busy: raise Bad(f'queue {q}: cpus {busy[q]} and {a} both inside')
            busy[q] = a
    for i, L in Q.items():
        if L and not any(stale(c) and L_(c, 'i') == i for c in cpus) and G('qtail', i) != L[-1]:
            raise Bad(f'QOK.tail: list {i}')
        for k, b in enumerate(L):
            if not any(prev_stale(c) and L_(c, 'nx') == b for c in cpus) \
               and G('qprev', b) != (L[k - 1] if k else 0):
                raise Bad(f'QOK.mirror: list {i} thread {b}')
            if G('qof', b) != i // NPRIO + 1:
                raise Bad(f'QOK.memOf: list {i} thread {b} says queue {G("qof", b)}')
            if not any(linking(c) and T(c) == b for c in cpus) and G('qlv', b) != i % NPRIO:
                raise Bad(f'QOK.memLv: list {i} thread {b}')
            if not any(ins_done(c) and T(c) == b for c in cpus):
                if G('state', b) != RUNNABLE or any(own(c) and T(c) == b for c in cpus):
                    raise Bad(f'QOK.memS: list {i} thread {b}')
    for t in range(0, NT + 2):
        if G('prio', t) >= NPRIO: raise Bad(f'Inv.prio: thread {t}')
        if G('qof', t) != 0 and not any((unlinked(c) or linking(c)) and T(c) == t for c in cpus):
            if not (G('qlv', t) < NPRIO and where.get(t) == (G('qof', t) - 1) * NPRIO + G('qlv', t)):
                raise Bad(f'QOK.ofMem: thread {t}')
        st = G('state', t)
        if st == RUNNABLE and t not in where and not any((popped(c) or moving(c)) and T(c) == t for c in cpus):
            raise Bad(f'QOK.runQ: thread {t}')
        if st in (WAKING, RUNNING) and not any(own(c) and T(c) == t for c in cpus):
            raise Bad(f'Inv.actO: thread {t}')
    for a, c in enumerate(cpus):
        t = T(c)
        if own(c) and not ins_done(c) and t in where: raise Bad(f'QOK.ownNQ: cpu {a}')
        if moving(c) and t in where: raise Bad(f'QOK.movNQ: cpu {a}')
        cpu_ok(g, Q, c)
        if c['pc'] in (108, 143):
            i = L_(c, 'q') * NPRIO + L_(c, 'p')
            if not (t in Q[i] and G('qof', t) == L_(c, 'q') + 1 and G('qlv', t) == L_(c, 'p')
                    and G('state', t) == RUNNABLE):
                raise Bad(f'Requeued: cpu {a}')
        st = G('state', t)
        if arr(c) and st != WAKING: raise Bad(f'RoleOK arr: cpu {a}')
        if popped(c) and st != RUNNABLE: raise Bad(f'RoleOK popped: cpu {a}')
        if run(c) and st != RUNNING: raise Bad(f'RoleOK run: cpu {a} pc {c["pc"]}')
        if (pre(c) or enq(c)) and st not in (WAKING, RUNNING): raise Bad(f'RoleOK enq: cpu {a}')
        if moving(c) and st != RUNNABLE: raise Bad(f'RoleOK moving: cpu {a}')
        q = L_(c, 'q'); o, nx = G('lk_owner', q), G('lk_next', q)
        if holding(c) and not (o <= L_(c, 'tk') < nx): raise Bad(f'LockCpu holding: cpu {a}')
        if fresh_sv(c) and not L_(c, 'sv') <= o: raise Bad(f'LockCpu freshSv: cpu {a}')
        if in_crit(c) and L_(c, 'tk') != o: raise Bad(f'LockCpu inCrit: cpu {a}')
        for b, d in enumerate(cpus):
            if a == b: continue
            if own(c) and own(d) and t == T(d): raise Bad(f'Inv.ownU: cpus {a} {b}')
            if (moving(c) or publishing(c)) and own(d) and not enq(d) and t == T(d):
                raise Bad(f'Inv.movO: cpus {a} {b}')
            if moving(c) and moving(d) and t == T(d): raise Bad(f'Inv.movU: cpus {a} {b}')
            if holding(c) and holding(d) and q == L_(d, 'q') and L_(c, 'tk') == L_(d, 'tk'):
                raise Bad(f'LockInv tickets: cpus {a} {b}')
    for q in range(NQ + 1):
        if G('lk_owner', q) > G('lk_next', q): raise Bad(f'LockInv: lock {q}')
    for t in range(1, NT + 1):
        if G('state', t) == BLOCKED and (t in where or any((own(c) or moving(c)) and T(c) == t for c in cpus)):
            raise Bad(f'BlockedNowhere: thread {t}')

# The level's layer (runqueue3_lent.lean). A CPU inside a lock section
# with thread t, from its entry to its store of qlv (the requeue's 94
# to 107 and 113 to 136, the enqueue's 161 to 184), is `Sound` when
# what its scan has read so far is what memory says now: the levels
# passed have equal counts, a count in hand is the word's, and past
# the scan `p` is the level. A lender outside the section is `Owing`:
# past its add and before its first read of qof; or with a read of qof
# that is still the word; or waiting for the lock of the queue the
# word still names.

def in_phase(c):
    pc = c['pc']
    return rg(pc, 94, 107) or rg(pc, 113, 136) or rg(pc, 161, 184)

def sound(g, c):
    pc = c['pc']; t = L_(c, 't'); base = gget(g, ('prio', t))
    if pc in (94, 161): return True
    sb = scan_pcs(pc)
    if sb is None:
        return L_(c, 'p') == best(g, t, base)
    so = pc - sb; sq = L_(c, 'sq'); bs = L_(c, 'bs')
    eq = lambda q: gget(g, ('back', t * NPRIO + q)) == gget(g, ('lent', t * NPRIO + q))
    if bs != base: return False
    if so == 0: return True                                   # sq = 0 is next
    if not (sq <= bs and all(eq(q) for q in range(sq))): return False
    if so == 1: return True
    if so == 2: return sq < bs
    if so == 3: return L_(c, 'bk') == gget(g, ('back', t * NPRIO + sq))
    if so == 4: return L_(c, 'bk') == gget(g, ('back', t * NPRIO + sq)) and \
                       L_(c, 'ln') == gget(g, ('lent', t * NPRIO + sq))
    if so == 5: return not eq(sq) and sq < bs                 # p = sq is next
    if so == 6: return L_(c, 'p') == best(g, t, base)
    if so == 8: return sq < bs and eq(sq)                     # sq = sq + 1 is next
    if so == 9: return True
    if so == 10: return sq == bs                              # p = bs is next
    return False                                              # 7: dead

def owing(g, c):
    pc = c['pc']; t = L_(c, 't')
    if not lender(c): return False
    if pc in (68, 70, 71, 74): return True
    if pc in (75, 79): return L_(c, 'on') != 0 and L_(c, 'on') == gget(g, ('qof', t))
    if rg(pc, 80, 87): return gget(g, ('qof', t)) == L_(c, 'q') + 1
    if pc == 88: return L_(c, 'on') == L_(c, 'q') + 1
    return False

def inside(c):
    "runqueue3_lent.lean's `inside`"
    pc = c['pc']
    return (pc in (68, 70, 71) and L_(c, 'mode') == 2) or rg(pc, 74, 136) or rg(pc, 161, 184)

def lent_queued(g, cpus):
    for t in range(1, NT + 1):
        base = gget(g, ('prio', t))
        if gget(g, ('qof', t)) != 0 and gget(g, ('qlv', t)) != best(g, t, base) \
           and not any(inside(c) and L_(c, 't') == t for c in cpus):
            raise Bad(f'LentQueued: thread {t} at level {gget(g, ("qlv", t))}, its level is '
                      f'{best(g, t, base)}, and no CPU is inside a requeue or an enqueue of it')

def level_layer(g, cpus):
    for t in range(1, NT + 1):
        base = gget(g, ('prio', t))
        mine = [c for c in cpus if L_(c, 't') == t]
        stale_ = gget(g, ('qof', t)) != 0 and gget(g, ('qlv', t)) != best(g, t, base)
        need = stale_ or any(in_phase(c) and not sound(g, c) for c in mine)
        pend = any(owing(g, c) or (in_phase(c) and sound(g, c)) for c in mine)
        if need and not pend:
            raise Bad(f'Need without Pend: thread {t} qof {gget(g, ("qof", t))} qlv '
                      f'{gget(g, ("qlv", t))} best {best(g, t, base)}')
    lent_queued(g, cpus)

def check_new(s):
    g = view(s); cpus = s['cpu']
    inv(g, cpus)
    level_layer(g, cpus)
    for c in cpus:      # the releaser's mark, in memory once its store has drained
        if c['pc'] in (73, 149) and L_(c, 'self') == 1 and gget(g, ('need_resched', c['id'])) != 1:
            raise Bad(f'a releaser at {c["pc"]} is not marked')

# ---- the present text: runqueue2.lean's listing, the level read
# before the lock (at the listing's choice of p: pcs 5 and 116) ----

BASE_OLD = {t: (t - 1) % NPRIO for t in range(1, NT + 1)}

def old_inside(c):
    "from the count's add (made with the choice of p at 5) to the requeue's return; an enqueue from its read"
    pc = c['pc']
    return rg(pc, 6, 61) or rg(pc, 117, 143)

def check_old(s):
    g = s['g']
    for t in range(1, NT + 1):
        if gget(g, ('qof', t)) != 0 and gget(g, ('qlv', t)) != best(g, t, BASE_OLD[t]) \
           and not any(old_inside(c) and L_(c, 't') == t for c in s['cpu']):
            raise Bad(f'LentQueued: thread {t} at level {gget(g, ("qlv", t))}, its level is '
                      f'{best(g, t, BASE_OLD[t])}, and no CPU is inside a requeue or an enqueue of it')

def old_step(s, k, v, bump=None):
    "one instruction of the present text; at 5 a count of t moves and the level is read, at 116 the level is read"
    c = s['cpu'][k]; pc = c['pc']; g = s['g']
    if pc == 5:
        t = L_(c, 't')
        w, pl = bump if bump is not None else (v % 2, (v >> 1) % NPRIO)
        r = ('lent' if w == 0 else 'back', t * NPRIO + pl); g[r] = gget(g, r) + 1
        c['l']['p'] = best(g, t, BASE_OLD[t]); c['pc'] = 6
    elif pc == 116:
        t = L_(c, 't')
        c['l']['p'] = best(g, t, BASE_OLD[t]); c['pc'] = 117
    else:
        exec1(OLD, s, k, v)

# ---- mutants of the mend ----

def mutant(name):
    P = list(NEW)
    if name == 'plain':
        assert P[160][0] == '.xchg'
        P[160] = ('.store', P[160][2], P[160][3])
    elif name == 'late':
        # the scan (161 to 172) before the exchange: the exchange moves to 172's place
        x = P[160]; P[160:172] = P[161:173]; P[172] = x
        for i in range(160, 172):
            ins = P[i]
            if ins[0] == '.br': P[i] = ('.br', ins[1], ins[2] - 1 if ins[2] != 173 else 172)
            elif ins[0] == '.jmp': P[i] = ('.jmp', ins[1] - 1 if ins[1] != 173 else 172)
    elif name == 'clear':
        # qof cleared when the removal's last store is done, set at the insert's last
        pass
    else:
        raise SystemExit(f'no mutant {name}')
    return P

def exec_mut(name, prog, s, k, v):
    c = s['cpu'][k]; pc = c['pc']
    exec1(prog, s, k, v)
    if name == 'clear':
        t = L_(c, 't'); a = ('qof', t)
        val = None
        if pc in (122, 124): val = 0                      # the removal's last store
        elif pc == 136: val = L_(c, 'q') + 1              # the requeue's insert's last
        if val is not None:
            if s['tso']: s['buf'][k].append((a, val))
            else: s['g'][a] = val

# ---- random runs ----

def one_run(seed, n, steps, stats, tso, mut=None):
    rnd = random.Random(seed)
    s = new_state(n, tso)
    prog = mutant(mut) if mut else NEW
    stall = [0] * n
    insec = [0] * n
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        c = s['cpu'][k]; pc = c['pc']
        if tso and s['buf'][k] and rnd.random() < 0.3:
            flush1(s, k)
            try:
                if not mut: check_new(s)
                else: lent_queued(view(s), s['cpu'])
            except Bad as e:
                raise Bad(f'seed {seed} n {n} step {step} cpu {k} flush: {e}')
            continue
        if rnd.random() < 0.002:
            stall[k] = rnd.randrange(50, 600)
        elif pc in (75, 79, 80, 81, 161, 173, 106, 125) and rnd.random() < 0.3:
            stall[k] = rnd.randrange(5, 200)
        if stall[k]:
            continue
        try:
            ins = prog[pc]
            v = rnd.randrange(0, 1 << 20)
            if ins[0] == '.choose':
                b = ev(c, ins[2])
                v = v % {64: NT, 16: NQ}.get(b, b)
                if pc in (3, 8) and rnd.random() < 0.7: v = v % 2      # crowd two threads
            if pc == 143: stats['moved'] += 1
            elif pc == 76: stats['off'] += 1
            elif pc == 89: stats['left'] += 1
            elif pc == 108: stats['same'] += 1
            elif pc == 72: stats['marked'] += 1
            if mut: exec_mut(mut, prog, s, k, v)
            else: exec1(prog, s, k, v)
            if in_crit(s['cpu'][k]):
                insec[k] += 1
                stats['section'] = max(stats['section'], insec[k])
            else:
                insec[k] = 0
            if not mut: check_new(s)
            else: lent_queued(view(s), s['cpu'])
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step} cpu {k} pc {pc}: {e}')

def old_run(seed, n, steps):
    rnd = random.Random(seed)
    s = new_state(n, False)
    stall = [0] * n
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        c = s['cpu'][k]; pc = c['pc']
        if pc in (6, 7, 11, 12, 46, 117) and rnd.random() < 0.3:
            stall[k] = rnd.randrange(5, 200)
            continue
        ins = OLD[pc]
        v = rnd.randrange(0, 1 << 20)
        if ins[0] == '.choose':
            b = ev(c, ins[2])
            v = v % {64: NT, 16: NQ}.get(b, b)
            if pc in (3, 65) and rnd.random() < 0.7: v = v % 2
        old_step(s, k, v)
        try:
            check_old(s)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step} cpu {k} pc {pc}: {e}')

# ---- the four schedules ----

class Drive:
    "run one CPU to a pc, its choices given by name"
    def __init__(self, old, tso=False, mut=None):
        self.old = old; self.mut = mut
        self.s = new_state(3, tso)
        self.prog = OLD if old else (mutant(mut) if mut else NEW)
    def to(self, k, stop, **ch):
        "step CPU k until its pc is in `stop`"
        stop = (stop,) if isinstance(stop, int) else stop
        for _ in range(2000):
            c = self.s['cpu'][k]; pc = c['pc']
            if pc in stop: return
            ins = self.prog[pc]; v = 0
            if ins[0] == '.choose': v = ch.get(ins[1], NPRIO - 1 if ins[1] == 'lw' else 0)
            if self.old:
                bump = (ch['w'], ch['pl']) if pc == 5 else None
                old_step(self.s, k, v, bump); check_old(self.s)
            else:
                if self.mut: exec_mut(self.mut, self.prog, self.s, k, v)
                else: exec1(self.prog, self.s, k, v)
                if self.mut: lent_queued(view(self.s), self.s['cpu'])
                else: check_new(self.s)
        raise Bad(f'cpu {k} did not reach {stop}: at {self.s["cpu"][k]["pc"]}')
    def settle(self):
        for k in range(3): drain(self.s, k)
        if self.old: check_old(self.s)
        elif self.mut: lent_queued(view(self.s), self.s['cpu'])
        else: check_new(self.s)

def sched_two_lenders(old, **kw):
    "1: T (thread 4: base 3 in both) queued at 3; A lends it 1 and reads; B lends 0 and requeues; A requeues"
    d = Drive(old, **kw); T = 4
    if old:
        d.to(0, 139, op=0, t=T - 1, q=0); d.to(0, 0)       # arrive and enqueue (level read at 116: 3)
        d.to(0, 12, op=2, t=T - 1, w=0, pl=1)              # A: lent[T][1], reads 1, before its lock
        d.to(1, 62, op=2, t=T - 1, w=0, pl=0); d.to(1, 0)  # B: lent[T][0], reads 0, requeues
        d.to(0, 62); d.to(0, 0)                            # A requeues at 1
    else:
        d.to(0, 186, op=0, t=T - 1, bp=3, q=0); d.to(0, 0)
        d.to(0, 80, op=2, t=T - 1, w=0, pl=1)              # A: lent[T][1], has read qof, before its lock
        d.to(1, 149, op=2, t=T - 1, w=0, pl=0); d.to(1, 0)
        d.to(0, 149); d.to(0, 0)
    d.settle()
    return gget(d.s['g'], ('qlv', T))

def sched_lender_enqueue(old, **kw):
    "2: the enqueue of T reads its level; a lender lends 0 and finds T on no list; the enqueue inserts"
    d = Drive(old, **kw); T = 4
    if old:
        d.to(0, 117, op=0, t=T - 1)                        # arrived; level read (3); before the lock
        d.to(1, 62, op=2, t=T - 1, w=0, pl=0); d.to(1, 0)  # the lender: qof is 0, returns 0
        d.to(0, 0, q=0)                                    # the enqueue inserts at 3
    else:
        d.to(0, 173, op=0, t=T - 1, bp=3, q=0)             # exchanged qof, scanned (3), before the insert
        d.to(1, (80, 149), op=2, t=T - 1, w=0, pl=0)       # the lender reads qof: the queue's
        d.to(0, 0)                                         # the enqueue inserts at 3 and releases
        d.to(1, 149); d.to(1, 0)                           # the lender requeues at 0
    d.settle()
    return gget(d.s['g'], ('qlv', T))

def sched_lender_mover(old, **kw):
    "3: A lends T 1 and is in mid-move; B lends 0 and reads qof; A links T at 1"
    d = Drive(old, **kw); T = 4
    if old:
        d.to(0, 139, op=0, t=T - 1, q=0); d.to(0, 0)
        d.to(0, 46, op=2, t=T - 1, w=0, pl=1)              # A: unlinked T, qof cleared
        d.to(1, 62, op=2, t=T - 1, w=0, pl=0); d.to(1, 0)  # B: qof is 0, returns 0
        d.to(0, 62); d.to(0, 0)
    else:
        d.to(0, 186, op=0, t=T - 1, bp=3, q=0); d.to(0, 0)
        d.to(0, 125, op=2, t=T - 1, w=0, pl=1)             # A: unlinked T; qof still names the queue
        d.to(1, 80, op=2, t=T - 1, w=0, pl=0)              # B reads qof, waits for the lock
        d.to(0, 149); d.to(0, 0)
        d.to(1, 149); d.to(1, 0)
    d.settle()
    return gget(d.s['g'], ('qlv', T))

def sched_releaser():
    "4 (the mend): T (base 3) runs lent 0; U (base 1) waits; T gives back: marked, enqueued at 3, U picked"
    d = Drive(False); T, U = 4, 2; s = d.s
    d.to(0, 186, op=0, t=T - 1, bp=3, q=0); d.to(0, 0)                 # T queued at 3
    d.to(1, 149, op=2, t=T - 1, w=0, pl=0); d.to(1, 0)                 # lent 0: requeued at 0
    assert gget(s['g'], ('qlv', T)) == 0
    d.to(0, 52, op=1, q=0)                                             # cpu 0 picks T, runs it
    assert L_(s['cpu'][0], 't') == T
    d.to(1, 186, op=0, t=U - 1, bp=1, q=0); d.to(1, 0)                 # U queued at 1
    own_steps = 0
    d.to(0, 70, b=2, w=1, pl=0)                                        # T gives back level 0
    while s['cpu'][0]['pc'] != 152:
        d.to(0, s['cpu'][0]['pc'] + 1 if s['cpu'][0]['pc'] not in (73, 150) else
             {73: 149, 150: 151}[s['cpu'][0]['pc']])
        own_steps += 1
        if own_steps > RESCHED_OWN: raise Bad('the releaser is not at its enqueue')
    if gget(view(s), ('need_resched', 0)) != 1: raise Bad('the releaser is not marked')
    d.to(0, 0, q=0)
    if gget(s['g'], ('qlv', T)) != 3: raise Bad('the releaser is not queued at its base')
    d.to(1, 47, op=1, q=0)
    if L_(s['cpu'][1], 't') != U: raise Bad('the pick did not take the better thread')
    return own_steps

# From the count's add to the releaser's choice of its queue, its own
# steps: 70 to 73, 149 to 151.
RESCHED_OWN = 7

def schedules(tso):
    names = [('two lenders', sched_two_lenders), ('a lender and an enqueue', sched_lender_enqueue),
             ('a lender and a requeue in mid-move', sched_lender_mover)]
    for name, f in names:
        try:
            lv = f(True)
            raise SystemExit(f'the present text passes "{name}" (level {lv}): the schedule is wrong')
        except Bad as e:
            print(f'present text, {name}: FAILS as it should: {e}')
        lv = f(False, tso=tso)
        if lv != 0: raise Bad(f'the mend, {name}: level {lv}')
        print(f'the mend, {name}: thread 4 at level 0, every check held')
    if any(ins[0] == '.store' and ins[1][1] == 'need_resched' for ins in OLD):
        raise SystemExit('the present text marks: the fourth schedule is wrong')
    print('present text, a releaser: no instruction marks its CPU (and lend_changed is '
          'sched_requeue alone, which returns 0 for a running thread)')
    try:
        lv = sched_lender_enqueue(False, tso=True, mut='plain')
        raise SystemExit(f'the mutant plain passes "a lender and an enqueue" under x86-TSO (level {lv})')
    except Bad as e:
        print(f'mutant plain under x86-TSO, a lender and an enqueue: FAILS as it should: {e}')
    if sched_lender_enqueue(False, tso=True) != 0: raise Bad('the mend under x86-TSO')
    print('the mend under x86-TSO, a lender and an enqueue: thread 4 at level 0')
    k = sched_releaser()
    print(f'the mend, a releaser: marked, at its enqueue in {k} own steps, queued at its base, '
          f'the better thread picked')

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    tso = '--tso' in sys.argv
    mut = sys.argv[sys.argv.index('--mutant') + 1] if '--mutant' in sys.argv else None
    if mut: args = [a for a in args if a != mut]
    runs = int(args[0]) if args else 40
    if '--schedules' in sys.argv:
        schedules(tso); return
    if '--old' in sys.argv:
        for r in range(runs):
            try:
                old_run(5000 + r, (2, 3, 4, 4)[r % 4], 60000)
            except Bad as e:
                print(f'present text: FAILS as it should: {e}'); return
        raise SystemExit(f'present text: {runs} runs and no failure')
    stats = {'moved': 0, 'same': 0, 'off': 0, 'left': 0, 'marked': 0, 'section': 0}
    if mut == 'plain':
        try:
            lv = sched_lender_enqueue(False, tso=True, mut='plain')
        except Bad as e:
            print(f'mutant plain: FAILS as it should: {e}'); return
        raise SystemExit(f'mutant plain passes the second schedule under x86-TSO (level {lv})')
    if mut:
        for r in range(runs):
            try:
                one_run(7000 + r, (2, 3, 4, 4)[r % 4], 60000, stats, tso, mut)
            except Bad as e:
                print(f'mutant {mut}: FAILS as it should: {e}'); return
        raise SystemExit(f'mutant {mut}: {runs} runs and no failure')
    for r in range(runs):
        one_run(3000 + r, (1, 2, 3, 4, 4, 3, 4, 4)[r % 8], 60000, stats, tso)
    if runs >= 8 and 0 in stats.values():
        raise Bad(f'an outcome the checks are about never happened: {stats}')
    print(f'{runs} runs{" under x86-TSO" if tso else ""}, {len(NEW)} instructions: '
          f'{stats["moved"]} requeues moved a thread, {stats["same"]} found it at its level, '
          f'{stats["off"]} found it on no list, {stats["left"]} lost it between the read and the '
          f'lock, {stats["marked"]} releasers marked; longest section {stats["section"]} steps: '
          f'every check held')

if __name__ == '__main__':
    main()
