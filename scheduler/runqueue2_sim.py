# Copyright 2026 Pebblebed Management Company, LLC.
# The doubly linked run queue and the requeue, on executions
# (scheduler/runqueue2.lean; PLAN.md, "Lending", (d); HACKING.md: check
# an invariant on executions before proving it). The program is read
# from runqueue2.lean's prog_eq and run by model/Sem.lean's semantics,
# transliterated. After every step, of every queue with no CPU inside
# its lock section:
#   - each level's list, followed from its head through qnext, ends,
#     holds no thread twice, and no thread is on two lists;
#   - qprev mirrors qnext: 0 at the head, the predecessor elsewhere;
#   - a non-empty list's tail word is its last thread;
#   - a thread on a list has qof = its queue + 1 and qlv = its level,
#     and is RUNNABLE; a thread whose qof names the queue is on it;
# and of every queue: at most one CPU is inside its lock section, and
# a CPU leaves a section within SECTION_MAX of its own steps (the
# largest seen is printed: the bound to prove).
# Of every requeue: one that is about to release after its insert has
# its thread on the list of the level asked, once; the four outcomes
# are counted (moved; already at the level; on no list at the first
# read; left the queue between the first read and the lock), and the
# run fails if one of them never happened.
# And after every step, on every queue busy or not, each clause of
# the invariant scheduler/runqueue2_inv.lean states (inv, below, under
# the Lean names), with the statements Requeued and BlockedNowhere.
# Random interleavings of 1 to 4 CPUs over six threads and three
# queues, a CPU now and then stalled for hundreds of steps. From the
# repository root:
#   python3 scheduler/runqueue2_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'runqueue2.lean')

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
    return prog

PROG = load_prog()
N = len(PROG)
assert N == 143, N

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
    raise ValueError(k)

def ref(c, r):
    assert r[0] == 'Ref.at'
    return (r[1], ev(c, r[2]))

def gget(g, k): return g.get(k, 0)

class Bad(Exception):
    pass

def exec1(s, k, v):
    g, c = s['g'], s['cpu'][k]
    ins = PROG[c['pc']]
    h = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = gget(g, ref(c, ins[2]))
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = gget(g, r); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        r = ref(c, ins[2]); old = gget(g, r)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def L_(c, x): return c['l'].get(x, 0)

NPRIO, NQ, NT = 4, 3, 6
RUNNABLE = 2

def in_crit(c):
    """Inside its queue's lock section: from the spin's exit to the
    serve. The requeue's (19 to 59, with its two early serves), the
    pick's, the enqueue's."""
    pc = c['pc']
    return 19 <= pc <= 21 or 26 <= pc <= 28 or 33 <= pc <= 59 or 81 <= pc <= 103 or 125 <= pc <= 139

def chain(g, i):
    out = []; t = gget(g, ('qhead', i))
    while t != 0:
        if t in out or len(out) > NT:
            raise Bad(f'list {i}: not a list: {out} then {t}')
        out.append(t); t = gget(g, ('qnext', t))
    return out

def check(s, n):
    g = s['g']
    busy = {}
    for k in range(n):
        c = s['cpu'][k]
        if in_crit(c):
            q = L_(c, 'q')
            if q in busy:
                raise Bad(f'queue {q}: cpus {busy[q]} and {k} both inside')
            busy[q] = k
    seen = {}
    for q in range(NQ):
        if q in busy:
            continue
        for p in range(NPRIO):
            i = q * NPRIO + p
            L = chain(g, i)
            prev = 0
            for t in L:
                if t in seen:
                    raise Bad(f'thread {t} on lists {seen[t]} and {i}')
                seen[t] = i
                if gget(g, ('qprev', t)) != prev:
                    raise Bad(f'list {i}: qprev[{t}] = {gget(g, ("qprev", t))}, not {prev}')
                if gget(g, ('qof', t)) != q + 1 or gget(g, ('qlv', t)) != p:
                    raise Bad(f'list {i}: thread {t} says queue {gget(g, ("qof", t))} level {gget(g, ("qlv", t))}')
                if gget(g, ('state', t)) != RUNNABLE:
                    raise Bad(f'list {i}: thread {t} in state {gget(g, ("state", t))}')
                prev = t
            if L and gget(g, ('qtail', i)) != L[-1]:
                raise Bad(f'list {i}: tail {gget(g, ("qtail", i))}, last {L[-1]}')
        for t in range(1, NT + 1):
            if gget(g, ('qof', t)) == q + 1 and seen.get(t, -1) // NPRIO != q:
                raise Bad(f'thread {t} says queue {q} and is on none of its lists')

# The invariant as scheduler/runqueue2_inv.lean states it, clause by
# clause under the Lean names. The witness Q is the forward chain of
# every list, which is exact after every step (each body changes it
# with one store); what lags behind it is named by a role of the CPU
# that owes the store.
BLOCKED, RUNNING, WAKING = 0, 1, 3

def rg(pc, a, b): return a <= pc <= b

def holding(c):
    pc = c['pc']
    return rg(pc, 14, 21) or rg(pc, 26, 28) or rg(pc, 33, 59) or rg(pc, 76, 103) or rg(pc, 120, 139)
def fresh_sv(c): return c['pc'] in (15, 18, 77, 80, 121, 124)
def arr(c):
    pc = c['pc']
    return (pc == 68 and L_(c, 'old') == BLOCKED) or pc == 69 or (pc in (70, 72) and L_(c, 'mode') == 1)
def popped(c): return L_(c, 't') != 0 and rg(c['pc'], 95, 101)
def run(c):
    pc = c['pc']
    return L_(c, 't') != 0 and (rg(pc, 102, 109) or (pc in (110, 113) and L_(c, 'mode') == 1) or pc == 111)
def pre(c): return c['pc'] == 115 and L_(c, 'mode') == 1
def enq(c): return rg(c['pc'], 116, 138)
def own(c): return arr(c) or popped(c) or run(c) or pre(c) or enq(c)
def ins_done(c): return c['pc'] in (131, 135, 136, 137, 138)
def moving(c):
    pc = c['pc']
    return pc == 39 or rg(pc, 41, 51) or rg(pc, 53, 55)
def linking(c): return c['pc'] in (131, 135, 136, 137, 52, 56, 57, 58)
def unlinked(c):
    pc = c['pc']
    return rg(pc, 95, 98) or pc == 39 or rg(pc, 41, 45)
def stale(c):
    pc = c['pc']
    return pc in (131, 135, 52, 56, 42) or (pc in (39, 41) and L_(c, 'nx') == 0)
def prev_stale(c): return c['pc'] in (39, 41, 44, 95, 96)

def empty_below(g, q, m): return all(gget(g, ('qhead', q * NPRIO + x)) == 0 for x in range(m))
def found(g, c):
    return (L_(c, 't') != 0 and L_(c, 'p') == NPRIO and L_(c, 'lvl') < NPRIO
            and L_(c, 'i') == L_(c, 'q') * NPRIO + L_(c, 'lvl')
            and gget(g, ('qhead', L_(c, 'i'))) == L_(c, 't') and empty_below(g, L_(c, 'q'), L_(c, 'lvl')))
def not_found(g, c):
    return L_(c, 't') == 0 and L_(c, 'p') <= NPRIO and empty_below(g, L_(c, 'q'), L_(c, 'p'))

def cpu_ok(g, Q, c):
    pc = c['pc']; l = lambda x: L_(c, x)
    t, q, p, i, lv, nx, pv = l('t'), l('q'), l('p'), l('i'), l('lv'), l('nx'), l('pv')
    G = lambda a, k: gget(g, (a, k))
    Qi = Q.get(i, [])
    last = Qi[-1] if Qi else None
    def gap():
        return any((Qi[k - 1] if k else 0) == pv and (Qi[k] if k < len(Qi) else 0) == nx
                   for k in range(len(Qi) + 1))
    cl = [
        ('dead', True, lambda: pc not in (10, 25, 32)),
        ('mode63', pc == 63, lambda: l('mode') == 0),
        ('t4', pc in (4, 66), lambda: t < NT),
        ('t5', rg(pc, 5, 61) or rg(pc, 67, 72), lambda: 1 <= t),
        ('pRq', rg(pc, 6, 61), lambda: p < NPRIO),
        ('on20', pc == 20 and l('on') == q + 1, lambda: G('qof', t) == q + 1),
        ('ofRq', rg(pc, 26, 28) or rg(pc, 33, 45), lambda: G('qof', t) == q + 1),
        ('lv27', pc in (27, 34), lambda: lv == G('qlv', t)),
        ('same', pc == 28, lambda: G('qlv', t) == p),
        ('iRm', rg(pc, 35, 45), lambda: i == q * NPRIO + lv and lv < NPRIO),
        ('inRm', rg(pc, 35, 38) or pc == 40, lambda: t in Qi),
        ('pvRm', pc in (36, 37, 38, 40), lambda: pv == G('qprev', t)),
        ('nxRm', pc in (37, 38, 40), lambda: nx == G('qnext', t)),
        ('pv38', pc == 38, lambda: pv == 0),
        ('pv40', pc == 40, lambda: pv != 0),
        ('gap', pc in (39, 41, 42, 44), gap),
        ('nx42', pc == 42, lambda: nx == 0),
        ('nx44', pc == 44, lambda: nx != 0),
        ('of0', rg(pc, 46, 58) or pc == 131 or rg(pc, 135, 137), lambda: G('qof', t) == 0),
        ('t49', pc == 115 and l('mode') == 1, lambda: t != 0),
        ('tEnq', rg(pc, 116, 138), lambda: t != 0),
        ('tRun', rg(pc, 106, 113), lambda: t != 0),
        ('s21', pc in (83, 91), lambda: not_found(g, c) or found(g, c)),
        ('s22', pc == 84, lambda: not_found(g, c) and p < NPRIO),
        ('s23', pc == 85, lambda: not_found(g, c) and p < NPRIO and i == q * NPRIO + p),
        ('s24', pc in (86, 87), lambda: p < NPRIO and i == q * NPRIO + p and G('qhead', i) == t
                                         and empty_below(g, q, p)),
        ('s25', pc == 87, lambda: t != 0),
        ('s26', pc == 88, lambda: t != 0 and l('lvl') == p and p < NPRIO and i == q * NPRIO + l('lvl')
                                  and G('qhead', i) == t and empty_below(g, q, l('lvl'))),
        ('s27', pc == 89, lambda: found(g, c)),
        ('s28', pc == 90, lambda: t == 0 and p < NPRIO and empty_below(g, q, p + 1)),
        ('s30', pc == 92, lambda: t == 0 or found(g, c)),
        ('s31', pc == 93, lambda: found(g, c)),
        ('s32', pc == 94, lambda: found(g, c) and nx == G('qnext', t)),
        ('nx95', pc in (95, 96), lambda: G('qhead', i) == nx),
        ('nx96', pc == 96, lambda: nx != 0),
        ('iPop', pc in (95, 96), lambda: i == q * NPRIO + l('lvl') and l('lvl') < NPRIO),
        ('ofPop', rg(pc, 95, 98), lambda: G('qof', t) == q + 1),
        ('tPop', rg(pc, 95, 99) or pc == 101, lambda: t != 0),
        ('old102', pc == 102, lambda: l('old') == RUNNABLE),
        ('p82', pc == 82, lambda: p == 0),
        ('pIns', rg(pc, 117, 138), lambda: p < NPRIO),
        ('iIns', rg(pc, 126, 138) or rg(pc, 47, 59), lambda: i == q * NPRIO + p),
        ('next0', rg(pc, 127, 138) or rg(pc, 48, 58), lambda: G('qnext', t) == 0),
        ('hh', pc in (128, 49), lambda: l('hh') == G('qhead', i)),
        ('head0', pc in (129, 130, 50, 51), lambda: G('qhead', i) == 0),
        ('prev0', pc in (130, 51), lambda: G('qprev', t) == 0),
        ('headNe', pc in (132, 133, 134, 53, 54, 55), lambda: G('qhead', i) != 0),
        ('tl', pc in (133, 134, 54, 55), lambda: l('tl') == G('qtail', i)),
        ('prevTl', pc in (134, 55), lambda: G('qprev', t) == l('tl')),
        ('last', pc in (131, 135, 136, 137, 138, 52, 56, 57, 58, 59), lambda: last == t),
        ('lvIns', pc in (137, 58), lambda: G('qlv', t) == p),
    ]
    for name, when, what in cl:
        if when and not what():
            raise Bad(f'CpuOK.{name} fails at pc {pc}: locals {c["l"]}')

def inv(s, n):
    g = s['g']; cpus = s['cpu'][:n]
    G = lambda a, k: gget(g, (a, k))
    Q = {i: chain(g, i) for i in range(NQ * NPRIO)}
    where = {}
    for i, L in Q.items():
        for t in L:
            if t in where: raise Bad(f'QOK.disj: thread {t} on lists {where[t]} and {i}')
            where[t] = i
    T = lambda c: L_(c, 't')
    for i, L in Q.items():
        if L and not any(stale(c) and L_(c, 'i') == i for c in cpus) and G('qtail', i) != L[-1]:
            raise Bad(f'QOK.tail: list {i}')
        for k, b in enumerate(L):
            if not any(prev_stale(c) and L_(c, 'nx') == b for c in cpus) \
               and G('qprev', b) != (L[k - 1] if k else 0):
                raise Bad(f'QOK.mirror: list {i} thread {b}')
            if not any(linking(c) and T(c) == b for c in cpus) \
               and (G('qof', b), G('qlv', b)) != (i // NPRIO + 1, i % NPRIO):
                raise Bad(f'QOK.memOf: list {i} thread {b}')
            if not any(ins_done(c) and T(c) == b for c in cpus):
                if G('state', b) != RUNNABLE or any(own(c) and T(c) == b for c in cpus):
                    raise Bad(f'QOK.memS: list {i} thread {b}')
    for t in range(0, NT + 2):
        if G('qof', t) != 0 and not any(unlinked(c) and T(c) == t for c in cpus):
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
        if c['pc'] in (28, 59):
            i = L_(c, 'q') * NPRIO + L_(c, 'p')
            if not (t in Q[i] and G('qof', t) == L_(c, 'q') + 1 and G('qlv', t) == L_(c, 'p')
                    and G('state', t) == RUNNABLE):
                raise Bad(f'Requeued: cpu {a}')
        st = G('state', t)
        if arr(c) and st != WAKING: raise Bad(f'RoleOK arr: cpu {a}')
        if popped(c) and st != RUNNABLE: raise Bad(f'RoleOK popped: cpu {a}')
        if run(c) and st != RUNNING: raise Bad(f'RoleOK run: cpu {a}')
        if (pre(c) or enq(c)) and st not in (WAKING, RUNNING): raise Bad(f'RoleOK enq: cpu {a}')
        if moving(c) and st != RUNNABLE: raise Bad(f'RoleOK moving: cpu {a}')
        q = L_(c, 'q'); o, nx = G('lk_owner', q), G('lk_next', q)
        if holding(c) and not (o <= L_(c, 'tk') < nx): raise Bad(f'LockCpu holding: cpu {a}')
        if fresh_sv(c) and not L_(c, 'sv') <= o: raise Bad(f'LockCpu freshSv: cpu {a}')
        if in_crit(c) and L_(c, 'tk') != o: raise Bad(f'LockCpu inCrit: cpu {a}')
        for b, d in enumerate(cpus):
            if a == b: continue
            if own(c) and own(d) and t == T(d): raise Bad(f'Inv.ownU: cpus {a} {b}')
            if moving(c) and own(d) and t == T(d): raise Bad(f'Inv.movO: cpus {a} {b}')
            if moving(c) and moving(d) and t == T(d): raise Bad(f'Inv.movU: cpus {a} {b}')
            if holding(c) and holding(d) and q == L_(d, 'q') and L_(c, 'tk') == L_(d, 'tk'):
                raise Bad(f'LockInv tickets: cpus {a} {b}')
    for q in range(NQ + 1):
        if G('lk_owner', q) > G('lk_next', q): raise Bad(f'LockInv: lock {q}')
    for t in range(1, NT + 1):
        if G('state', t) == BLOCKED and (t in where or any((own(c) or moving(c)) and T(c) == t for c in cpus)):
            raise Bad(f'BlockedNowhere: thread {t}')

def one_run(seed, n, steps, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)]}
    stall = [0] * n
    insec = [0] * n
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        c = s['cpu'][k]; pc = c['pc']
        if rnd.random() < 0.002:
            stall[k] = rnd.randrange(50, 600)
        elif pc in (7, 11, 12, 13) and rnd.random() < 0.3:
            stall[k] = rnd.randrange(5, 200)      # between the requeue's two reads of qof
        if stall[k]:
            continue
        try:
            ins = PROG[pc]
            v = rnd.randrange(0, 1 << 20)
            if ins[0] == '.choose':
                b = ev(c, ins[2])
                v = v % {64: NT, 16: NQ}.get(b, b)
            if pc == 59:                          # the requeue's release after its insert
                i = L_(c, 'q') * NPRIO + L_(c, 'p')
                if chain(s['g'], i).count(L_(c, 't')) != 1:
                    raise Bad(f'requeue: thread {L_(c, "t")} not on list {i} once')
                stats['moved'] += 1
            elif pc == 8: stats['off'] += 1
            elif pc == 21: stats['left'] += 1
            elif pc == 28: stats['same'] += 1
            exec1(s, k, v)
            if in_crit(s['cpu'][k]):
                insec[k] += 1
                stats['section'] = max(stats['section'], insec[k])
            else:
                insec[k] = 0
            check(s, n)
            inv(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step} cpu {k} pc {pc}: {e}')

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    stats = {'moved': 0, 'same': 0, 'off': 0, 'left': 0, 'section': 0}
    for r in range(runs):
        one_run(3000 + r, (1, 2, 3, 4, 4, 3, 4, 4)[r % 8], 60000, stats)
    if runs >= 8 and 0 in stats.values():
        raise Bad(f'an outcome the checks are about never happened: {stats}')
    print(f'{runs} runs, {N} instructions: {stats["moved"]} requeues moved a thread, '
          f'{stats["same"]} found it at the level, {stats["off"]} found it on no list, '
          f'{stats["left"]} lost it between the read and the lock; longest section '
          f'{stats["section"]} steps: every check held')

if __name__ == '__main__':
    main()
