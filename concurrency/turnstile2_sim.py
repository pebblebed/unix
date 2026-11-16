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
#
# Besides, at every step and of every lock, free or not, the clauses
# of concurrency/turnstile2_inv.lean under their names there
# (`check_inv`): what the words say against the lists while a CPU is
# inside the chain's section, each lag excused by the role that CPU
# plays at its pc (tailStale, prevStale, priStale, enrolling, unlinked,
# cntLow, cntHigh, emptyWin, the thread in transit, the swap). Of the
# order: within a level the sleepers stand in the order they were
# appended (a ghost stamp); at the wake's unlink the thread taken is
# the head of its level and every better level is empty
# (wake_takes_best).
# Run r has (2, 3, 4, 4, 3, 4, 1, 4, 8, 16)[r % 10] agents, sixteen
# NTHREADS since G8k (PLAN.md): `12` passes (2026-11-16, 277 moves).
# From the repository root:
#   python3 concurrency/turnstile2_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'turnstile2.lean')
NPRIO, NLOCKS, NCHAIN = 4, 3, 4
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

PROG = load_prog(); N = len(PROG); assert N == 126, N
# T.2b: the blocker's lend_return right after its exchange on `on`
assert PROG[17][:2] == ('.xchg', '_') and PROG[17][2][1] == 'on' and PROG[18] == ('.prim', 'lend_return')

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
SLEEP_LO, SLEEP_HI = min(SLEEP), max(SLEEP) + 2      # to the thread's own store of RUNNING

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

# ---------------------------------------------------------------------
# The invariant of concurrency/turnstile2_inv.lean, clause by clause.
# The roles are that module's, by pc.
def L_(c, x): return c['l'].get(x, 0)
def at(c, *pcs): return c['pc'] in pcs
def inCrit(c): return 14 <= c['pc'] <= 40 or 48 <= c['pc'] <= 123
def iP(c): return L_(c, 'ts') * NPRIO + L_(c, 'p')
def iQ(c): return L_(c, 'ts') * NPRIO + L_(c, 'q')
def popped_thread(c): return L_(c, 'w') if 81 <= c['pc'] <= 89 else L_(c, 't')
def tailStale(c, i):
    return (iP(c) == i and at(c, 31, 33, 118, 120)) or \
           (iQ(c) == i and L_(c, 'n') == 0 and at(c, 64, 66, 67, 107, 109, 110))
def prevStale(c, b): return b != 0 and L_(c, 'n') == b and at(c, 64, 66, 69, 107, 109, 112)
def priStale(c, x):
    return (L_(c, 'self') == x and at(c, 31, 33, 34)) or (L_(c, 't') == x and at(c, 118, 120, 121))
def enrolling(c, x): return L_(c, 'self') == x and (18 <= c['pc'] <= 30 or c['pc'] == 32)
MOVING = (107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119)
def moving(c, x): return L_(c, 't') == x and c['pc'] in MOVING
def unlinked(c, x): return (L_(c, 't') == x and at(c, 64, 66, 67, 68, 69, 70)) or moving(c, x)
def popping(c, x): return 64 <= c['pc'] <= 92 and popped_thread(c) == x
def appended(c, x): return L_(c, 'self') == x and (c['pc'] == 31 or 33 <= c['pc'] <= 40)
def cntLow(c, l): return L_(c, 'l') == l and at(c, 31, 33, 34, 35, 36)
def cntHigh(c, l): return L_(c, 'l') == l and (c['pc'] == 64 or 66 <= c['pc'] <= 72 or c['pc'] in MOVING)
def emptyWin(c, l): return L_(c, 'l') == l and (24 <= c['pc'] <= 30 or c['pc'] == 32 or c['pc'] == 64 or 66 <= c['pc'] <= 74 or c['pc'] in MOVING)
def transit(c, l):
    "the thread this CPU has between the lock's lists and elsewhere, if any"
    if L_(c, 'l') != l: return 0
    if 24 <= c['pc'] <= 30 or c['pc'] == 32: return L_(c, 'self')
    if c['pc'] == 64 or 66 <= c['pc'] <= 87: return popped_thread(c)
    if c['pc'] in MOVING: return L_(c, 't')
    return 0
def swapWin(c, l): return L_(c, 'l') == l and c['pc'] == 88
def sobjWin(c, u): return L_(c, 'ts') == u and at(c, 24, 75)

def check_inv(s, n, stamp):
    g = s['g']; cpus = s['cpu'][:n]
    G = lambda w, i: g.get((w, i), 0)
    W = {}
    for u in range(0, n + 1):
        for p in range(NPRIO):
            i = u * NPRIO + p; out = []; x = G('head', i)
            while x:
                if x in out or len(out) > n: raise Bad(f'chain: index {i}: {out} then {x}')
                out.append(x); x = G('tnext', x)
            W[i] = out
    where = {}
    for i, Li in W.items():
        for x in Li:
            if x in where: raise Bad(f'disj: thread {x} at indices {where[x]} and {i}')
            where[x] = i
    for i, Li in W.items():
        if not any(tailStale(c, i) for c in cpus) and G('tail', i) != (Li[-1] if Li else 0):
            raise Bad(f'tail: index {i}: tail {G("tail", i)}, list {Li}')
        prev = 0
        for x in Li:
            if not any(prevStale(c, x) for c in cpus) and G('tprev', x) != prev:
                raise Bad(f'mirror: index {i}: tprev[{x}] = {G("tprev", x)}, not {prev}')
            prev = x
        st = [stamp[x] for x in Li]
        if st != sorted(st): raise Bad(f'order: index {i}: {Li} against the appends {st}')
    live = [k + 1 for k in range(n) if cpus[k]['pc'] >= 3]
    named = {}
    for l in range(1, NLOCKS + 1):
        T = G('lts', l)
        if T == 0: continue
        if T in named: raise Bad(f'ltsInj: locks {named[T]} and {l} name turnstile {T}')
        named[T] = l
        if T not in live: raise Bad(f'ltsLive: lock {l} names {T}')
        mem = [(x, p) for p in range(NPRIO) for x in W[T * NPRIO + p]]
        for x, p in mem:
            if not any(priStale(c, x) for c in cpus) and G('tpri', x) != p:
                raise Bad(f'memPri: lock {l}: thread {x} at level {p} says {G("tpri", x)}')
            if G('on', x) != l:
                raise Bad(f'memOn: lock {l}: thread {x} says lock {G("on", x)}')
            own = cpus[x - 1]
            if not (appended(own, x) or SLEEP_LO <= own['pc'] <= SLEEP_HI) or L_(own, 'l') != l:
                raise Bad(f'mem: member {x} of lock {l} at pc {own["pc"]}, its lock {L_(own, "l")}')
            if not (appended(own, x) and own['pc'] <= 39) and G('state', x) != BLOCKED:
                raise Bad(f'memB: lock {l}: member {x} in state {G("state", x)}')
        total = len(mem)
        lo = any(cntLow(c, l) for c in cpus); hi = any(cntHigh(c, l) for c in cpus)
        if G('cnt', T) != total + (1 if hi else 0) - (1 if lo else 0):
            raise Bad(f'cnt: lock {l}: count {G("cnt", T)}, members {total}, low {lo}, high {hi}')
        if total == 0 and not any(emptyWin(c, l) for c in cpus):
            raise Bad(f'actNE: lock {l} names {T} and has no sleeper')
        if not any(sobjWin(c, T) for c in cpus) and G('sobj', T) != l:
            raise Bad(f'sobjOK: turnstile {T} of lock {l} says {G("sobj", T)}')
        E = [x for x, _ in mem] + [x for x in (transit(c, l) for c in cpus) if x]
        carriers = [x for x in E if G('ts', x) == T]
        want = 0 if any(swapWin(c, l) for c in cpus) else 1
        if len(carriers) != want:
            raise Bad(f'carry: lock {l} turnstile {T}: carried by {carriers} among {E}, want {want}')
    for x in range(1, n + 1):
        l = G('on', x)
        if l == 0: continue
        T = G('lts', l)
        if any(unlinked(c, x) or enrolling(c, x) for c in cpus): continue
        p = G('tpri', x)
        if any(priStale(c, x) for c in cpus):
            if not any(x in W[T * NPRIO + q] for q in range(NPRIO)): raise Bad(f'onMem: thread {x} says lock {l}, on none of its lists')
        elif not (p < NPRIO and T != 0 and x in W[T * NPRIO + p]):
            raise Bad(f'onMem: thread {x} says lock {l} level {p} and is not there')
    for p in range(NPRIO):
        if W[p]: raise Bad(f'zero: level {p} of turnstile 0 holds {W[p]}')
    for u in range(0, n + 1):
        if u in named or any(sobjWin(c, u) for c in cpus): continue
        if any(W[u * NPRIO + p] or G('tail', u * NPRIO + p) for p in range(NPRIO)) or G('cnt', u) or G('sobj', u):
            raise Bad(f'inactive: turnstile {u}, named by no lock, is not empty')
    if G('tnext', 0) or G('ts', 0) or G('on', 0): raise Bad('dead: a word of thread 0 is written')
    for x in range(1, n + 2):
        if x not in live and (G('ts', x) or G('on', x)): raise Bad(f'ownDead: thread {x}')
    for a in live:
        for b in live:
            if a < b and G('ts', a) == G('ts', b) and \
               not any(c['pc'] == 88 and {L_(c, 'w'), L_(c, 't')} == {a, b} for c in cpus):
                raise Bad(f'ownInj: threads {a} and {b} both have turnstile {G("ts", a)}')
        if G('ts', a) not in live: raise Bad(f'ownLiveT: thread {a} has turnstile {G("ts", a)}')
    for k, c in enumerate(cpus):
        x = k + 1
        if SLEEP_LO <= c['pc'] <= SLEEP_HI and G('state', x) == BLOCKED:
            if x not in where and not any(popping(d, x) or moving(d, x) for d in cpus):
                raise Bad(f'spinMem: sleeper {x} is BLOCKED, on no list, in no waker\'s or mover\'s hand')
        if 64 <= c['pc'] <= 92:
            y = popped_thread(c)
            if y in where: raise Bad(f'popNot: cpu {k} popped {y}, still at index {where[y]}')
            if G('state', y) != BLOCKED: raise Bad(f'blockedT: cpu {k} popped {y} in state {G("state", y)}')
            if not SLEEP_LO <= cpus[y - 1]['pc'] <= SLEEP_HI: raise Bad(f'popSpin: popped {y} at pc {cpus[y - 1]["pc"]}')
        if (c['pc'] <= 17 or c['pc'] >= 46) and G('on', x) != 0:
            raise Bad(f'awake_off: thread {x} at pc {c["pc"]} says lock {G("on", x)}')
        if 71 <= c['pc'] <= 92 and G('on', popped_thread(c)) != 0:
            raise Bad(f'wake_cleared: cpu {k} at pc {c["pc"]}, on[{popped_thread(c)}] = {G("on", popped_thread(c))}')
        if inCrit(c):
            for y in range(1, n + 1):
                if G('on', y) == L_(c, 'l') and not (unlinked(c, y) or enrolling(c, y) or priStale(c, y)):
                    Tl = G('lts', L_(c, 'l'))
                    if not (Tl and G('tpri', y) < NPRIO and y in W[Tl * NPRIO + G('tpri', y)]):
                        raise Bad(f'on_under_chain: cpu {k} at pc {c["pc"]} finds on[{y}] = its lock, {y} not linked')
        if c['pc'] in MOVING:
            y = L_(c, 't')
            if G('state', y) != BLOCKED or not SLEEP_LO <= cpus[y - 1]['pc'] <= SLEEP_HI:
                raise Bad(f'movSpin: cpu {k} moves {y}, state {G("state", y)}, at pc {cpus[y - 1]["pc"]}')
            if L_(cpus[y - 1], 'l') != L_(c, 'l'):
                raise Bad(f'movSpin: cpu {k} moves {y} for lock {L_(c, "l")}, asleep on {L_(cpus[y - 1], "l")}')
        if c['pc'] in (55, 58, 81, 84) and L_(c, 'q') >= NPRIO:
            raise Bad(f'scan: cpu {k} loads level {L_(c, "q")}')
        if 55 <= c['pc'] <= 86:
            if any(G('head', L_(c, 'ts') * NPRIO + j) for j in range(L_(c, 'q'))):
                raise Bad(f'emptyBelow: cpu {k} at level {L_(c, "q")} past a head')
        if c['pc'] == 65 or c['pc'] in (53, 102): raise Bad(f'dead: cpu {k} at pc {c["pc"]}')
        # CpuOK, the clauses about this CPU's locals
        pc = c['pc']; l = L_(c, 'l'); T = L_(c, 'ts')
        def need(name, cond):
            if not cond: raise Bad(f'{name}: cpu {k} at pc {pc}: {c["l"]}')
        if pc == 5: need('lChosen', l < NLOCKS)
        if pc >= 6: need('lRange', 1 <= l <= NLOCKS)
        if pc >= 7: need('bChain', L_(c, 'b') == l % NCHAIN + 1)
        if 20 <= pc <= 47 or 95 <= pc <= 122: need('pRange', L_(c, 'p') < NPRIO)
        if 17 <= pc <= 47: need('self', L_(c, 'self') == k + 1)
        if 18 <= pc <= 40: need('onSelf', G('on', x) == l)
        if pc >= 1: need('cur', G('current', k) == k + 1)
        if 2 <= pc <= 39 or pc >= 47: need('running', G('state', x) == RUNNING)
        if pc == 40: need('blocked39', G('state', x) == BLOCKED)
        if SLEEP_LO <= pc <= SLEEP_HI: need('spin', G('state', x) in (BLOCKED, WAKING))
        if pc in (42, 45) and L_(c, 'st2') != BLOCKED: need('st2', G('state', x) == WAKING)
        if pc == 46: need('woken', G('state', x) == WAKING)
        if 24 <= pc <= 40 or 54 <= pc <= 74 or 78 <= pc <= 91 or 99 <= pc <= 122:
            need('tsActive', G('lts', l) == T and T != 0)
        if pc in (21, 22): need('tsLoaded', (T == G('lts', l)) if pc == 21 else G('lts', l) == 0)
        if pc == 50: need('tsLoaded', T == G('lts', l))
        if pc == 97 and L_(c, 'm') == l: need('mOn', G('on', L_(c, 't')) == l)
        if pc == 23: need('tsOwn', T == G('ts', x) and G('lts', l) == 0)
        if 27 <= pc <= 40: need('tnextSelf', G('tnext', x) == 0)
        if pc in (28, 29): need('tlLoaded', L_(c, 'tl') == G('tail', iP(c)))
        if 29 <= pc <= 32: need('tprevSelf', G('tprev', x) == L_(c, 'tl'))
        if pc == 30: need('tl0', L_(c, 'tl') == 0 and W[iP(c)] == [])
        if pc == 32: need('tlLast', L_(c, 'tl') != 0 and W[iP(c)][-1:] == [L_(c, 'tl')])
        if pc == 31 or 33 <= pc <= 40: need('last', W[iP(c)][-1:] == [x])
        if pc == 36: need('cLoaded', L_(c, 'c') == G('cnt', T))
        if pc in (56, 59, 82, 85): need('tHead', L_(c, 't') == G('head', iQ(c)) and L_(c, 'q') < NPRIO)
        if pc in (57, 83): need('tNone', L_(c, 't') == 0 and G('head', iQ(c)) == 0 and L_(c, 'q') < NPRIO)
        if 60 <= pc <= 63:
            need('found', L_(c, 't') != 0 and L_(c, 'q') < NPRIO and G('head', iQ(c)) == L_(c, 't'))
        if pc in (61, 62, 63): need('nNext', L_(c, 'n') == G('tnext', L_(c, 't')))
        if pc in (62, 63): need('pv0', L_(c, 'pv') == 0 and G('tprev', L_(c, 't')) == 0)
        if 60 <= pc <= 81: need('qLtW', L_(c, 'q') < NPRIO)
        if pc == 64 or 66 <= pc <= 69: need('gapW', G('head', iQ(c)) == L_(c, 'n') and L_(c, 'pv') == 0)
        if pc == 64 or 66 <= pc <= 70: need('onPop', G('on', L_(c, 't')) == l)
        if pc == 67: need('n67', L_(c, 'n') == 0)
        if 71 <= pc <= 92: need('onClr', G('on', popped_thread(c)) == 0)
        if pc == 72: need('cLoaded71', L_(c, 'c') == G('cnt', T))
        if pc == 73: need('c72', L_(c, 'c') == G('cnt', T) + 1)
        if 74 <= pc <= 77: need('lastOne', all(W[T * NPRIO + j] == [] for j in range(NPRIO)) and G('cnt', T) == 0)
        if 74 <= pc <= 77: need('lastKeeps', G('ts', L_(c, 't')) == T)
        if 75 <= pc <= 77: need('ltsGone', G('lts', l) == 0)
        if pc == 77: need('more76', L_(c, 'more') == 0)
        if 78 <= pc <= 91: need('left', G('cnt', T) >= 1)
        if pc == 79: need('mLoaded', L_(c, 'm') == G('ts', L_(c, 't')))
        if 80 <= pc <= 87: need('carries', G('ts', popped_thread(c)) == T)
        if pc in (86, 87, 88): need('partner', L_(c, 't') != 0 and L_(c, 't') in [y for j in range(NPRIO) for y in W[T * NPRIO + j]])
        if pc == 87: need('m86', L_(c, 'm') == G('ts', L_(c, 't')) and L_(c, 'm') != T)
        if pc == 88: need('swapFree', all(G('ts', y) != T for y in range(0, n + 2)))
        if pc == 88: need('p87', G('ts', L_(c, 'w')) == L_(c, 'm') and G('ts', L_(c, 't')) == L_(c, 'm'))
        if 91 <= pc <= 92: need('more', L_(c, 'more') == (1 if G('lts', l) else 0) or pc == 91)
        if 98 <= pc <= 122: need('onT', G('on', L_(c, 't')) == l and L_(c, 't') != 0)
        if pc == 100: need('qPri', L_(c, 'q') == G('tpri', L_(c, 't')))
        if 101 <= pc <= 112: need('qLt2', L_(c, 'q') < NPRIO)
        if 103 <= pc <= 106 or pc == 108: need('inLevel', L_(c, 't') in W[iQ(c)])
        if pc in (104, 105, 106, 108): need('nNext2', L_(c, 'n') == G('tnext', L_(c, 't')))
        if pc in (105, 106, 108): need('pvPrev', L_(c, 'pv') == G('tprev', L_(c, 't')))
        if pc == 106: need('pv104', L_(c, 'pv') == 0)
        if pc == 108: need('pv106', L_(c, 'pv') != 0)
        if pc == 110: need('n110', L_(c, 'n') == 0)
        if pc in (107, 109, 110, 112):
            Lq = W[iQ(c)]; pv = L_(c, 'pv'); nn = L_(c, 'n')
            cut = Lq.index(pv) + 1 if pv in Lq else 0
            need('gap', (pv == 0 or pv in Lq) and (Lq[cut - 1] if cut else 0) == pv and (Lq[cut] if cut < len(Lq) else 0) == nn)
        if 114 <= pc <= 121: need('tnextT', G('tnext', L_(c, 't')) == 0 or pc >= 120)
        if pc in (115, 116): need('tlLoaded2', L_(c, 'tl') == G('tail', iP(c)))
        if 116 <= pc <= 119: need('tprevT', G('tprev', L_(c, 't')) == L_(c, 'tl'))
        if pc == 117: need('tl0b', L_(c, 'tl') == 0 and W[iP(c)] == [])
        if pc == 119: need('tlLastb', L_(c, 'tl') != 0 and W[iP(c)][-1:] == [L_(c, 'tl')])
        if pc in (118, 120, 121): need('last2', W[iP(c)][-1:] == [L_(c, 't')])
        if c['pc'] in (60, 61, 62, 63) and (L_(c, 't') == 0 or G('head', iQ(c)) != L_(c, 't')):
            raise Bad(f'wake_takes_best: cpu {k} takes {L_(c, "t")}, head {G("head", iQ(c))}')

def run(seed, n, steps, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)]}
    stall = [0] * n
    stamp = {x: 0 for x in range(n + 2)}; clock = 0
    for st in range(steps):
        for k in range(n):
            if stall[k]: stall[k] -= 1
        ready = [k for k in range(n) if not stall[k]] or list(range(n))
        k = rnd.choice(ready)
        if rnd.random() < 0.002: stall[k] = rnd.randrange(50, 300)
        c = s['cpu'][k]; pc = c['pc']; ins = PROG[pc]
        v = rnd.randrange(0, 1 << 21)
        if ins[0] == '.choose':
            v = v % ev(c, ins[2])
            # steer the mix, so that a run does not end with every CPU asleep: a wake of
            # a lock with nobody on it finds no turnstile, and the last CPU awake wakes
            awake = sum(1 for j in range(n) if not 16 <= s['cpu'][j]['pc'] <= SLEEP_HI)   # not asleep, not about to be
            full = [l for l in range(1, NLOCKS + 1) if s['g'].get(('lts', l), 0)]
            if ins[1] == 'l' and full and (awake <= 1 or rnd.random() < 0.5):
                v = rnd.choice(full) - 1
            if ins[1] == 'op':
                if s['g'].get(('lts', c['l'].get('l', 0)), 0) == 0:
                    v = rnd.choice([0, 0, 0, 0, 1, 2]) if awake > 1 else rnd.choice([1, 2])
                else:
                    v = rnd.choice([0, 0, 1, 1, 2, 2]) if awake > 1 else rnd.choice([1, 1, 1, 2])
            if ins[1] == 't':
                # mostly a thread enrolled on the lock, so the move is exercised
                enr = [x for x in range(1, n + 1) if s['g'].get(('on', x), 0) == c['l'].get('l', 0)]
                if enr and rnd.random() < 0.8: v = rnd.choice(enr)
        before = (ins[0], ins[1] if len(ins) > 1 else None)
        try:
            exec1(s, k, v)
            if pc in (30, 32, 117, 119):          # the append's link store
                clock += 1; stamp[L_(c, 'self') if pc < 101 else L_(c, 't')] = clock
            check(s, n); check_inv(s, n, stamp)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {st} cpu {k} pc {pc}: {e}')
        if ins[0] == '.cas' and ins[2][1] == 'state': stats['wakes'] += 1
        if ins[0] == '.store' and ins[1][1] == 'tpri': stats['appends'] += 1
        if ins[0] == '.br' and pc in MOVE_TEST and c['pc'] != pc + 1: stats['moves'] += 1
        if pc == 88: stats['swaps'] += 1
        if pc == 79 and c['pc'] == 91: stats['kept'] += 1
        if pc == 74: stats['last'] += 1
    return s

# The test of turnstile_change_pri: "q = p, return"; the branch taken
# (q is not p) is a move.
MOVE_TEST = [i + 1 for i, x in enumerate(PROG) if x[0] == '.load' and x[1] == 'q' and x[2][1] == 'tpri']

if __name__ == '__main__':
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    stats = {'wakes': 0, 'appends': 0, 'moves': 0, 'swaps': 0, 'kept': 0, 'last': 0}
    for r in range(runs):
        run(1000 + r, (2, 3, 4, 4, 3, 4, 1, 4, 8, 16)[r % 10], 60000, stats)
    if 0 in stats.values():
        print(f'nothing exercised: {stats}'); sys.exit(1)
    print(f'{runs} runs, {N} instructions, {stats}: every check held')
