# Copyright 2026 Pebblebed Management Company, LLC.
# The adaptive lock with priority lending, on executions
# (concurrency/lendlock.lean; PLAN.md, "G8"). The program is read from
# `prog_eq` there and run by model/Sem.lean's semantics on random
# schedules. Evidence, not proof: lendlock.lean proves nothing of its
# program's reachable states, and what is checked here is what the
# four families prove of their own programs, restated of this one.
#
# The checks know no pc. A CPU's role is kept beside the run from
# the instructions it executes (a ticket drawn and served, the owner
# word taken and cleared, a walk begun and ended, a thread popped),
# so the checks stand when the listing is renumbered.
#
# At every step:
#   M   mutual exclusion: the owner word is taken only when no thread
#       holds the lock (adaptive.lean, mutual_exclusion).
#   O   lock order: a ticket for a chain is drawn only above every
#       chain held, and at most two are held (lend_walk2_epoch.lean,
#       lock_order, two_chains).
#   H   a walk makes at most NLOCKS hops (hop_bound), and its
#       lend_inherit is refused at most once a hop.
#   W   a wake finds its thread BLOCKED (wake_finds_blocked).
#   G   while a thread is enrolled on a lock the lock's flag is set
#       (adaptive.lean, waiters_flagged).
#   F   while a lock's record lends, its flag is set (lendlock.lean's
#       header, (2): new, what keeps the fast path of the release
#       from leaving a loan standing).
#   C   lend.lean's counts: back <= lent, and the records that lend
#       a thread a level are counted (lent_covers).
#   N   no lending to a level that is not below NPRIO.
# Of a lock no CPU holds or waits for the chain of:
#   S   the queue: the lock has a turnstile exactly when a thread is
#       enrolled on it, marked with the lock; its count is their
#       number; each level's list, by tnext from its head, is the
#       enrolled threads queued at that level, tprev and the tail
#       agreeing; every one of them BLOCKED (turnstile2_named.lean).
# Of such a lock with no releaser of it between its clear of the
# owner word and the end of its release:
#   L   the record lends to nobody, to the owner, or to a thread in
#       transit for the lock (popped from it and neither its owner
#       nor enrolled on it again). This is the check `countmore`
#       fails: a thread that released by the fast path, still lent.
#   T   sleepers and no owner: a thread is in transit for it.
#   Q   sleepers: the record lends (lend_walk2_lends.lean,
#       quiet_lends), at a level at least as good as every sleeper's
#       (level_covers), and the effective priority of the thread
#       lent to, by its counts and base, is at least that
#       (cover_whole).
#   J   the thread lent to, if it is asleep on a lock, is queued
#       there at least as well as what it is lent, unless a walker
#       that lent to it at this lock is on its way to raise it
#       (lent_queued; the walker's count as it read it).
# With no chain held or waited for, no walk standing and no releaser
# in its release anywhere:
#   E   E1 of unwaived threads: a thread asleep on a lock is queued
#       no better than its base and the levels the records lend it
#       now, unless a waive has taken a loan from it since it
#       enrolled (lend_walk2_exact.lean, e1_unwaived).
#   U   the turnstiles are one to a thread: the threads' `ts` words
#       are a permutation.
#   C=  the counts are exact: lent - back is the number of records
#       lending the thread that level.
# With `inv`, at every step, by pc: every clause of the first
# invariant (concurrency/lendlock_inv.lean's `CpuOK` and `Chains`,
# read by concurrency/lendlock_regen.py), under its name there
# (`I:`). The clauses were run here before lendlock_step.lean proved
# them: `60 n=4 inv` and `60 n=4 deep inv` pass (2026-11-15).
# Also with `inv`, by pc, the sleeper's side (`Z:`; concurrency/
# lendlock_sleep.lean): `woke`, `asleepAbove`, `sleepSt`, `stOn`, the
# layer `PopL` (a popper's lock is its popped thread's CPU's, 273 to
# 335) and `Popped`. Run before they were proved: `20 n=4 inv` and
# `20 n=4 deep inv` pass (2026-11-16).
# Also with `inv`, by pc, the candidates and the order (`K:`;
# concurrency/lendlock_cand.lean, lendlock_order.lean): `Cand` with
# its two windows, `ownerPinned`, `LendsCand`, the clauses `tSelf`,
# `tO`, `iG`, `gNot`, `ownerRange` and `onDead`, then `xAbove`,
# `l2Above`, the lock order and the two chains by pc. Run before
# they were proved: `20 n=4 inv` and `20 n=4 deep inv` pass
# (2026-11-16). Made to fail, each on `6 n=4 deep inv`: `relWin`
# without 237, `tranWin` without the spin (18 to 21) or without the
# sleep loop, `tO` to 137, `tSelf` from 41, `gNot` at 43, `iG` at 42,
# `xAbove` from 81, `l2Above` from 159. Not made to fail there:
# `ownerPinned` to 163 (the owner would have to leave between the
# walker's drop of the chain and its next instruction).
# Also with `inv`, by pc, the levels (`Y:`; concurrency/
# lendlock_level.lean): every clause of `LevCpu` (the scans' loop
# invariants in the `on` and `tpri` words, what a lend leaves in the
# record, the pop's thread), `Lev` with its two windows, and that 105
# and 312 are not reached. Run before they were proved: `20 n=4 inv`
# and `20 n=4 deep inv` pass (2026-11-16). Made to fail with
# `mut=NAME`, each on `12 n=4 deep inv stall=0.02`: `win78` (the
# blocker's window from 79), `win134` (the walker's to 133), `raised`
# (the raised window from 214), `queued` (a thread counted from 77),
# `okT` (128 whatever `ok` says), `popB` (to 280); and `inhNone` (at
# 133, the record read as lending) on `12 n=4 inv`. Not made to
# fail: `win90` (the window of a walker at a lock not its own, to 89:
# at 88 to 90 the record lends to nobody, so the clause is empty
# there and the window is kept as the family has it) and `scanned`
# (to 153: nothing is written between 152 and 153).
# With `view`, at every step: the queue's words and each CPU's
# tracked locals are those of a state of concurrency/turnstile2.lean's
# program run beside the listing, two agents to a CPU (`V:`;
# concurrency/lendlock_view_sim.py has the plan and the relation,
# concurrency/lendlock_view_step.lean the proof). `40 n=4 view` and
# `40 n=4 deep view` pass (2026-11-16).
# With `order`, across every step (`X:`; concurrency/lendlock_fifo.lean
# and lendlock_wake.lean): the queue's order. A lock's waiters are its
# levels' lists, best level first. Of a thread at place p of level q of
# a lock with r threads on better levels: a pop of the lock (272)
# takes it when p + r = 0, and else takes one from a better level (r
# less one, the popper's level better than q) or, r being 0, the head
# of its own (p less one); a link into a better level of the lock (the
# block's, 73 and 75, or a move's, 208 and 210) makes r one more;
# nothing else raises r, nothing raises p, and it leaves level q
# otherwise only by its own move's unlink (197, 199). The pop takes
# the first waiter. A move is to a strictly better level (of every
# CPU: at 184 `q` is the thread's `tpri`; at 185 and from 189 to 212
# `p` is below it; from 191 to 203 `p` is below `q`). And the releases: while a lock has a
# waiter, a CPU that has cleared the lock's owner word is in flight
# (236; 237 with the flag read as set; 240 to 259; 260 with a
# turnstile read; 263 to 272) until its pop, and 274 is not reached.
# Run before they were proved: `40 n=4 order`, `40 n=4 deep order`
# and `20 n=4 deep order stall=0.02` pass (2026-11-16).
# From the repository root:
#   python3 concurrency/lendlock_sim.py [runs] [n=4] [steps=N]
#       [seed=N] [stall=P] [deep] [inv] [view] [order] [mut=NAME]
#       [countmore | noreturn | nocount | nowaive | fifo]
# The variants edit the program after it is read; each line is with
# `60 n=4` (2026-11-15):
#   countmore  the wake's last instruction (more = 1 while the record
#              lends) becomes a no-op: adaptive.lean's abstract
#              `more`, the count of sleepers alone. Must fail, and
#              does: `L:`, seed 3000, step 10726, lock 1 lends to a
#              thread that released it by the fast path. (`F:` is
#              off in this variant: it is the clause the instruction
#              keeps, and fails first.)
#   noreturn   the block path's lend_return is skipped. Must fail,
#              and does: `O:`, seed 3000, step 23670, the walk reads
#              its own thread as the inheritor and asks for the
#              chain lock it holds.
#   nowaive    after a refusal the walk does not waive. Must fail,
#              and does: `H:`, seed 3000, step 14073, the second
#              lend_inherit refused.
#   fifo       the block queues at level 0 whatever it read. Must
#              fail, and does: `E:`, seed 3000, step 6017.
#   nocount    the walker's comparison of the count is dropped (the
#              walk of lend_walk2.lean's `prog0`). Not must-fail:
#              the excess it allows needs lend_walk2_sim.py's `hold`
#              to be reached and no check here failed in `100 n=4
#              deep nocount`. Listed so that the figure is on record.
# `deep` biases the simulator's choices (not the program) towards a
# chain of blocked owners: a thread asks for the lock above its top,
# and starts at lock id mod NLOCKS + 1 with base level (id + 1) mod
# NPRIO. A holder taken off its CPU (RUNNABLE) is stalled 20 to 400
# steps, so that spinners see it and block; `stall=P` stalls any CPU
# 50 to 1500 steps with probability P a step.
# The plain run passes with every check (2026-11-15): `150 n=4`,
# 22.5 million steps, 13417 blocks, 147 hops, 266 waives, the cover
# held at 6.1 million quiet locks with sleepers and E1 of 5.4 million
# sleepers; `150 n=4 deep`, 14703 blocks, 561 hops, the cover at
# 19.2 million, lent_queued excused by its walker 16872 times, E1 of
# 13.6 million. No thread asleep was waived in either (`e1_waived`
# 0): w13's schedule is not reached by random runs here either.
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lendlock.lean')
NPRIO, NLOCKS = 4, 3
BLOCKED, RUNNING, RUNNABLE, WAKING = 0, 1, 2, 3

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
    text = text[text.index('theorem prog_eq'):text.index('theorem prog_storeKinds')]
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

ARGS = sys.argv[1:]
RUNS = int(ARGS[0]) if ARGS and ARGS[0].isdigit() else 16
OPTS = set(a for a in ARGS if not a.isdigit())
PROG = load_prog(); N = len(PROG)
SEED0, STEPS, STALL, NFIX = 3000, 150000, 0.004, 0
for o in OPTS:
    if o.startswith('seed='): SEED0 = int(o[5:])
    if o.startswith('steps='): STEPS = int(o[6:])
    if o.startswith('stall='): STALL = float(o[6:])
    if o.startswith('n='): NFIX = int(o[2:])
DEEP = 'deep' in OPTS
INVCL = None
if 'inv' in OPTS:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    sys.dont_write_bytecode = True
    import lendlock_regen
    lendlock_regen.roles_text()
    INVCL = lendlock_regen.load_clauses()
    assert [d['name'] for d in INVCL] == list(lendlock_regen.PY)

VIEW = None
if 'view' in OPTS:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    sys.dont_write_bytecode = True
    import lendlock_view_sim as VIEW

ORDER = 'order' in OPTS

V = lambda x: ('.var', x)
def find(pred, what):
    out = [pc for pc, ins in enumerate(PROG) if pred(ins)]
    assert out, what
    return out

# The variants.
if 'countmore' in OPTS:
    pcs = find(lambda i: i == ('.load', 'i', ('Ref.at', 'inh', V('ts'))), 'the wake\'s read of the record')
    pc = pcs[-1]
    assert PROG[pc + 1][0] == '.br' and PROG[pc + 2] == ('.assign', 'more', ('.lit', 1))
    PROG[pc + 2] = ('.prim', 'nothing')
if 'noreturn' in OPTS:
    pc = find(lambda i: i == ('.fetchAdd', '_', ('Ref.at', 'ep', V('self')), ('.lit', 1)), 'the count')[0]
    assert PROG[pc + 3] == ('.load', 'i', ('Ref.at', 'inh', V('ts')))
    end = pc + 3
    while PROG[end] != ('.load', 'b', ('Ref.at', 'base', V('self'))): end += 1
    for q in range(pc + 3, end): PROG[q] = ('.jmp', end)
if 'nocount' in OPTS:
    pc = find(lambda i: i[0] == '.br' and i[1][0] == '.or', 'the comparison')[0]
    PROG[pc] = ('.br', PROG[pc][1][2], PROG[pc][2])
if 'nowaive' in OPTS:
    pcs = find(lambda i: i == ('.fetchAdd', '_', ('Ref.at', 'back', ('.add', ('.mul', V('i'), ('.lit', 4)), V('e'))), ('.lit', 1)), 'the waive')
    for pc in pcs:
        assert PROG[pc - 1] == ('.xchg', '_', ('Ref.at', 'inh', V('ts')), ('.sym', 'THREAD_NONE', 0))
        PROG[pc - 1] = ('.prim', 'nothing'); PROG[pc] = ('.prim', 'nothing')
if 'fifo' in OPTS:
    pc = find(lambda i: i == ('.assign', 'p', V('r')), 'the level read')[0]
    PROG[pc] = ('.assign', 'p', ('.lit', 0))

class Bad(Exception): pass

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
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
    if h == '.or': return evc(c, k[1]) or evc(c, k[2])
    raise ValueError(k)

def ref(c, r): return (r[1], ev(c, r[2]))

def exec1(s, k, v, stats):
    g, c = s['g'], s['cpu'][k]
    ins = PROG[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    me = c['id'] + 1
    if h == '.assign':
        if ins[1] == 'ok' and ev(c, ins[2]) == 0 and c['walk']:
            c['refused'] += 1; stats['refused'] += 1
            if c['refused'] > 1: raise Bad('H: lend_inherit refused after a waive')
        if ins[1] == 'x':
            if ins[2] == V('l'): c['walk'] = 1; c['hops'] = 0; c['hopw'] = None; stats['walks'] += 1
            else: stats['hops'] += 1; c['hopw'] = None
        if ins == ('.assign', 'ch', V('l')): c['walk'] = 0; c['hopw'] = None    # the walk is over
        if ins == ('.assign', 'top', V('nb')): c['clearing'] = 0                # the release is over
        if ins == ('.assign', 'top', V('l')) and c['clearing']: raise Bad('a take inside a release')
        l[ins[1]] = ev(c, ins[2])
    elif h == '.load':
        if ins[1] == 'o' and ins[2][1] == 'owner':
            c['hops'] += 1; c['refused'] = 0
            if c['hops'] > NLOCKS: raise Bad('H: a walk of more than NLOCKS hops')
        l[ins[1]] = g.get(ref(c, ins[2]), 0)
        if ins[1] == 'e0' and c['hopw']: c['hopw'] = c['hopw'][:2] + (l['e0'], None)
        if ins[1] == 'l2' and c['hopw']: c['hopw'] = c['hopw'][:3] + (l['l2'],)
        if ins[1] == 'w' and ins[2][1] == 'waiters' and l['w'] == 0: stats['fast'] += 1
    elif h == '.store':
        g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'lk_next':
            if any(b >= r[1] for b in c['held']): raise Bad(f'O: chain {r[1]} wanted under {c["held"]}')
            c['held'].append(r[1])
            if len(c['held']) > 2: raise Bad('O: three chain locks')
        if r[0] == 'lk_owner': c['held'].remove(r[1])
        if r[0] == 'lent':
            if r[1] % NPRIO != ev(c, V('p')) or ev(c, V('p')) >= NPRIO: raise Bad('N: a level not below NPRIO')
            if c['walk']: c['hopw'] = (l.get('t', 0), l.get('x', 0), None, None)
        if r[0] == 'back' and ins[2][2][1][1] == V('i'):
            s['waived'].add(r[1] // NPRIO); stats['waives'] += 1
    elif h == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if r[0] == 'state':
            if old != BLOCKED: raise Bad(f'W: wake of a thread in state {old}')
            stats['wakes'] += 1
        if old == ev(c, ins[3]):
            g[r] = ev(c, ins[4])
            if r[0] == 'owner':
                for d in s['cpu']:
                    if r[1] in d['own']: raise Bad(f'M: lock {r[1]} taken while held')
                c['own'].append(r[1]); s['transit'].pop(me, None); stats['takes'] += 1
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'owner':
            if old != me: raise Bad('M: a release by a thread that is not the owner')
            c['own'].remove(r[1]); c['clearing'] = r[1]
        if r[0] == 'on':
            if g[r] == 0: s['transit'][r[1]] = old; stats['pops'] += 1
            else: s['transit'].pop(me, None); s['waived'].discard(me); stats['blocks'] += 1
        if r[0] == 'state':
            if g[r] == BLOCKED: c['asleep'] = 1
            if g[r] == RUNNING: c['asleep'] = 0
            if g[r] == RUNNABLE: c['stall'] = random.randrange(20, 400)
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

def check_sleep(s, n):
    """The sleeper's side (concurrency/lendlock_sleep.lean), by pc."""
    g = s['g']; cpus = s['cpu']
    for k, c in enumerate(cpus):
        pc, l, me = c['pc'], c['l'], k + 1
        on, st = g.get(('on', me), 0), g.get(('state', me), 0)
        if (pc <= 38 or pc >= 224) and on: return f'woke: cpu {k} pc {pc}'
        if on and not (39 <= pc <= 223 and on == l.get('l', 0)): return f'asleepAbove: cpu {k} pc {pc}'
        if 218 <= pc <= 223 and on and st != BLOCKED: return f'sleepSt: cpu {k} pc {pc}'
        if pc in (220, 223) and l.get('st2', 0) != BLOCKED and (on or st == BLOCKED):
            return f'stOn: cpu {k} pc {pc}'
        if 273 <= pc <= 335:
            t = l.get('wk', 0) if 290 <= pc <= 298 else l.get('t', 0)
            if not 1 <= t <= n: return f'popL: cpu {k} pc {pc} pops {t}'
            d = cpus[t - 1]
            if d['l'].get('l', 0) != l.get('l', 0): return f'popL: cpu {k} pc {pc}'
            if not 219 <= d['pc'] <= 223 or g.get(('state', t), 0) != BLOCKED:
                return f'popped: cpu {k} pc {pc}, thread {t} at {d["pc"]}'
            if pc >= 280 and g.get(('on', t), 0): return f'popped: cpu {k} pc {pc}, on'
    return None

def levels(g, l):
    """The levels of lock `l`'s turnstile, each a list by tnext from
    its head (turnstile2_fifo.lean's `level`)."""
    tq = g.get(('lts', l), 0); out = []
    for p in range(NPRIO):
        L = []; t = g.get(('head', tq * NPRIO + p), 0)
        while t:
            if t in L: raise Bad(f'X: lock {l} level {p} is not a list')
            L.append(t); t = g.get(('tnext', t), 0)
        out.append(L)
    return out

def places(g):
    """(lock, thread) -> (level q, place p in it, r on better levels)."""
    out = {}
    for l in range(1, NLOCKS + 1):
        lv = levels(g, l); r = 0
        for q in range(NPRIO):
            for p, t in enumerate(lv[q]): out[(l, t)] = (q, p, r)
            r += len(lv[q])
    return out

def inflight(c, l):
    pc, L = c['pc'], c['l']
    return L.get('l', 0) == l and (pc == 236 or (pc == 237 and L.get('w', 0) != 0) or 240 <= pc <= 259
                                   or (pc == 260 and L.get('tq', 0) != 0) or 263 <= pc <= 272)

def order_pre(s, n):
    return (places(s['g']), [(c['pc'], dict(c['l'])) for c in s['cpu']])

def order_post(pre, s, n, k, stats):
    """The queue's order across the step CPU `k` just took."""
    pl, cpus0 = pre; pc, L = cpus0[k]; g = s['g']; c = s['cpu'][k]
    pl2 = places(g)
    lv = lambda x: L.get(x, 0)
    if c['pc'] == 274: raise Bad('X: 274 reached')
    if pc == 272:
        first = [t for (l, t), (q, p, r) in pl.items() if l == lv('l') and p + r == 0]
        if first != [lv('t')]: raise Bad(f'X: the pop takes {lv("t")}, the first waiter is {first}')
        stats['opops'] += 1
    for j, d in enumerate(s['cpu']):
        dl = lambda x: d['l'].get(x, 0)
        tp = g.get(('tpri', dl('o')), 0)
        if d['pc'] == 184 and dl('q') != tp: return_bad = f'X: cpu {j} at 184: q {dl("q")}, tpri {tp}'; raise Bad(return_bad)
        if (d['pc'] == 185 or 189 <= d['pc'] <= 212) and not dl('p') < tp:
            raise Bad(f'X: cpu {j} at {d["pc"]}: a move to level {dl("p")} from {tp}')
        if 191 <= d['pc'] <= 203 and not dl('p') < dl('q'):
            raise Bad(f'X: cpu {j} at {d["pc"]}: a move to level {dl("p")} from {dl("q")}')
    for (l, t), (q, p, r) in pl.items():
        pop = pc == 272 and lv('l') == l
        arr = ((pc in (73, 75) and lv('l') == l) or (pc in (208, 210) and lv('l2') == l)) and lv('p') < q
        mov = pc in (197, 199) and lv('l2') == l and lv('q') == q and lv('o') == t
        now = pl2.get((l, t))
        if now is None or now[0] != q:
            if pop and p + r == 0 and lv('t') == t: continue
            if mov: stats['omoves'] += 1; continue
            raise Bad(f'X: thread {t} left level {q} of lock {l} at pc {pc}')
        q2, p2, r2 = now
        if pop:
            if p + r == 0: raise Bad(f'X: the pop of lock {l} left its first waiter {t}')
            if r > 0 and not (lv('q') < q and r2 + 1 == r and p2 == p): raise Bad(f'X: pop, better level: {t} {(q, p, r)} -> {now}')
            if r == 0 and not (lv('q') == q and p2 + 1 == p and r2 == 0): raise Bad(f'X: pop, own level: {t} {(q, p, r)} -> {now}')
        elif arr:
            if not (r2 == r + 1 and p2 == p): raise Bad(f'X: arrival: {t} {(q, p, r)} -> {now}')
            stats['overtaken'] += 1
        else:
            if not (p2 <= p and r2 <= r): raise Bad(f'X: thread {t} of lock {l} at pc {pc}: {(q, p, r)} -> {now}')
    for l in range(1, NLOCKS + 1):
        if not any(x == l for (x, _) in pl): continue
        c0 = {'pc': pc, 'l': L}
        if pc == 235 and lv('l') == l and not inflight(c, l): raise Bad(f'X: a release of {l} not in flight')
        if inflight(c0, l) and not (pc == 272 or inflight(c, l)):
            raise Bad(f'X: a release of {l} in flight at {pc} leaves without a pop, to {c["pc"]}')

def rel_win(c):
    pc = c['pc']
    return pc == 236 or (pc == 237 and c['l'].get('w', 0) != 0) or 240 <= pc <= 256

def tran_win(g, c, me):
    pc = c['pc']
    return ((219 <= pc <= 223 and g.get(('on', me), 0) == 0) or 224 <= pc <= 225 or 13 <= pc <= 15
            or 18 <= pc <= 32 or 37 <= pc <= 47)

def cand(s, n, t, b):
    """lendlock_cand.lean's `Cand`: thread t is one lock b's record may lend to."""
    if s['g'].get(('owner', b), 0) == t: return True
    if not 1 <= t <= n: return False
    c = s['cpu'][t - 1]
    return c['l'].get('l', 0) == b and (rel_win(c) or tran_win(s['g'], c, t))

def check_cand(s, n):
    """The candidates and the order (concurrency/lendlock_cand.lean,
    lendlock_order.lean), by pc."""
    g = s['g']; cpus = s['cpu']
    for b in range(0, NLOCKS + 2):
        i = g.get(('inh', b), 0)
        if i and not cand(s, n, i, b): return f'lendsCand: lock {b} lends to {i}'
        if g.get(('owner', b), 0) > n: return f'ownerRange: lock {b}'
    for (nm, t), x in g.items():
        if nm == 'on' and x and not 1 <= t <= n: return f'onDead: {t}'
    for k, c in enumerate(cpus):
        pc, l, me = c['pc'], c['l'], k + 1
        L = lambda x: l.get(x, 0)
        if (84 <= pc <= 87 or 95 <= pc <= 159) and L('o') and not cand(s, n, L('o'), L('x')):
            return f'ownerPinned: cpu {k} pc {pc} o {L("o")} x {L("x")}'
        if (42 <= pc <= 49 or 251 <= pc <= 258) and L('t') != me: return f'tSelf: cpu {k} pc {pc}'
        if pc in (43, 252) and L('i') != g.get(('inh', L('l')), 0): return f'iG: cpu {k} pc {pc}'
        if pc in (44, 253) and g.get(('inh', L('l')), 0) == me: return f'gNot: cpu {k} pc {pc}'
        if (110 <= pc <= 135 or 139 <= pc <= 157) and L('t') != L('o'): return f'tO: cpu {k} pc {pc}'
        if 82 <= pc <= 214 and not L('l') <= L('x'): return f'xAbove: cpu {k} pc {pc}'
        if 160 <= pc <= 213 and not (L('l2') == 0 or L('x') < L('l2')): return f'l2Above: cpu {k} pc {pc}'
        # The order by pc: the chains held (lendlock_inv.lean's Holds)
        # are below the chain waited for; of two held the lower is `l`.
        held = set()
        if 30 <= pc <= 33 or 37 <= pc <= 218 or 248 <= pc <= 343: held.add(L('l'))
        if 176 <= pc <= 179 or 183 <= pc <= 186 or 189 <= pc <= 213: held.add(L('l2'))
        if (pc == 214 or 82 <= pc <= 90 or 95 <= pc <= 162) and L('x') != L('l'): held.add(L('x'))
        if 25 <= pc <= 29 or 171 <= pc <= 175 or 243 <= pc <= 247:
            w = L('ch') if 168 <= pc <= 188 else L('b')
            if any(b >= w for b in held): return f'lockOrder: cpu {k} pc {pc} holds {held} waits {w}'
        if len(held) == 2 and not (min(held) == L('l') and (30 <= pc <= 33 or 37 <= pc <= 218)):
            return f'twoChains: cpu {k} pc {pc} holds {held}'
        if len(held) > 2: return f'twoChains: cpu {k} pc {pc} holds {held}'
    return None

LVMUT = [o[4:] for o in OPTS if o.startswith('mut=')]

def lending_win(c, b):
    pc, L = c['pc'], c['l']
    lo = 79 if 'win78' in LVMUT else 78
    hi = 133 if 'win134' in LVMUT else 134
    if lo <= pc <= 81 and L.get('l', 0) == b: return True
    return (82 <= pc <= hi and L.get('x', 0) == b and
            (L.get('x', 0) == L.get('l', 0) or pc <= (89 if 'win90' in LVMUT else 90) or 95 <= pc))

def raised_win(c, b):
    lo = 214 if 'raised' in LVMUT else 213
    return lo <= c['pc'] <= 214 and c['l'].get('l2', 0) == b

def check_level(s, n):
    """The levels (concurrency/lendlock_level.lean), by pc: the scans'
    loop invariants in the `on` and `tpri` words, what a lend leaves
    in the record, the clause `Lev` with its two windows, and the pop."""
    g = s['g']; cpus = s['cpu']
    G = lambda nm, i: g.get((nm, i), 0)
    def sc(b, p):
        return all(p <= G('tpri', w) for (nm, w), x in g.items() if nm == 'on' and x == b)
    for k, c in enumerate(cpus):
        pc, l = c['pc'], c['l']
        L = lambda x: l.get(x, 0)
        x, ll, p, q = L('x'), L('l'), L('p'), L('q')
        bad = lambda nm: f'{nm}: cpu {k} pc {pc}'
        if 96 <= pc <= 107 and L('tq') != G('lts', x): return bad('tqW')
        if (100 <= pc <= 103 or pc == 107) and not sc(x, q): return bad('scanQ')
        if pc == 106 and not sc(x, q + 1): return bad('scanQ1')
        if pc == 102 and L('h') == 0 and not sc(x, q + 1): return bad('hZ')
        if (pc == 97 or pc == 104 or 108 <= pc <= (153 if 'scanned' in LVMUT else 152)) and not sc(x, p): return bad('scanned')
        if ((pc in (86, 87) and L('o') == 0) or 88 <= pc <= 90 or (91 <= pc <= 93 and x == ll) or pc == 131
                or ('inhNone' in LVMUT and (91 <= pc <= 93 or pc == 133))) and G('inh', x) != 0:
            return bad('inhNone')
        if pc == 121 and L('e') != G('tepri', x): return bad('eRd')
        if pc == 113 and L('ok') != 0: return bad('okZ')
        if (118 <= pc <= 119 or 124 <= pc <= 127 or (pc == 128 and L('ok') != 0)
                or ('okT' in LVMUT and pc == 128)) and not G('tepri', x) <= p:
            return bad('okT')
        if pc == 130 and L('i') != G('inh', x): return bad('iW')
        if pc == 147 and not G('tepri', x) <= p: return bad('tepP')
        if pc == 214 and (x != L('l2') or x == ll): return bad('xL2')
        if pc in (105, 312): return bad('dead')
        if 303 <= pc <= 314 and L('tq') != G('lts', ll): return bad('tqR')
        if (307 <= pc <= 310 or pc == 314) and not sc(ll, q): return bad('scanRq')
        if pc == 313 and not sc(ll, q + 1): return bad('scanR1')
        if pc == 309 and L('h') == 0 and not sc(ll, q + 1): return bad('hZR')
        if (pc == 304 or pc == 311 or 315 <= pc <= 329) and not sc(ll, p): return bad('scannedR')
        if pc == 324 and not G('tepri', ll) <= p: return bad('tepR')
        if (pc == 265 and L('t') != 0) or 269 <= pc <= (280 if 'popB' in LVMUT else 279):
            t = L('t')
            if G('on', t) != ll or not sc(ll, G('tpri', t)): return bad('popB')
    for b in range(1, NLOCKS + 1):
        if G('inh', b) == 0: continue
        if any(lending_win(c, b) or raised_win(c, b) for c in cpus): continue
        lo = 77 if 'queued' in LVMUT else 78
        for k, c in enumerate(cpus):
            if G('on', k + 1) == b and lo <= c['pc'] <= 223 and not G('tepri', b) <= G('tpri', k + 1):
                return f'Lev: lock {b} lends {G("tepri", b)}, thread {k + 1} at {G("tpri", k + 1)}, pc {c["pc"]}'
    return None

def check(s, n, stats):
    g = s['g']; cpus = s['cpu']
    if INVCL is not None:
        bad = lendlock_regen.check_inv(s, n, INVCL)
        if bad: raise Bad('I: ' + bad)
        bad = check_sleep(s, n)
        if bad: raise Bad('Z: ' + bad)
        bad = check_cand(s, n)
        if bad: raise Bad('K: ' + bad)
        bad = check_level(s, n)
        if bad: raise Bad('Y: ' + bad)
    busy = set()
    for c in cpus: busy.update(c['held'])
    rel = set(c['clearing'] for c in cpus if c['clearing'])
    enr = {b: [] for b in range(1, NLOCKS + 1)}
    for t in range(1, n + 1):
        b = g.get(('on', t), 0)
        if b: enr[b].append(t)
    lends = {}
    for b in range(1, NLOCKS + 1):
        i = g.get(('inh', b), 0)
        if i:
            lends[(i, g.get(('tepri', b), 0))] = lends.get((i, g.get(('tepri', b), 0)), 0) + 1
            if g.get(('waiters', b), 0) != 1 and 'countmore' not in OPTS:
                raise Bad(f'F: lock {b} lends to {i} with its flag clear')
        if enr[b] and g.get(('waiters', b), 0) != 1: raise Bad(f'G: {enr[b]} enrolled on {b} with its flag clear')
    quiet_all = not busy and not rel and not any(c['walk'] for c in cpus)
    for t in range(1, n + 1):
        for p in range(NPRIO):
            d = lent(g, t, p) - back(g, t, p)
            if d < 0: raise Bad('C: back ahead of lent')
            if lends.get((t, p), 0) > d: raise Bad(f'C: thread {t} lent level {p} and not counted')
            if quiet_all and lends.get((t, p), 0) != d: raise Bad(f'C=: thread {t} level {p}: {d} counted, {lends.get((t, p), 0)} lending')
    for b in range(1, NLOCKS + 1):
        if b in busy: continue
        tq = g.get(('lts', b), 0)
        if bool(tq) != bool(enr[b]): raise Bad(f'S: lock {b}: turnstile {tq}, enrolled {enr[b]}')
        if tq:
            if g.get(('sobj', tq), 0) != b: raise Bad('S: sobj')
            if g.get(('cnt', tq), 0) != len(enr[b]): raise Bad(f'S: count of lock {b}')
            seen = []
            for p in range(NPRIO):
                t = g.get(('head', tq * NPRIO + p), 0); pv = 0
                while t:
                    if t in seen or g.get(('on', t), 0) != b or g.get(('tpri', t), 0) != p:
                        raise Bad(f'S: lock {b} level {p}: thread {t}')
                    if g.get(('tprev', t), 0) != pv: raise Bad('S: tprev')
                    if g.get(('state', t), 0) != BLOCKED: raise Bad(f'S: thread {t} queued and not BLOCKED')
                    seen.append(t); pv = t; t = g.get(('tnext', t), 0)
                if g.get(('tail', tq * NPRIO + p), 0) != pv: raise Bad('S: tail')
            if sorted(seen) != sorted(enr[b]): raise Bad(f'S: lock {b}: queued {seen}, enrolled {enr[b]}')
        if b in rel: continue
        stats['quiet'] += 1
        i = g.get(('inh', b), 0); o = g.get(('owner', b), 0); e = g.get(('tepri', b), 0)
        if i and i != o and s['transit'].get(i) != b:
            raise Bad(f'L: lock {b} lends to {i}: not its owner {o}, not in transit {s["transit"]}')
        if enr[b]:
            if not o and b not in s['transit'].values(): raise Bad(f'T: lock {b} free with sleepers and nobody in transit')
            if not i: raise Bad(f'Q: lock {b} has sleepers {enr[b]} and lends to nobody')
            for w in enr[b]:
                if e > g.get(('tpri', w), 0): raise Bad(f'Q: lock {b} lends {e}, sleeper {w} at {g.get(("tpri", w), 0)}')
            if epri(g, i) > e: raise Bad(f'Q: lock {b} lends {e} to {i}, whose effective priority is {epri(g, i)}')
            stats['covered'] += 1
        if i and cpus[i - 1]['asleep'] and g.get(('on', i), 0):
            b2 = g.get(('on', i), 0)
            if g.get(('tpri', i), 0) > e:
                wit = False
                for c in cpus:
                    hw = c['hopw']
                    if hw and hw[0] == i and hw[1] == b:
                        if hw[3] is None or (hw[3] == b2 and hw[2] == g.get(('ep', i), 0)): wit = True
                if not wit: raise Bad(f'J: {i} is lent {e} by lock {b} and queued at {g.get(("tpri", i), 0)} on {b2}')
                stats['hopping'] += 1
    if quiet_all:
        stats['quiet_all'] += 1
        born = [t for t in range(1, n + 1) if ('ts', t) in g]
        if sorted(g[('ts', t)] for t in born) != born:
            raise Bad('U: the turnstiles are not one to a thread')
        for b in range(1, NLOCKS + 1):
            for w in enr[b]:
                if w in s['waived']: stats['e1_waived'] += 1; continue
                warr = [g.get(('base', w), 0)] + [g.get(('tepri', x), 0) for x in range(1, NLOCKS + 1) if g.get(('inh', x), 0) == w]
                if g.get(('tpri', w), 0) < min(warr): raise Bad(f'E: {w} queued at {g.get(("tpri", w), 0)}, its warrants {warr}')
                stats['e1'] += 1

def run(seed, stats):
    random.seed(seed)
    n = NFIX or random.choice([2, 3, 4, 4])
    s = {'g': {}, 'transit': {}, 'waived': set(),
         'cpu': [{'id': k, 'pc': 0, 'l': {}, 'held': [], 'own': [], 'clearing': 0, 'walk': 0, 'hops': 0,
                  'refused': 0, 'hopw': None, 'asleep': 0, 'stall': 0} for k in range(n)]}
    s2 = VIEW.new_view(n) if VIEW else None
    for step in range(STEPS):
        live = [k for k in range(n) if s['cpu'][k]['stall'] == 0]
        for c in s['cpu']:
            if c['stall']: c['stall'] -= 1
        awake = [k for k in live if not (s['cpu'][k]['asleep'] and s['g'].get(('state', k + 1), 0) == BLOCKED)]
        pool = awake or live or list(range(n))
        k = random.choice(pool)
        c = s['cpu'][k]
        if random.random() < STALL and not c['asleep']: c['stall'] = random.randrange(50, 1500)
        ins = PROG[c['pc']]
        v = random.randrange(8)
        if ins[0] == '.choose':
            v = random.randrange(ev(c, ins[2]))
            if DEEP and ins[1] == 'l' and random.random() < 0.9:
                top = c['l'].get('top', 0)
                v = top if top < NLOCKS else v              # the next lock up
                if not top: v = k % NLOCKS
            if DEEP and ins[1] == 'p' and c['pc'] < 6: v = (k + 1) % NPRIO
            if ins[1] == 'op':
                x = random.random()
                v = 0 if x < 0.45 else (1 if x < 0.8 else 2)
        p0 = c['pc']
        try:
            opre = order_pre(s, n) if ORDER else None
            exec1(s, k, v, stats)
            if ORDER: order_post(opre, s, n, k, stats)
            check(s, n, stats)
            if VIEW:
                try: VIEW.step_view(s, s2, n, k, p0, stats)
                except VIEW.Bad as e: raise Bad(str(e))
        except Bad as e:
            print(f'seed {seed} n={n} step {step} cpu {k} pc {c["pc"]}: {e}')
            return False
    stats['steps'] += STEPS
    return True

def main():
    stats = {k: 0 for k in ('steps', 'takes', 'fast', 'blocks', 'pops', 'wakes', 'walks', 'hops', 'refused', 'waives',
                            'quiet', 'covered', 'hopping', 'quiet_all', 'e1', 'e1_waived', 'agent', 'moves',
                            'opops', 'overtaken', 'omoves')}
    ok = True
    for r in range(RUNS):
        if not run(SEED0 + r, stats): ok = False; break
    print(' '.join(f'{k}={v}' for k, v in stats.items()))
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)

main()
