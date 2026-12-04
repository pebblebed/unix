# Copyright 2026 Pebblebed Management Company, LLC.
# The lending lock among locks that die and records recycled, on
# executions (concurrency/lendlock2.lean; PLAN.md, "G8s", "G8t"). The
# program is read from `prog_eq` there and run by model/Sem.lean's
# semantics on random schedules and on the directed ones below.
# Evidence, not proof.
#
# This is concurrency/lendlock_sim.py for the twin listing. The checks
# that know no pc are all here, restated where a chain was a lock: a
# CPU's role is kept beside the run from the instructions it executes.
# The checks by pc (`inv`, `view`, `order`, `rank` there) are of the
# family's invariants at lendlock.lean's pcs; each comes here with the
# module that proves it of this listing. Here so far: `inv`, the
# first invariant (`I:`; concurrency/lendlock2_inv.lean's `CpuOK`,
# `Chains` and `Life`, read by concurrency/lendlock2_regen.py), every
# clause under its name there, at every step; and, with `inv` too,
# the invariant the joining line is to be proved by (`K:`,
# check_claim below), which is NOT proved yet and is here to be run
# first. With `inv`, each directed schedule's mutant fails sooner and
# at the clause that names its cause: `zero` at `e0le` (the count
# went back), `nobump` at `same` (the thread between P2's count and
# its exchange with the count as read), `hopstore` at `tchK`,
# `noclamp` at `scAbove`, `clsread` at `D:`.
#
# At every step, as lendlock_sim.py states them:
#   M   mutual exclusion.
#   O   lock order: a ticket for a chain is drawn only above every
#       chain held, at most two are held, and (new) the chain is a
#       chain, 1 to NCLASS.
#   H   a walk makes at most NCLASS hops; one refusal a hop.
#   W   a wake finds its thread BLOCKED.
#   G   a thread enrolled on a lock: the lock's flag is set.
#   F   a record that lends: the lock's flag is set.
#   C   back <= lent, and the records lending are counted.
#   N   no lending to a level that is not below NPRIO.
# Of a lock whose chain no CPU holds or waits for (a dead lock has no
# chain: its words are checked as they stand):
#   S   the queue.  L, T, Q, J: the record, as there.
# With no chain held or waited for, no walk and no release standing:
#   E   E1 of unwaived threads.  U   one turnstile a thread.
#   C=  the counts are exact.
# New here, at every step:
#   D   no CPU reads or writes a word of a dead lock (`owner`,
#       `waiters`, `inh`, `tepri`, `lts`, `cls`, `below` at an index
#       whose object is dead), the retirer's own initialisation apart.
#       This is what FAULT 2 breaks: the unmended walk reads the class
#       of the lock it read a thread as sleeping on.
#   A   the joining line, at a pass of the walk's re-check: the lock
#       `l2` is alive, the chain held is its class's, the thread is
#       enrolled on it, and the enrolment is the one the walker read
#       `l2` in (an enrolment is a serial kept beside the run, new at
#       each exchange of an `on` word to a lock and at each recycle).
#       This is what FAULT 1 breaks: a recycled record raised on its
#       predecessor's enrolment.
#   R   a recycle finds its thread at rest: enrolled nowhere, in
#       transit for no lock, lent to by no record, its counts equal at
#       each level as it zeroes them; and no CPU counts a loan of a
#       thread while it is recycled.
#   X   a retire finds its lock with no owner, no releaser, no thread
#       enrolled, no turnstile and a record that lends to nobody.
#
# From the repository root:
#   python3 concurrency/lendlock2_sim.py [runs] [n=4] [steps=N]
#       [seed=N] [stall=P] [deep] [inv] [VARIANT] [sched=NAME]
# The variants edit the program or a step after the listing is read.
# Each must fail; `sched=NAME` runs the directed schedule that shows
# it (and, with no variant, must pass every check):
#   clsread   FAULT 2: the walk's hop takes its chain from the class
#             of `l2` (lendlock.lean's walk in this world).
#   zero      FAULT 1: a recycle zeroes the enrolment count.
#   nobump    P2 without its count: a class change between two
#             enrolments on one index is not seen (G8s's third
#             sketch).
#   noclamp   P3 without the clamp: a stale chain at or below the
#             walker's own is asked for (the second sketch).
#   hopstore  the walk's P3 stores the hop's chain in the walker's
#             own record and counts, as P2 would (the first sketch).
#   shortbound  P3's upper bound one too low (the last chain taken for
#             no chain: the C's NSLEEPQ read as the model's
#             ADAPTIVE_CHAIN_END would be this): a sleeper on a lock
#             of the last class is never raised, and `J:` fails (it
#             is lent a level and queued worse, no walker on its
#             way): `sched=lastclass`.
# And one that is not must-fail:
#   bumplate  P2's count after its store. No check fails and none
#             should: see PLAN.md, "G8t".
# Two counts beside the checks (Linear PEB-1169): of the `waives`,
# `waive_rel` are of a thread inside a release of its own (it has
# cleared the owner word; its own giving back will find the record
# lending elsewhere, and its CPU is marked by nobody), `waive_awake`
# of a thread awake otherwise. A RATE OF THIS SIMULATOR'S SCHEDULE,
# a step an instruction of a thread chosen at random with stalls: it
# says the window is entered, not how often a machine enters it.
# `deep` biases the simulator's choices towards a chain of blocked
# owners across classes: a new lock's class is its index less one
# more often than not, and a thread asks for a lock above its top.
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lendlock2.lean')
NPRIO, NLOCKS, NCLASS = 4, 3, 3
BLOCKED, RUNNING, RUNNABLE, WAKING = 0, 1, 2, 3
LOCKWORDS = ('owner', 'waiters', 'inh', 'tepri', 'lts', 'cls', 'below')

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
SEED0, STEPS, STALL, NFIX, SCHED = 3000, 150000, 0.004, 0, None
for o in OPTS:
    if o.startswith('seed='): SEED0 = int(o[5:])
    if o.startswith('steps='): STEPS = int(o[6:])
    if o.startswith('stall='): STALL = float(o[6:])
    if o.startswith('n='): NFIX = int(o[2:])
    if o.startswith('sched='): SCHED = o[6:]
DEEP = 'deep' in OPTS
INVCL = None
if 'inv' in OPTS:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    sys.dont_write_bytecode = True
    import lendlock2_regen
    lendlock2_regen.roles_text()
    INVCL = lendlock2_regen.load_clauses()
    assert [d['name'] for d in INVCL] == list(lendlock2_regen.PY)

V = lambda x: ('.var', x)
R = lambda name, idx: ('Ref.at', name, idx)
CH = ('.add', V('kc'), ('.lit', 1))
def find(pred, what):
    out = [pc for pc, ins in enumerate(PROG) if pred(ins)]
    assert out, what
    return out

# Landmarks, by instruction and never by number.
PC_P2 = find(lambda i: i == ('.load', 'cs', R('current', ('.cpu',))), 'P2')      # the block's, the release's
PC_P3 = find(lambda i: i == ('.load', 'sc', R('tchain', V('o'))), 'P3')[0]
PC_E0 = find(lambda i: i == ('.load', 'e0', R('ep', V('o'))), 'W3')[0]
PC_L2 = find(lambda i: i == ('.load', 'l2', R('on', V('o'))), 'W4')[0]
PC_ML = find(lambda i: i == ('.load', 'ml', R('on', V('o'))), 'W9')[0]
PC_CMP = find(lambda i: i[0] == '.br' and i[1][0] == '.or', 'W10')[0]
PC_OWN = find(lambda i: i == ('.load', 'o', R('owner', V('x'))), 'W1')[0]
PC_ON = find(lambda i: i == ('.xchg', '_', R('on', V('self')), V('l')), 'the enrolment')[0]
PC_EP = PC_ON + 1
PC_SLEEP = find(lambda i: i == ('.load', 'st2', R('state', V('self'))), 'the sleep')[0]
PC_IDLE = find(lambda i: i[:2] == ('.choose', 'op'), 'the loop')[0]
PC_REC = find(lambda i: i == ('.xchg', '_', R('tchain', V('self')), ('.lit', 0)), 'the recycle')[0]
PC_RECEND = find(lambda i: i == ('.xchg', '_', R('base', V('self')), V('p')), 'the recycle')[0]
PC_RCAS = find(lambda i: i[0] == '.cas' and i[2] == R('gets', V('rl')), 'the retire')[0]
PC_RPUB = find(lambda i: i == ('.xchg', '_', R('gets', V('rl')), V('rp')), 'the publication')[0]
PC_REL = find(lambda i: i == ('.xchg', '_', R('owner', V('l')), ('.sym', 'THREAD_NONE', 0)), 'the release')[0]
PC_OFF = find(lambda i: i == ('.xchg', '_', R('state', V('self')), ('.lit', RUNNING)), 'back on CPU')[-1]
assert PROG[PC_P2[0] + 1] == ('.fetchAdd', '_', R('ep', V('cs')), ('.lit', 1))
assert PROG[PC_P2[0] + 3] == ('.store', R('tchain', V('cs')), CH)
assert PROG[PC_P3 + 3][0] == '.br' and PROG[PC_P3 + 6] == ('.assign', 'ch', ('.lit', 0))
assert PROG[PC_P3 + 7] == ('.br', ('.eq', V('ch'), ('.lit', 0)), PC_P3 + 10)

# The variants.
VARIANTS = ('clsread', 'zero', 'nobump', 'noclamp', 'hopstore', 'bumplate')
if 'clsread' in OPTS:
    PROG[PC_P3] = ('.load', 'kc', R('cls', V('l2')))
    PROG[PC_P3 + 1] = ('.assign', 'ch', CH)
    PROG[PC_P3 + 2] = ('.jmp', PC_P3 + 7)
if 'nobump' in OPTS:
    for pc in PC_P2: PROG[pc + 1] = ('.prim', 'nothing')
if 'bumplate' in OPTS:
    for pc in PC_P2: PROG[pc + 1], PROG[pc + 2], PROG[pc + 3] = PROG[pc + 2], PROG[pc + 3], PROG[pc + 1]
if 'shortbound' in OPTS:
    c0 = PROG[PC_P3 + 3][1]
    assert c0[2] == ('.lt', V('sc'), ('.sym', 'ADAPTIVE_CHAIN_END', NCLASS + 1))
    PROG[PC_P3 + 3] = ('.br', ('.and', c0[1], ('.lt', V('sc'), ('.lit', NCLASS))), PROG[PC_P3 + 3][2])
if 'noclamp' in OPTS:
    PROG[PC_P3 + 3] = ('.br', ('.tt',), PROG[PC_P3 + 3][2])

class Bad(Exception): pass

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.mod': return ev(c, e[1]) % ev(c, e[2])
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

def alive(g, b): return g.get(('gets', b), 0) % 2 == 0
def chain(g, b): return g.get(('cls', b), 0) + 1 if alive(g, b) else None

def touch(s, c, r, ins):
    """D: a word of a lock, read or written."""
    if r[0] not in LOCKWORDS: return
    if r[0] == 'below' and r[1] == 0: return
    if not 1 <= r[1] <= NLOCKS: raise Bad(f'D: {r[0]}[{r[1]}] is no lock\'s')
    if alive(s['g'], r[1]): return
    if c['retiring'] == r[1] and ins[2] == R(r[0], V('rl')): return
    raise Bad(f'D: {r[0]}[{r[1]}] of a dead lock, by {ins}')

def exec1(s, k, v, stats):
    g, c = s['g'], s['cpu'][k]
    pc = c['pc']; ins = PROG[pc]; h = ins[0]; l = c['l']; nxt = pc + 1
    me = c['id'] + 1
    if h == '.assign':
        if ins[1] == 'ok' and ev(c, ins[2]) == 0 and c['walk']:
            c['refused'] += 1; stats['refused'] += 1
            if c['refused'] > 1: raise Bad('H: lend_inherit refused after a waive')
        if ins[1] == 'x':
            if ins[2] == V('l'): c['walk'] = 1; c['hops'] = 0; c['hopw'] = None; stats['walks'] += 1
            else: stats['hops'] += 1; c['hopw'] = None
        if ins == ('.assign', 'top', V('l')) and c['clearing']: raise Bad('a take inside a release')
        if pc == PC_P3 + 6: stats['clamped'] += 1
        if 'hopstore' in OPTS and ins == ('.assign', 'ch', V('sc')):
            g[('ep', me)] = g.get(('ep', me), 0) + 1; g[('tchain', me)] = l.get('sc', 0)
        l[ins[1]] = ev(c, ins[2])
    elif h == '.load':
        r = ref(c, ins[2]); touch(s, c, r, ins)
        if pc == PC_OWN:
            c['hops'] += 1; c['refused'] = 0
            if c['hops'] > NCLASS: raise Bad('H: a walk of more than NCLASS hops')
        l[ins[1]] = g.get(r, 0)
        if pc == PC_E0 and c['hopw']: c['hopw'] = c['hopw'][:2] + (l['e0'], None)
        if pc == PC_L2:
            if c['hopw']: c['hopw'] = c['hopw'][:3] + (l['l2'],)
            c['hopen'] = s['enrol'].get(l.get('o', 0), 0)
        if ins[1] == 'w' and ins[2][1] == 'waiters' and l['w'] == 0: stats['fast'] += 1
        if c['walk'] and ins == ('.load', 'kc', R('cls', V('l'))) and PROG[pc + 1][1] == 'ch':
            c['walk'] = 0; c['hopw'] = None                                     # the walk is over
    elif h == '.store':
        r = ref(c, ins[1]); touch(s, c, r, ins)
        g[r] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); touch(s, c, r, ins)
        old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'puts': c['clearing'] = 0                                    # the release is over
        if r[0] == 'lk_next':
            if not 1 <= r[1] <= NCLASS: raise Bad(f'O: chain {r[1]} is no chain')
            if any(b >= r[1] for b in c['held']): raise Bad(f'O: chain {r[1]} wanted under {c["held"]}')
            c['held'].append(r[1])
            if len(c['held']) > 2: raise Bad('O: three chain locks')
        if r[0] == 'lk_owner':
            if r[1] not in c['held']: raise Bad(f'O: chain {r[1]} released, held {c["held"]}')
            c['held'].remove(r[1])
        if r[0] in ('lent', 'back') and s['cpu'][r[1] // NPRIO - 1]['recyc']:
            raise Bad(f'R: a count of thread {r[1] // NPRIO}, which is being recycled')
        if r[0] == 'lent':
            if r[1] % NPRIO != ev(c, V('p')) or ev(c, V('p')) >= NPRIO: raise Bad('N: a level not below NPRIO')
            if c['walk']: c['hopw'] = (l.get('t', 0), l.get('x', 0), None, None)
        if r[0] == 'back' and ins[2][2][1][1] == V('i'):
            s['waived'].add(r[1] // NPRIO); stats['waives'] += 1
            # THE WINDOW (Linear PEB-1169): the thread waived is inside a
            # release of its own, past its clearing of the owner word
            # and before its release's end, so its own giving back
            # finds the record lending elsewhere and marks no CPU;
            # or it is awake otherwise (woken, not yet the owner).
            d = s['cpu'][r[1] // NPRIO - 1]
            if d['clearing']: stats['waive_rel'] += 1
            elif not (d['asleep'] and g.get(('state', r[1] // NPRIO), 0) == BLOCKED): stats['waive_awake'] += 1
    elif h == '.cas':
        r = ref(c, ins[2]); touch(s, c, r, ins)
        old = g.get(r, 0)
        if r[0] == 'state':
            if old != BLOCKED: raise Bad(f'W: wake of a thread in state {old}')
            stats['wakes'] += 1
        if old == ev(c, ins[3]):
            g[r] = ev(c, ins[4])
            if r[0] == 'owner':
                for d in s['cpu']:
                    if r[1] in d['own']: raise Bad(f'M: lock {r[1]} taken while held')
                c['own'].append(r[1]); s['transit'].pop(me, None); stats['takes'] += 1
            if r[0] == 'gets':
                b = r[1]; c['retiring'] = b; stats['retires'] += 1
                for d in s['cpu']:
                    if b in d['own'] or d['clearing'] == b: raise Bad(f'X: lock {b} retired while held or released')
                if any(g.get(('on', t), 0) == b for t in range(1, len(s['cpu']) + 1)):
                    raise Bad(f'X: lock {b} retired with a thread enrolled')
                if g.get(('owner', b), 0) or g.get(('lts', b), 0) or g.get(('inh', b), 0) or b in s['transit'].values():
                    raise Bad(f'X: lock {b} retired with an owner, a turnstile, a loan or a thread in transit')
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); touch(s, c, r, ins)
        old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'owner':
            if old != me: raise Bad('M: a release by a thread that is not the owner')
            c['own'].remove(r[1]); c['clearing'] = r[1]
        if r[0] == 'on':
            if g[r] == 0: s['transit'][r[1]] = old; stats['pops'] += 1
            else:
                s['transit'].pop(me, None); s['waived'].discard(me); stats['blocks'] += 1
                s['enrol'][me] = s['enrol'].get(me, 0) + 1
        if r[0] == 'state':
            if g[r] == BLOCKED: c['asleep'] = 1
            if g[r] == RUNNING: c['asleep'] = 0
            if g[r] == RUNNABLE: c['stall'] = random.randrange(20, 400)
        if pc == PC_REC:
            stats['recycles'] += 1; c['recyc'] = 1
            s['enrol'][me] = s['enrol'].get(me, 0) + 1; s['waived'].discard(me)
            if g.get(('on', me), 0) or me in s['transit'] or c['own'] or c['held']:
                raise Bad(f'R: thread {me} recycled enrolled, in transit or holding')
            if any(g.get(('inh', b), 0) == me for b in range(1, NLOCKS + 1)):
                raise Bad(f'R: thread {me} recycled with a record lending to it')
            if 'zero' in OPTS: g[('ep', me)] = 0
        if r[0] == 'lent' and c['recyc'] and old != g.get(('back', r[1]), 0):
            raise Bad(f'R: thread {me} recycled with a loan counted')
        if pc == PC_RECEND: c['recyc'] = 0
        if pc == PC_RPUB: c['retiring'] = 0
        if r[0] == 'inh' and ins[2] == R('inh', V('rl')) and old: raise Bad('X: a retire found the record lending')
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
        if pc == PC_CMP and nxt != pc + 1: check_pass(s, c, stats)
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def check_pass(s, c, stats):
    """A: the joining line, at a pass of the re-check."""
    g, l = s['g'], c['l']
    o, l2, ch = l.get('o', 0), l.get('l2', 0), l.get('ch', 0)
    stats['passes'] += 1
    if not 1 <= l2 <= NLOCKS or not alive(g, l2): raise Bad(f'A: a pass at lock {l2}, which is dead')
    if g.get(('cls', l2), 0) + 1 != ch:
        raise Bad(f'A: a pass under chain {ch}; lock {l2} has chain {g.get(("cls", l2), 0) + 1}')
    if g.get(('on', o), 0) != l2: raise Bad(f'A: a pass with thread {o} not enrolled on {l2}')
    if s['enrol'].get(o, 0) != c['hopen']: raise Bad(f'A: a pass on another enrolment of record {o}')
    if ch not in c['held']: raise Bad('A: a pass with the chain not held')

def lent(g, t, p): return g.get(('lent', t * NPRIO + p), 0)
def back(g, t, p): return g.get(('back', t * NPRIO + p), 0)

def epri(g, t):
    b = g.get(('base', t), 0)
    for q in range(b):
        if back(g, t, q) != lent(g, t, q): return q
    return b

def check_claim(s, n):
    """The joining line's invariant, by pc (PLAN.md, "G8t", LEFT (a)):
    NOT YET PROVED, stated here so that it is run first. Of a thread:
    while its `on` word names a lock it is in its block path on that
    lock, past its exchange (`asleep`). Of a walker and the thread
    `o` it read: while the count is as read, the thread is enrolled
    on `l2` or on nothing, and then not between P2's count and its
    exchange (`same`); the chain read, while the thread is so
    enrolled, is `l2`'s (`scK`); past a pass, the thread is enrolled on
    `l2` and the chain held is `l2`'s (`pass`), and so of the lock the
    walk then stands at, with a thread asleep on it (`stand`). Of a
    release: the thread it pops is enrolled on its lock (`pop`). Three
    more of its clauses read no queue and are the first invariant's,
    proved: `tchK`, `e0le`, `chSc` (`I:`)."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    for k, c in enumerate(cpus):
        pc, L, me = c['pc'], c['l'], k + 1
        lv = lambda x: L.get(x, 0)
        on = G('on', me)
        if on and not (48 <= pc <= 241 and on == lv('l')): return f'asleep: cpu {k} pc {pc}'
        o = lv('o'); ep, ono = G('ep', o), G('on', o)
        if 169 <= pc <= 195 and ep == lv('e0'):
            opc = cpus[o - 1]['pc'] if 1 <= o <= n else 0
            if not (ono == lv('l2') or (ono == 0 and not 28 <= opc <= 47)):
                return f'same: cpu {k} pc {pc}, thread {o} on {ono} at {opc}'
        if 177 <= pc <= 195 and ep == lv('e0') and ono == lv('l2') and lv('sc') != G('cls', lv('l2')) + 1:
            return f'scK: cpu {k} pc {pc}'
        if 200 <= pc <= 203 or 206 <= pc <= 230:
            if ono != lv('l2') or lv('ch') != G('cls', lv('l2')) + 1 or not alive(g, lv('l2')):
                return f'pass: cpu {k} pc {pc}'
        if (pc == 231 or 92 <= pc <= 99 or 104 <= pc <= 170) and lv('ch') != 0:
            x = lv('x')
            if lv('ch') != G('cls', x) + 1 or not alive(g, x) or not any(G('on', t) == x for t in range(1, n + 1)):
                return f'stand: cpu {k} pc {pc}'
        if pc == 305 and G('on', lv('t')) != lv('l'): return f'pop: cpu {k} pops {lv("t")}'
    return None

def check(s, n, stats):
    g = s['g']; cpus = s['cpu']
    if INVCL is not None:
        bad = lendlock2_regen.check_inv(s, n, INVCL)
        if bad: raise Bad('I: ' + bad)
        bad = check_claim(s, n)
        if bad: raise Bad('K: ' + bad)
    held = set()
    for c in cpus: held.update(c['held'])
    busy = set(b for b in range(1, NLOCKS + 1) if chain(g, b) in held)
    rel = set(c['clearing'] for c in cpus if c['clearing'])
    enr = {b: [] for b in range(1, NLOCKS + 1)}
    for t in range(1, n + 1):
        b = g.get(('on', t), 0)
        if b:
            if not 1 <= b <= NLOCKS or not alive(g, b): raise Bad(f'D: thread {t} enrolled on {b}, no live lock')
            enr[b].append(t)
    lends = {}
    for b in range(1, NLOCKS + 1):
        i = g.get(('inh', b), 0)
        if i:
            lends[(i, g.get(('tepri', b), 0))] = lends.get((i, g.get(('tepri', b), 0)), 0) + 1
            if g.get(('waiters', b), 0) != 1: raise Bad(f'F: lock {b} lends to {i} with its flag clear')
        if enr[b] and g.get(('waiters', b), 0) != 1: raise Bad(f'G: {enr[b]} enrolled on {b} with its flag clear')
    quiet_all = not held and not rel and not any(c['walk'] for c in cpus) and not any(c['recyc'] for c in cpus)
    for t in range(1, n + 1):
        if cpus[t - 1]['recyc']: continue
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

def new_state(n):
    return {'g': {}, 'transit': {}, 'waived': set(), 'enrol': {},
            'cpu': [{'id': k, 'pc': 0, 'l': {}, 'held': [], 'own': [], 'clearing': 0, 'walk': 0, 'hops': 0,
                     'refused': 0, 'hopw': None, 'hopen': 0, 'asleep': 0, 'stall': 0, 'recyc': 0,
                     'retiring': 0} for k in range(n)]}

def run(seed, stats):
    random.seed(seed)
    n = NFIX or random.choice([2, 3, 4, 4, 6, 8])
    s = new_state(n)
    for step in range(STEPS):
        live = [k for k in range(n) if s['cpu'][k]['stall'] == 0]
        for c in s['cpu']:
            if c['stall']: c['stall'] -= 1
        awake = [k for k in live if not (s['cpu'][k]['asleep'] and s['g'].get(('state', k + 1), 0) == BLOCKED)]
        pool = awake or live or list(range(n))
        k = random.choice(pool)
        c = s['cpu'][k]; g = s['g']
        if random.random() < STALL and not c['asleep']: c['stall'] = random.randrange(50, 1500)
        ins = PROG[c['pc']]
        v = random.randrange(8)
        if ins[0] == '.choose':
            v = random.randrange(ev(c, ins[2]))
            if DEEP and ins[1] == 'l' and random.random() < 0.9:
                tc = c['l'].get('tc', 0)
                up = sorted((chain(g, b), b) for b in range(1, NLOCKS + 1) if alive(g, b) and chain(g, b) > tc)
                if up: v = up[0][1] - 1                      # a lock of the next class up
                if not tc and random.random() < 0.5: v = k % NLOCKS
            if DEEP and ins[1] == 'p' and c['pc'] < 6: v = (k + 1) % NPRIO
            if DEEP and ins[1] == 'hv' and ins[2] == ('.lit', NCLASS) and random.random() < 0.7:
                v = c['l'].get('rl', 1) - 1
            if ins[1] == 'op':
                x = random.random()
                v = 0 if x < 0.42 else (1 if x < 0.75 else (2 if x < 0.9 else (3 if x < 0.94 else 4)))
                spread = len(set(g.get(('cls', b), 0) for b in range(1, NLOCKS + 1))) == NLOCKS
                if DEEP and v == 4 and spread and random.random() < 0.9: v = 0   # the classes stand
        try:
            exec1(s, k, v, stats)
            check(s, n, stats)
        except Bad as e:
            print(f'seed {seed} n={n} step {step} cpu {k} pc {c["pc"]}: {e}')
            return False
    stats['steps'] += STEPS
    return True

# The directed schedules. Each is the run a variant fails on, found
# by reading (PLAN.md, "G8s"): no random run above reaches a walker
# held between its two readings across another thread's whole wake,
# section and exit. With no variant each must pass every check, the
# walker refused at its re-check; with its variant it must fail the
# check named. Threads are CPUs 0 to 3 (thread k + 1); locks 1 to 3.
def sched_run(name):
    n = 4; s = new_state(n); stats = {k: 0 for k in STAT_KEYS}; st = [0]
    g = s['g']
    def step(k, v=0):
        exec1(s, k, v, stats); check(s, n, stats); st[0] += 1
    def go(k, pc, ch=()):
        ch = list(ch); lim = 0
        while s['cpu'][k]['pc'] != pc:
            c = s['cpu'][k]
            step(k, ch.pop(0) if PROG[c['pc']][0] == '.choose' else 0)
            lim += 1
            if lim > 4000: raise Bad(f'sched: cpu {k} does not reach {pc} (at {c["pc"]})')
        assert not ch, 'sched: choices left over'
    IDLE = PC_IDLE
    def op(k, o, ch=(), to=IDLE): go(k, IDLE + 1, [o]); go(k, to, ch)
    def take(k, l, to=IDLE): op(k, 0, [l - 1], to)
    def release(k, to=IDLE): op(k, 1, (), to)
    def off(k): op(k, 2, (), PC_OFF)
    def on(k): go(k, IDLE)
    def recycle(k, base): op(k, 3, [base])
    def retire(k, l, cls, hv=NCLASS + 2): op(k, 4, [l - 1, hv, cls])
    def block(k, l, holder, to=PC_SLEEP):
        off(holder); take(k, l, to); on(holder)
    passes = lambda: stats['passes']
    try:
        if name == 'zero':
            # FAULT 1. Locks 1, 2, 3 of classes 0, 1, 2. T3 holds 3;
            # T2 holds 2 and sleeps on 3; T1 holds 1 and sleeps on 2;
            # w = T0 blocks on 1 and walks: at 1 it raises T1 on 2, at
            # 2 it lends to T2, reads T2's count (2: its first
            # enrolment) and lock 3, and lets go of chain 2. Held
            # there. T3 releases 3 (T2 popped); T2 takes 3, releases 3
            # and 2 (T1 popped), holds nothing, ends: recycled. T3
            # takes 3 again; the new thread in T2's record blocks on 3
            # for the first time. w goes on.
            W, T1, T2, T3 = 0, 1, 2, 3
            for k, b in ((W, 0), (T1, 3), (T2, 3), (T3, 3)): go(k, IDLE, [b])
            retire(T3, 2, 1); retire(T3, 3, 2)
            take(T3, 3); take(T2, 2); take(T1, 1)
            block(T2, 3, T3); take(T1, 2, PC_SLEEP)
            take(W, 1, PC_E0); go(W, PC_E0 + 1)       # hop 1's count: of T1
            assert s['cpu'][W]['l']['o'] == T1 + 1
            go(W, PC_E0); assert s['cpu'][W]['l']['o'] == T2 + 1 and s['cpu'][W]['l']['x'] == 2
            p0 = passes(); go(W, PC_P3)                        # e0, l2 = 3 read; chain 2 let go
            release(T3); go(T2, IDLE)                          # T2 takes 3
            release(T2); release(T2); recycle(T2, 3)
            take(T3, 3); block(T2, 3, T3)
            go(W, PC_SLEEP)
            what = f'the walker passed {passes() - p0} more times (1: at lock 2 only)'
            ok = passes() - p0 == 0
        elif name == 'clsread':
            # FAULT 2. Locks 1, 2 of classes 0, 1. T2 holds 2; T1 holds
            # 1 and sleeps on 2; w blocks on 1, lends to T1, reads that
            # T1 sleeps on 2. Held there. T2 releases 2 (T1 popped) and
            # gives its reference back; T1 takes 2, releases it, gives
            # its reference back; lock 2 is retired and its class word
            # is garbage. w goes on.
            W, T1, T2 = 0, 1, 2
            for k, b in ((W, 0), (T1, 3), (T2, 3), (3, 3)): go(k, IDLE, [b])
            retire(T2, 2, 1)
            take(T2, 2); take(T1, 1); block(T1, 2, T2)
            take(W, 1, PC_P3)
            release(T2); go(T1, IDLE); release(T1)
            op(T2, 4, [1, NCLASS + 2], PC_RCAS + 4)            # dead, the class word written over
            assert not alive(g, 2) and g[('cls', 2)] == NCLASS + 2
            go(W, PC_SLEEP)
            go(T2, IDLE, [2])
            what = 'the walker was refused under the stale chain'; ok = True
        elif name == 'nobump':
            # The third sketch. Lock 1 of class 0, lock 2 of class 1.
            # T2 holds 2; o = T1 holds 1 and sleeps on 2; w blocks on 1,
            # lends to o, reads o's count and lock 2, and reads o's
            # chain (2). Held before its ticket. T2 releases 2 (o
            # popped); o takes 2, releases it; lock 2 is retired and
            # made a lock of class 2. T2 takes it; o blocks on it
            # again, as far as its exchange of `on` (its chain is now
            # 3, held). w takes chain 2 and reads again.
            W, T1, T2 = 0, 1, 2
            for k, b in ((W, 0), (T1, 3), (T2, 3), (3, 3)): go(k, IDLE, [b])
            retire(T2, 2, 1)
            take(T2, 2); take(T1, 1); block(T1, 2, T2)
            take(W, 1, PC_P3 + 10)                    # the chain read: 2
            assert s['cpu'][W]['l']['ch'] == 2
            release(T2); go(T1, IDLE); release(T1)
            retire(T2, 2, 2); take(T2, 2)
            off(T2); take(T1, 2, PC_EP); on(T2)
            p0 = passes(); go(W, PC_SLEEP)
            what = f'the walker passed {passes() - p0} times'; ok = passes() == p0
        elif name == 'noclamp':
            # The second sketch. Lock 1 of class 1, lock 2 of class 2.
            # T2 holds 2; o = T1 holds 1 and sleeps on 2; w blocks on 1
            # (its chain 2), lends to o, reads o's count and lock 2.
            # Held there. T2 releases 2 (o popped); o takes 2 and
            # releases it, then releases 1: contended, so P2 names
            # chain 2, w's own, in o's record, and o waits for it. w
            # reads no chain above its own and returns.
            W, T1, T2 = 0, 1, 2
            for k, b in ((W, 0), (T1, 3), (T2, 3), (3, 3)): go(k, IDLE, [b])
            retire(T2, 1, 1); retire(T2, 2, 2)
            take(T2, 2); take(T1, 1); block(T1, 2, T2)
            take(W, 1, PC_P3)
            release(T2); go(T1, IDLE); release(T1)
            release(T1, PC_P2[1] + 5)
            c0 = stats['clamped']; go(W, PC_SLEEP)
            what = f'clamped {stats["clamped"] - c0} time'; ok = stats['clamped'] == c0 + 1
        elif name == 'hopstore':
            # The first sketch. Locks 1, 2, 3 of classes 0, 1, 2. T3
            # holds 3; T2 holds 2 and sleeps on 3; w1 = T1 holds 1 and
            # blocks on 2: it reads T2's chain, 3, by P3, raises T2 on
            # 3, and sleeps on 2. w2 = T0 blocks on 1 and reads w1's
            # chain.
            W2, W1, T2, T3 = 0, 1, 2, 3
            for k, b in ((W2, 0), (W1, 0), (T2, 3), (T3, 3)): go(k, IDLE, [b])
            retire(T3, 2, 1); retire(T3, 3, 2)
            take(T3, 3); take(T2, 2); take(W1, 1)
            block(T2, 3, T3)
            h0 = stats['hops']; take(W1, 2, PC_SLEEP)
            assert stats['hops'] == h0 + 1
            p0 = passes()
            take(W2, 1, PC_SLEEP)
            what = f'the second walker passed {passes() - p0} time, under the true chain'
            ok = passes() == p0 + 1
        elif name == 'lastclass':
            # The bound. Locks 1, 2, 3 of classes 0, 1, 2, the last. T3
            # holds 3; T2 (base 3) holds 2 and sleeps on 3; w = T1
            # (base 0) holds 1 and blocks on 2: it must raise T2 on
            # lock 3, whose chain is the last.
            W1, T2, T3 = 1, 2, 3
            for k, b in ((0, 0), (W1, 0), (T2, 3), (T3, 3)): go(k, IDLE, [b])
            retire(T3, 2, 1); retire(T3, 3, 2)
            take(T3, 3); take(T2, 2); take(W1, 1)
            block(T2, 3, T3)
            h0 = stats['hops']; take(W1, 2, PC_SLEEP)
            what = f'the walker made {stats["hops"] - h0} hops to the last chain'
            ok = stats['hops'] == h0 + 1 and g.get(('tpri', T2 + 1), 9) == 0
        else:
            raise SystemExit(f'no schedule {name}')
    except Bad as e:
        print(f'sched={name}: step {st[0]}, pcs {[c["pc"] for c in s["cpu"]]}: {e}'); print('FAIL'); sys.exit(1)
    print(f'sched={name}: {st[0]} steps, every check held; {what}')
    print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)

# `selftest`: each schedule passes as the listing stands and fails
# the check named with its variant.
EXPECT = {'zero': 'A: a pass on another enrolment', 'clsread': 'D: cls[2] of a dead lock',
          'nobump': 'A: a pass under chain 2', 'noclamp': 'O: chain 2 wanted under [2]',
          'hopstore': 'A: a pass under chain 3',
          'lastclass': 'J: 3 is lent 0 by lock 2'}
def selftest():
    import subprocess
    ok = True
    for name, want in EXPECT.items():
        for var in ('', 'shortbound' if name == 'lastclass' else name):
            r = subprocess.run([sys.executable, os.path.abspath(__file__), f'sched={name}'] + ([var] if var else []),
                               capture_output=True, text=True)
            good = (r.returncode == 0) if not var else (r.returncode == 1 and want in r.stdout)
            print(('ok   ' if good else 'BAD  ') + f'sched={name} {var or "(the listing)"}: ' + r.stdout.strip().splitlines()[0][:150])
            ok = ok and good
    print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)

STAT_KEYS = ('steps', 'takes', 'fast', 'blocks', 'pops', 'wakes', 'walks', 'hops', 'passes', 'clamped',
             'refused', 'waives', 'recycles', 'retires', 'quiet', 'covered', 'hopping', 'quiet_all',
             'e1', 'e1_waived', 'waive_rel', 'waive_awake')

def main():
    if 'selftest' in OPTS: selftest()
    if SCHED: sched_run(SCHED)
    stats = {k: 0 for k in STAT_KEYS}
    ok = True
    for r in range(RUNS):
        if not run(SEED0 + r, stats): ok = False; break
    print(' '.join(f'{k}={v}' for k, v in stats.items()))
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)

if __name__ == '__main__':
    main()
