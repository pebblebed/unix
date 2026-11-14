# Copyright 2026 Pebblebed Management Company, LLC.
# A thread's making and its end in the scheduler's real program, on
# executions (threads/life2.lean; HACKING.md, traps: check an
# invariant on executions before proving it). The program is read
# from life2.lean's progL literal and run by model/Sem.lean's
# semantics, transliterated. Checked after every step:
#   - the arrival: its compare-and-swap never fails, is aimed at the
#     target the work named, and never at an exited thread
#     (thread_life_thm.lean, `wake_not_zombie`, with the discipline in
#     the program);
#   - the lifetime theorem (`recycle_published`, `recycle_unlisted`,
#     `zombie_states`): the record thread_free resets has exited, is
#     published BLOCKED, is owned by no CPU, is no arrival's target,
#     is enrolled nowhere, and one CPU is at a thread_free;
#   - the cache (thread_alloc.lean, `handed_once`, `cache_ok`): its
#     list is a chain without repeats of records that are BLOCKED,
#     not exited, not enrolled, in no hand and run by no CPU;
#   - the token (thread_wakers.lean, `park`): an enrolled thread has
#     not exited and is BLOCKED or on its way to be;
#   - the floating-point state (arch/x86_64/hal/fpu_loop.lean, `Sched`
#     and `FInv`, with the two windows this program adds: a new
#     thread's copy of its start block and thread_free's reset), and
#     the fork: a start block holds its maker's state at the fork,
#     and a new thread's state after its first act is that.
#   - the token (threads/life2_tok.lean; `token` below has each clause
#     under its Lean name): a worker is unborn, cached, in one CPU's
#     hand (firmly, or tentatively while a taker has its enrolment and
#     has not read it BLOCKED), enrolled, its own, or exited; unborn,
#     cached and firmly held are BLOCKED, not exited, not enrolled;
#     enrolled or tentatively held has not exited and is BLOCKED, or
#     its CPU is armed for a SCHED_BLOCK switch, or it is switched
#     from and being published; an exiting thread's CPU is so armed;
# Counted: threads made, of them on a recycled record, exits, frees,
# wakes, returns to ring 3 and those that skip the load.
# `mut` runs a wrong program, which must fail:
#   noblocked  the reaper frees a zombie without reading its state (caught by the
#              token's `firm` alone: the other checks let it by in 200 runs)
#   anywake    the waker takes a thread without the enrolment's swap
#   norecheck  the waker names what it took without reading its state
#   nomark     neither a new thread's first act nor thread_free's
#              reset clears the record's mark
# and one that must not (`nomark1`: only the first act's clear is
# gone; the reset's is enough, and the first act's would be without
# the reset's).
# From the repository root:
#   python3 threads/life2_sim.py [runs] [mut]
# and, under x86-TSO (the section before `main`, below):
#   python3 threads/life2_sim.py tso [runs] [mut]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'life2.lean')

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
LEN = 161
W0, WEND = 7, 7 + LEN
def W2(p): return p + LEN                    # whole2.lean's pc p, here
SWITCH = [i for i, x in enumerate(PROG) if x[0] == '.switch'][0]
ENTRY = SWITCH + 1
assert N == 400 and SWITCH == W2(182), (N, SWITCH)
def find(pred): return [i for i, x in enumerate(PROG) if pred(x)]
def one(pred):
    r = find(pred); assert len(r) == 1, r; return r[0]
def is_store(w, idx): return lambda x: x[0] == '.store' and x[1][1] == w and x[1][2] == ('.var', idx)
ARR_CAS = one(lambda x: x[0] == '.cas' and x[2][1] == 'state' and x[3] == ('.lit', 0) and x[4] == ('.lit', 3))
assert ARR_CAS == W2(25)
CLI = one(lambda x: x == ('.label', 'cli'))
FD = CLI - 18                                # fpu_loop.lean's pc p of the return and ring 3 is p + FD
EX = one(lambda x: x[0] == '.choose' and x[1] == 'v' and x[2] == ('.lit', 4) and False) if False else \
     [i for i in find(lambda x: x[0] == '.choose' and x[1] == 'v') if i < CLI][0]
ED = EX - 12                                 # and of exec's write is p + ED
FA = one(is_store('start', 'self')) - 4      # the first act: FA mark, FA+1 load, FA+2 area, FA+3 ghost, FA+4 start
assert PROG[FA] == ('.store', ('Ref.at', 'fcpu', ('.var', 'self')), ('.lit', 0))
RST = one(is_store('fcpu', 'ct'))            # thread_free's reset: RST mark, +1 area, +2 val, +3 dead
assert PROG[RST + 3][1][1] == 'dead'
RSEEN = one(lambda x: x[0] == '.br' and x[1][0] == '.eq' and x[1][1] == ('.var', 'rseen'))
WCAS = one(lambda x: x[0] == '.cas' and x[2][1] == 'enr')
POP_END = find(lambda x: x[0] == '.fetchAdd' and x[2][1] == 'tc_owner')
STALL = (WCAS, WCAS + 1, WCAS + 2)
CREATE_SB = one(is_store('sblk', 'ct'))
TGSET = find(lambda x: x == ('.assign', 'tg', ('.var', 'ct')))[0]
EXIT_DEAD = one(lambda x: x[0] == '.store' and x[1][1] == 'dead' and x[2] == ('.lit', 1))
UNEW = one(lambda x: x[0] == '.cas' and x[2][1] == 'born')

TSO = len(sys.argv) > 1 and sys.argv[1] == 'tso'
if TSO: del sys.argv[1]
MACH = ''
if TSO and len(sys.argv) > 1 and sys.argv[1] in ('nofifo', 'early'):
    MACH = sys.argv[1]; del sys.argv[1]
MUT = sys.argv[2] if len(sys.argv) > 2 else ''
if MUT == 'noblocked':
    PROG[RSEEN] = ('.label', 'mut')
elif MUT == 'anywake':
    PROG[WCAS] = ('.assign', 'wo', ('.lit', 1))
elif MUT == 'norecheck':
    assert PROG[WCAS + 3][0] == '.br' and PROG[WCAS + 3][1][1] == ('.var', 'ws')
    PROG[WCAS + 3] = ('.label', 'mut')
elif MUT == 'nomark':
    PROG[FA] = ('.label', 'mut')
    PROG[RST] = ('.label', 'mut')
elif MUT == 'nomark1':
    PROG[FA] = ('.label', 'mut')
elif MUT:
    raise SystemExit('unknown mutation ' + MUT)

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

class Bad(Exception):
    pass

def exec1(s, k, v, prog=None):
    """One step of CPU k; model/Sem.lean's step."""
    g, c = s['g'], s['cpu'][k]
    if c['pc'] >= N:
        return
    ins = (prog or PROG)[c['pc']]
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
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = gget(g, r); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v % b if b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label', '.fence'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def L_(c, x): return c['l'].get(x, 0)
def inwork(pc): return W0 <= pc < WEND
BLOCKED, RUNNING, RUNNABLE, WAKING = 0, 1, 2, 3
NCPU, WORKERS = 4, range(5, 13)

def run(c):
    if c['pc'] in (ENTRY, ENTRY + 1) and L_(c, 'fresh') == 1:
        return L_(c, 't')
    return L_(c, 'self')
def picked(c, t):
    return L_(c, 'next') == t and (W2(114) <= c['pc'] <= W2(127) or W2(147) <= c['pc'] <= W2(182))
def switched(g, c, t):
    return g.get(('prev', c['id']), 0) == t and W2(183) <= c['pc'] <= W2(229) and not W2(225) <= c['pc'] <= W2(227)
def owns(g, c, t):
    return (c['pc'] >= 2 and run(c) == t) or picked(c, t) or switched(g, c, t)
def aimed(c, t):
    """The work named `t` as this call's arrival and the swap is not yet made."""
    return L_(c, 'hv') == 1 and L_(c, 'tg') == t and (TGSET < c['pc'] <= ARR_CAS)
def in_hand(c, t):
    """thread_alloc returned `t` to this CPU and it has not yet been named a target."""
    return False

RING3 = [p + FD for p in (29, 30, 31, 33, 34, 35)]
MARKED = [p + FD for p in (22, 23, 24, 29, 30, 31, 32, 33, 34, 35)]
VDIRTY = [p + FD for p in (26, 27, 32, 33, 34, 35)]
BD_SELF = [15 + ED] + [p + FD for p in (33, 34, 35)] + [FA + 3]
BD_CT = [RST + 2]

def check(s, n):
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    for k in range(n):
        c = cpus[k]; pc = c['pc']
        if not inwork(pc): continue
        self_ = L_(c, 'self')
        if G('current', k) != self_:
            raise Bad(f'current: cpu {k} at {pc} self {self_} current {G("current", k)}')
        for j in range(k):
            if inwork(cpus[j]['pc']) and L_(cpus[j], 'self') == self_:
                raise Bad(f'unique: cpus {j} and {k} both run {self_}')
        if pc in RING3 and G('reg', k) != G('val', self_):
            raise Bad(f'user_registers: cpu {k} at {pc} thread {self_}')
        if MUT: continue
        if pc in MARKED and not (G('owner', k) == self_ and G('fcpu', self_) == k + 1):
            raise Bad(f'marked: cpu {k} at {pc}')
        if pc == FA + 4 and G('val', self_) != G('want', self_):
            raise Bad(f'fork: thread {self_} begins with {G("val", self_)}, its maker had {G("want", self_)}')
    if MUT in ('noblocked', 'anywake', 'norecheck'): token(s, n)
    if MUT: return
    def at(pcs, loc, t): return any(cpus[k]['pc'] in pcs and L_(cpus[k], loc) == t for k in range(n))
    for t in range(0, 14):
        if G('area', t) != G('val', t) and not (at(BD_SELF, 'self', t) or at(BD_CT, 'ct', t)):
            raise Bad(f'area_is_state: thread {t}')
        if G('start', t) == 1 and G('sblk', t) != G('want', t):
            raise Bad(f'start block of {t}')
        st = G('state', t)
        if G('dead', t) == 1:
            if st not in (RUNNING, BLOCKED): raise Bad(f'zombie_states: {t} in state {st}')
            if G('enr', t): raise Bad(f'zombie {t} enrolled')
        if G('enr', t) == 1 and t in WORKERS:
            if not (st == BLOCKED or (st == RUNNING and any(owns(g, cpus[k], t) for k in range(n)))):
                raise Bad(f'park: enrolled {t} in state {st}')
    for k in range(n):
        t = G('owner', k)
        if G('fcpu', t) == k + 1 and G('reg', k) != G('area', t):
            if not (cpus[k]['pc'] in VDIRTY and L_(cpus[k], 'self') == t):
                raise Bad(f'V: cpu {k} thread {t}')
    # the cache
    chain = []; x = G('chead', 0)
    inpush = [k for k in range(n) if False]
    while x != 0:
        if x in chain or len(chain) > 20: raise Bad(f'cache: loop at {x}: {chain}')
        chain.append(x); x = G('reap_next', x)
    for t in chain:
        if G('state', t) != BLOCKED or G('dead', t) or G('enr', t):
            raise Bad(f'cache: {t} cached in state {G("state", t)} dead {G("dead", t)} enr {G("enr", t)}')
        if any(owns(g, cpus[k], t) or aimed(cpus[k], t) for k in range(n)):
            raise Bad(f'cache: {t} cached and owned or aimed at')
    frees = [k for k in range(n) if RST <= cpus[k]['pc'] <= RST + 3]
    if len(frees) > 1: raise Bad(f'two CPUs at thread_free: {frees}')
    token(s, n)

# The token (threads/life2_tok.lean): a worker's one place at each
# moment, made of the program's own words. Each clause below is a
# field of that module's `TC` (one CPU's locals) or `TT` (the system),
# under the same name.
PUB = set(range(344, 354)) | {356, 389, 390}
def wk(t): return t > NCPU
def firm(c, t):
    """`t` is in this CPU's hand and nobody else can move it."""
    pc = c['pc']; l = lambda x: L_(c, x)
    return ((43 <= pc <= 52 and l('ct') == t) or (80 <= pc <= 108 and l('ct') == t)
            or (((pc == 93 and l('ub') == 0) or pc == 94) and l('u') == t)
            or ((109 <= pc <= 182 or (pc == 183 and l('more') == 1) or 184 <= pc <= 186)
                and l('hv') == 1 and l('tg') == t)
            or (((pc == 117 and l('ws') == 0) or pc in (118, 119)) and l('wx') == t))
def tent(c, t):
    """The taker has `t`'s enrolment and has not yet read it BLOCKED."""
    pc = c['pc']; l = lambda x: L_(c, x)
    return ((pc == 115 and l('wo') == 1) or pc == 116 or (pc == 117 and l('ws') != 0)
            or pc == 121) and l('wx') == t
def armed(g, c):
    """On the way to a switch with SCHED_BLOCK recorded, by pc."""
    pc = c['pc']; l = lambda x: L_(c, x)
    if pc == 168: return l('xop') == 1
    if pc in (169, 170): return l('op') == 1
    if pc == 171: return True
    if pc == 172: return l('idl') == c['id'] + 1
    if pc == 174: return True
    if 175 <= pc <= 339:
        if l('st') != 2: return False
        if pc in (322, 323, 325, 326) or 328 <= pc <= 332: return False
        if pc in (321, 324, 327): return l('keep') == 0
        if pc in (335, 337): return l('dosw') == 1
        return True
    if 340 <= pc <= 343: return g.get(('prevst', c['id']), 0) == 2
    return False
def way(g, c, t):
    return L_(c, 'self') == t and (c['pc'] == 167 or (168 <= c['pc'] <= 343 and armed(g, c)))
def pubw(g, c, t):
    return c['pc'] in PUB and g.get(('prev', c['id']), 0) == t and g.get(('prevst', c['id']), 0) == 2
def exiting(c): return L_(c, 'role') == 6 and L_(c, 'self') != c['id'] + 1

def token(s, n):
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    Lc = []; x = G('chead', 0)
    while x != 0:
        if x in Lc or len(Lc) > 20: raise Bad(f'tok cache: loop at {x}: {Lc}')
        Lc.append(x); x = G('reap_next', x)
    for k in range(n):
        c = cpus[k]; pc = c['pc']; l = lambda x: L_(c, x)
        def need(name, ok):
            if not ok: raise Bad(f'tok {name}: cpu {k} at {pc} locals {c["l"]}')
        if 10 <= pc <= 108: need('hv0', l('hv') == 0)
        if 109 <= pc <= 182: need('hv01', l('hv') <= 1)
        if pc == 183 and l('more') == 1: need('m183', l('hv') == 1)
        if pc == 230: need('m230', l('more') == 0)
        if 184 <= pc <= 186: need('hv1', l('hv') == 1)
        if pc == 185: need('t185', l('t') + 5 == l('tg'))
        if pc == 186: need('t186', l('t') == l('tg'))
        if pc == 108: need('c108', l('tg') == l('ct'))
        if pc == 119: need('w119', l('tg') == l('wx'))
        if 39 <= pc <= 42: need('ctrz', l('ct') == l('rz'))
        if 151 <= pc <= 164: need('xex', exiting(c))
        if pc in (163, 164): need('x163', l('xop') == 1)
        if pc in (165, 166, 167): need('x165', not exiting(c))
        if pc in (166, 167): need('x166', l('xop') == 1 and l('self') != k + 1)
        if 168 <= pc <= 343 and exiting(c): need('arm', armed(g, c))
        if 43 <= pc <= 52: need('rctW', 5 <= l('ct') <= 12)
        if 80 <= pc <= 108: need('ctW', l('ct') == 0 or 5 <= l('ct') <= 12)
        if 102 <= pc <= 108: need('ctN', l('ct') != 0)
        if pc == 78: need('nz78', l('ct') != 0)
        if pc == 91: need('u91', l('u') < 8)
        if 92 <= pc <= 94: need('uW', 5 <= l('u') <= 12)
        if pc == 113: need('wx113', l('wx') < 8)
        if 114 <= pc <= 121: need('wxW', 5 <= l('wx') <= 12)
        if (109 <= pc <= 182 or (pc == 183 and l('more') == 1) or 184 <= pc <= 186) and l('hv') == 1:
            need('tgW', 5 <= l('tg') <= 12)
        if pc == 115 and l('wo') == 1 and l('hv') == 1: need('tgwx5', l('tg') != l('wx'))
        if pc in (116, 117, 121) and l('hv') == 1: need('tgwx', l('tg') != l('wx'))
        if pc in (51, 52): need('hHead', l('h') == G('chead', 0))
        if pc == 52: need('lnk52', G('reap_next', l('ct')) == l('h'))
        if pc in (77, 78, 79): need('ctHead', l('ct') == G('chead', 0))
        if pc == 79: need('h79', l('ct') != 0 and l('h') == G('reap_next', l('ct')))
    for t in Lc:
        if not wk(t): raise Bad(f'tok mem: {t} on the cache {Lc}')
    for t in range(0, 20):
        def need(name, ok):
            if not ok: raise Bad(f'tok {name}: thread {t} state {G("state", t)} born {G("born", t)} '
                                 f'dead {G("dead", t)} enr {G("enr", t)} cache {Lc} '
                                 f'cpus {[(c["pc"], c["l"].get("self", 0)) for c in cpus]}')
        if G('born', t) != 0: need('bornR', 5 <= t <= 12)
        need('enr01', G('enr', t) <= 1)
        need('dead01', G('dead', t) <= 1)
        if not wk(t): continue
        F = [k for k in range(n) if firm(cpus[k], t)]
        T = [k for k in range(n) if tent(cpus[k], t)]
        quiet = G('state', t) == BLOCKED and G('dead', t) == 0 and G('enr', t) == 0 and t not in Lc
        if G('born', t) == 0: need('unborn', quiet and not F and not T)
        if F: need('firm', G('born', t) != 0 and quiet)
        need('handU', len(set(F) | set(T)) <= 1)
        if t in Lc: need('cached', G('born', t) != 0 and G('state', t) == BLOCKED and G('dead', t) == 0
                         and G('enr', t) == 0)
        if T: need('tentE', G('enr', t) == 0)
        if G('enr', t) == 1 or T:
            parked = G('state', t) == BLOCKED or any(way(g, cpus[k], t) or pubw(g, cpus[k], t) for k in range(n))
            need('park', G('born', t) != 0 and G('dead', t) == 0 and t not in Lc and parked)

COUNT = {'made': 0, 'recycled': 0, 'exit': 0, 'free': 0, 'wake': 0, 'ring3': 0, 'skip': 0, 'switch': 0}

def pre_check(s, n, k):
    """What must hold of the instruction CPU k is about to execute."""
    g = s['g']; c = s['cpu'][k]; pc = c['pc']
    G = lambda w, i: g.get((w, i), 0)
    if pc == ARR_CAS:
        t = L_(c, 't')
        if t != L_(c, 'tg'): raise Bad(f'arrival aimed at {t}, target {L_(c, "tg")}')
        if G('dead', t): raise Bad(f'wake_not_zombie: arrival at exited {t}')
        if G('state', t) != BLOCKED: raise Bad(f'arrival at {t} in state {G("state", t)}')
    if pc == RST and not MUT:
        t = L_(c, 'ct')
        if t not in WORKERS: raise Bad(f'free of {t}')
        if G('dead', t) != 1: raise Bad(f'recycle: {t} has not exited')
        if G('state', t) != BLOCKED: raise Bad(f'recycle_published: {t} in state {G("state", t)}')
        if G('enr', t): raise Bad(f'recycle: {t} enrolled')
        for j in range(n):
            if owns(g, s['cpu'][j], t): raise Bad(f'recycle: {t} owned by cpu {j}')
            if aimed(s['cpu'][j], t): raise Bad(f'recycle: {t} is cpu {j} arrival target')
        z = G('zombies', 0); seen = 0
        for head in (G('zombies', 0), G('reaping', 0)):
            x = head; i = 0
            while x != 0 and i < 20:
                if x == t: raise Bad(f'recycle_unlisted: {t} still listed')
                x = G('reap_next', x); i += 1

def one_run(seed, n, steps):
    rng = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    lives = {}
    stall = {}
    for i in range(steps):
        k = rng.randrange(n)
        c = s['cpu'][k]; pc = c['pc']
        # a waker held around its take, now and then: the window a
        # thread needs to be woken by another, run and enrol again
        if pc in STALL and n > 1:
            if k not in stall and rng.random() < 0.3:
                stall[k] = rng.randrange(200, 3000)
            if stall.get(k, 0) > 0:
                stall[k] -= 1
                continue
        stall.pop(k, None)
        self0 = L_(c, 'self')
        try:
            pre_check(s, n, k)
            if pc == ARR_CAS:
                t = L_(c, 't')
                if s['g'].get(('start', t), 0) == 1:
                    COUNT['made'] += 1
                    if lives.get(t): COUNT['recycled'] += 1
                    lives[t] = 1
                else: COUNT['wake'] += 1
            if pc == EXIT_DEAD: COUNT['exit'] += 1
            if pc == RST: COUNT['free'] += 1
            if pc == 31 + FD: COUNT['ring3'] += 1
            if pc == 22 + FD: COUNT['skip'] += 1
            if pc == SWITCH: COUNT['switch'] += 1
            exec1(s, k, rng.randrange(1 << 16))
            check(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {i} (cpu {k} from pc {pc}, running {self0}): {e}')

# ---------------------------------------------------------------
# x86-TSO (model/Switch.lean's machine: `stepF`, `flushF`).
#   python3 threads/life2_sim.py tso [runs] [mut]
#   python3 threads/life2_sim.py tso nofifo [runs]   a wrong machine
#   python3 threads/life2_sim.py tso early [runs]    a wrong machine
# Every CPU has a store buffer. A store, a switch's save and a
# prepared context go to it; a load and a switch's resume see it
# over memory and the table; a read-modify-write drains it; a flush
# moves its oldest entry out. Random schedules, in which now and
# then a buffer is held (nothing leaves it but by its CPU's own
# read-modify-write) and a CPU stalls where a stale read can be made.
# Checked after every step and every flush:
#   - every check above, of the drained view (every buffer emptied,
#     in CPU order), and the arrival's and the reset's also of
#     memory as the CPU at them sees it;
#   - `outside`: a CPU outside the windows `WIN` has nothing pending
#     (the windows are the least set that holds every store, the
#     switch and the prepared context and is closed under the
#     successors of its instructions that do not drain);
#   - `no_stale_load`: no CPU is at the switch about to resume a
#     thread whose save is in another CPU's buffer;
#   - `pending_running`: a thread whose save is pending is RUNNING or
#     WAKING in memory;
#   - the stable set. A plain load in a window may be replayed late
#     by model/Switch.lean's lagging state: after every entry that
#     was pending when it was made has left the buffer. `UNSTABLE`
#     counts, by pc, the loads whose word another CPU changed in
#     memory before that. The stable set claimed (`STAB`, by pc: the
#     CPU's own words; the words of the thread it runs; the cache's
#     count under its lock; the zombie's link under the reaper's
#     flag) must count none. Two loads are not in it and are counted:
#     34, the reaper's read of a zombie's state with its own store of
#     `reaping` pending (the zombie's last CPU publishes it BLOCKED
#     meanwhile), and 154, thread_exit's first read of `zombies` (a
#     reaper's exchange or another exit's compare-and-swap changes it
#     before the reader's buffer drains);
#   - the comparison program `PROG2` (threads/life2_tso_prog.lean):
#     `PROG` with the two stores of `reaping` (30, 37) made exchanges
#     that return what the local already holds, and the read at 154
#     a read of any value below 13. Its machine is run beside the
#     first, the flush of a leading store of `reaping` being no step
#     of it. After every step the CPUs are equal, its buffers are the
#     first machine's without their leading
#     stores of `reaping`, its memory is the first's with those
#     applied; and no load of its windows is unstable (`UNSTABLE2`).
# The wrong machines must fail: `nofifo` lets any entry leave a
# buffer, not the oldest (a thread is published before its save);
# `early` lets a compare-and-swap act on memory without draining its
# CPU's buffer.
def _least_windows(prog):
    W = set(p for p in range(N) if prog[p][0] in ('.store', '.switch', '.ctxinit'))
    todo = list(W)
    while todo:
        p = todo.pop(); ins = prog[p]
        if ins[0] in ('.fetchAdd', '.cas', '.xchg', '.fence'): continue
        nx = [p + 1, ins[2]] if ins[0] == '.br' else [ins[1]] if ins[0] == '.jmp' else \
             [ENTRY] if ins[0] == '.switch' else [p + 1]
        for q in nx:
            if q not in W:
                W.add(q)
                if q < N: todo.append(q)
    return W

PROG2 = list(PROG)
assert PROG[30] == ('.store', ('Ref.scalar', 'reaping'), ('.var', 'rz'))
assert PROG[37] == ('.store', ('Ref.scalar', 'reaping'), ('.var', 'rn'))
assert PROG[154] == ('.load', 'xold', ('Ref.scalar', 'zombies'))
PROG2[30] = ('.xchg', 'hv', ('Ref.scalar', 'reaping'), ('.var', 'rz'))
PROG2[37] = ('.xchg', 'rz', ('Ref.scalar', 'reaping'), ('.var', 'rn'))
PROG2[154] = ('.choose', 'xold', ('.lit', 13))
WIN = _least_windows(PROG)
WIN2 = _least_windows(PROG2)
EARLY = ('reaping', 0)

# The stable set, by the pc of a windowed load: why no other CPU
# writes the word while the loader may lag.
OWN = 'own'        # the CPU's control block, registers, owner
RUNS = 'runs'      # a word of the thread the CPU runs
QUEUE = 'queue'    # a FIFO's head or tail, inside an insert under its lock
CACHE = 'cache'    # the cache's count, under the cache's lock
ZLINK = 'zlink'    # the link of the zombie at the head of `reaping`, under `reap_busy`
def stab_class(prog, pc):
    r = prog[pc][2]; w = r[1]
    idx = r[2] if r[0] == 'Ref.at' else None
    if idx in (('.cpu',), ('.var', 'me')): return OWN
    if idx == ('.var', 'self') and w in ('start', 'sblk', 'area', 'fcpu', 'val'): return RUNS
    if idx == ('.var', 'ei') and w in ('qhead', 'qtail'): return QUEUE
    if w == 'cfree': return CACHE
    if w == 'reap_next' and idx == ('.var', 'rz'): return ZLINK
    return None
STAB = {p: stab_class(PROG, p) for p in sorted(WIN) if p < N and PROG[p][0] == '.load'}
STAB2 = {p: stab_class(PROG2, p) for p in sorted(WIN2) if p < N and PROG2[p][0] == '.load'}
if not MUT:
    assert [p for p in STAB if STAB[p] is None] == [34, 154], STAB
    assert all(STAB2.values()) and 34 not in STAB2 and 36 not in STAB2, STAB2
UNSTABLE, UNSTABLE2, LOADS = {}, {}, {}
NOREL = False                                # set by a script that changes PROG after this point
TSTALL = (34, 35, 116, 117, 154, 155, 156, 390, 391)

class Mach:
    """model/Switch.lean's machine on one program."""
    def __init__(self, prog, n, win, unstable):
        self.prog, self.n, self.win, self.unstable = prog, n, win, unstable
        self.g = {}; self.ctx = {}
        self.cpu = [{'pc': 0, 'id': k, 'l': {}} for k in range(n)]
        self.buf = [[] for _ in range(n)]
        self.eid = 0
        self.watch = {}                      # key -> [[cpu, pc, last entry id, flagged]]
    def see(self, k, key):
        for e in reversed(self.buf[k]):
            if e[0] == 'st' and e[1] == key: return e[2]
        return self.g.get(key, 0)
    def wrote(self, k, key, val):
        """CPU k's write reaches memory."""
        if self.g.get(key, 0) != val:
            for w in self.watch.get(key, ()):
                if w[0] != k and not w[3]:
                    w[3] = True
                    self.unstable[w[1]] = self.unstable.get(w[1], 0) + 1
        self.g[key] = val
    def left(self, k, eid):
        """CPU k's entries up to `eid` have left its buffer."""
        for key in list(self.watch):
            ws = [w for w in self.watch[key] if not (w[0] == k and w[2] <= eid)]
            if ws: self.watch[key] = ws
            else: del self.watch[key]
    def apply(self, k, e):
        if e[0] == 'st': self.wrote(k, e[1], e[2])
        else: self.ctx[e[1]] = e[2]
        self.left(k, e[3])
    def flush(self, k, i=0):
        self.apply(k, self.buf[k].pop(i))
    def drain(self, k):
        while self.buf[k]: self.flush(k)
    def push(self, k, e):
        self.eid += 1; self.buf[k].append(e + (self.eid,))
    def step(self, k, v, given=None):
        """One instruction of CPU k. Returns what a load read."""
        c = self.cpu[k]; pc = c['pc']
        if pc >= N: return None
        ins = self.prog[pc]; h = ins[0]; l = c['l']
        if h == '.store':
            self.push(k, ('st', ref(c, ins[1]), ev(c, ins[2]))); c['pc'] = pc + 1
        elif h == '.switch':
            a = ev(c, ins[1]); b = ev(c, ins[2])
            self.push(k, ('sv', a, {'pc': pc + 1, 'l': dict(l)}))
            tgt = None
            for e in reversed(self.buf[k]):
                if e[0] == 'sv' and e[1] == b: tgt = e[2]; break
            if tgt is None: tgt = self.ctx.get(b, {'pc': 0, 'l': {}})
            c['pc'] = tgt['pc']; c['l'] = dict(tgt['l'])
        elif h == '.ctxinit':
            self.push(k, ('sv', ev(c, ins[1]), {'pc': ins[2], 'l': dict(l)})); c['pc'] = pc + 1
        elif h in ('.fetchAdd', '.cas', '.xchg', '.fence'):
            if not (MACH == 'early' and h == '.cas'): self.drain(k)
            if h != '.fence':
                r = ref(c, ins[2]); old = self.g.get(r, 0)
                if h == '.fetchAdd': self.wrote(k, r, old + ev(c, ins[3]))
                elif h == '.xchg': self.wrote(k, r, ev(c, ins[3]))
                elif old == ev(c, ins[3]): self.wrote(k, r, ev(c, ins[4]))
                l[ins[1]] = old
            c['pc'] = pc + 1
        elif h == '.load':
            key = ref(c, ins[2]); val = self.see(k, key)
            if self.buf[k] and not any(e[0] == 'st' and e[1] == key for e in self.buf[k]):
                self.watch.setdefault(key, []).append([k, pc, self.buf[k][-1][3], False])
                if self.prog is PROG: LOADS[pc] = LOADS.get(pc, 0) + 1
            l[ins[1]] = val; c['pc'] = pc + 1
            return val
        elif h == '.choose':
            b = ev(c, ins[2])
            if given is not None: l[ins[1]] = given if given < b else 0   # model/Sem.lean's
            else: l[ins[1]] = v % b if b else 0
            c['pc'] = pc + 1
        else:
            nxt = pc + 1
            if h == '.assign': l[ins[1]] = ev(c, ins[2])
            elif h == '.br':
                if not evc(c, ins[1]): nxt = ins[2]
            elif h == '.jmp': nxt = ins[1]
            elif h in ('.prim', '.label'): pass
            else: raise ValueError(ins)
            c['pc'] = nxt
        return None
    def view(self, only=None):
        """The drained view: every buffer emptied, in CPU order (or one CPU's alone)."""
        g = dict(self.g); ctx = dict(self.ctx)
        for k in (range(self.n) if only is None else (only,)):
            for e in self.buf[k]:
                if e[0] == 'st': g[e[1]] = e[2]
                else: ctx[e[1]] = e[2]
        return {'g': g, 'cpu': self.cpu, 'ctx': ctx}

def strip(b):
    i = 0
    while i < len(b) and b[i][0] == 'st' and b[i][1] == EARLY: i += 1
    return b[i:]

def tso_checks(m, m2):
    n = m.n
    check(m.view(), n)
    for k in range(n):
        c = m.cpu[k]
        if m.buf[k] and c['pc'] not in WIN:
            raise Bad(f'outside: cpu {k} at {c["pc"]} with {len(m.buf[k])} pending')
        for e in m.buf[k]:
            if e[0] == 'sv' and m.g.get(('state', e[1]), 0) not in (RUNNING, WAKING):
                raise Bad(f'pending_running: save of {e[1]} pending in cpu {k}, state {m.g.get(("state", e[1]), 0)}')
        if c['pc'] == SWITCH:
            b = L_(c, 'next')
            for j in range(n):
                if j != k and any(e[0] == 'sv' and e[1] == b for e in m.buf[j]):
                    raise Bad(f'no_stale_load: cpu {k} resumes {b}, its save pending in cpu {j}')
    if m2 is None: return
    for k in range(n):
        c, c2 = m.cpu[k], m2.cpu[k]
        if c['pc'] != c2['pc'] or c['l'] != c2['l']:
            d = {x: (c['l'].get(x), c2['l'].get(x)) for x in set(c['l']) | set(c2['l'])
                 if c['l'].get(x, 0) != c2['l'].get(x, 0)}
            raise Bad(f'rel cpu {k}: pc {c["pc"]} / {c2["pc"]}, locals differ {d}')
        if [e[:3] for e in strip(m.buf[k])] != [e[:3] for e in m2.buf[k]]:
            raise Bad(f'rel buf {k}: {m.buf[k]} / {m2.buf[k]}')
        if m2.buf[k] and c['pc'] not in WIN2:
            raise Bad(f'outside2: cpu {k} at {c["pc"]}')
    early = [e for k in range(n) for e in m.buf[k][:len(m.buf[k]) - len(strip(m.buf[k]))]]
    holders = [k for k in range(n) if len(strip(m.buf[k])) < len(m.buf[k])]
    if len(holders) > 1: raise Bad(f'rel: early stores pending in cpus {holders}')
    want = early[-1][2] if early else m.g.get(EARLY, 0)
    if m2.g.get(EARLY, 0) != want: raise Bad(f'rel reaping: {m2.g.get(EARLY, 0)} / {want}')
    for k in range(n):
        if any(e[0] == 'st' and e[1] == EARLY for e in strip(m.buf[k])):
            raise Bad(f'rel: a store of reaping behind another store in cpu {k}')

def one_run_tso(seed, n, steps):
    rng = random.Random(seed)
    m = Mach(PROG, n, WIN, UNSTABLE)
    m2 = None if (MUT or MACH or NOREL) else Mach(PROG2, n, WIN2, UNSTABLE2)
    stall = {}; hold = {}; lives = {}
    for i in range(steps):
        k = rng.randrange(n)
        c = m.cpu[k]; pc = c['pc']
        try:
            if hold.get(k, 0) > 0: hold[k] -= 1
            elif m.buf[k] and rng.random() < 0.4:
                # a flush
                if rng.random() < 0.02: hold[k] = rng.randrange(50, 1500)
                else:
                    j = rng.randrange(len(m.buf[k])) if MACH == 'nofifo' else 0
                    e = m.buf[k][j]
                    is_early = m2 is not None and len(strip(m.buf[k])) < len(m.buf[k])
                    m.flush(k, j)
                    if m2 is not None and not is_early: m2.flush(k)
                    tso_checks(m, m2)
                    continue
            if (pc in STALL or pc in TSTALL) and n > 1:
                if k not in stall and rng.random() < 0.3:
                    stall[k] = rng.randrange(200, 3000)
                if stall.get(k, 0) > 0:
                    stall[k] -= 1
                    continue
            stall.pop(k, None)
            self0 = L_(c, 'self')
            sv = m.view()
            pre_check(sv, n, k)
            if pc in (ARR_CAS, RST): pre_check(m.view(only=k), n, k)
            if pc == ARR_CAS:
                t = L_(c, 't')
                if sv['g'].get(('start', t), 0) == 1:
                    COUNT['made'] += 1
                    if lives.get(t): COUNT['recycled'] += 1
                    lives[t] = 1
                else: COUNT['wake'] += 1
            if pc == EXIT_DEAD: COUNT['exit'] += 1
            if pc == RST: COUNT['free'] += 1
            if pc == 31 + FD: COUNT['ring3'] += 1
            if pc == 22 + FD: COUNT['skip'] += 1
            if pc == SWITCH: COUNT['switch'] += 1
            v = rng.randrange(1 << 16)
            got = m.step(k, v)
            if m2 is not None: m2.step(k, v, given=got if pc == 154 else None)
            tso_checks(m, m2)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {i} (cpu {k} from pc {pc}): {e}')

def main_tso(runs):
    bad = 0
    for seed in range(runs):
        n = 1 + seed % 4
        try:
            one_run_tso(seed, n, 40000)
        except Bad as e:
            bad += 1
            print('FAIL', e)
            if bad >= 3: break
    what = (' of mutation ' + MUT if MUT else '') + (' on the wrong machine ' + MACH if MACH else '')
    print(f'tso, {runs} runs{what}: {bad} failed; counts {COUNT}')
    if not (MUT or MACH):
        inwin = {p: LOADS.get(p, 0) for p in sorted(STAB)}
        print(f'  windowed loads made with entries pending, by pc: {inwin}')
        print(f'  unstable, by pc: {dict(sorted(UNSTABLE.items()))}; of the comparison program: '
              f'{dict(sorted(UNSTABLE2.items()))}')
        ok = set(UNSTABLE) <= {34, 154} and not UNSTABLE2
        if not ok: print('FAIL the stable set'); bad += 1
        if runs >= 100 and not (UNSTABLE.get(34) and UNSTABLE.get(154)):
            print('FAIL the two unstable loads were not seen: the runs do not reach them'); bad += 1
        for key in ('made', 'exit', 'free', 'wake', 'switch'):
            if runs >= 20 and COUNT[key] == 0: print(f'FAIL no {key}'); bad += 1
    if MUT == 'nomark1': sys.exit(1 if bad else 0)
    if MUT or MACH: sys.exit(0 if bad else 1)
    sys.exit(1 if bad else 0)


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    if TSO: return main_tso(runs)
    bad = 0
    for seed in range(runs):
        n = 1 + seed % 4
        try:
            one_run(seed, n, 40000)
        except Bad as e:
            bad += 1
            print('FAIL', e)
            if bad >= 3: break
    print(f'{runs} runs{" of mutation " + MUT if MUT else ""}: {bad} failed; counts {COUNT}')
    if MUT == 'nomark1': sys.exit(1 if bad else 0)
    if MUT: sys.exit(0 if bad else 1)
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
