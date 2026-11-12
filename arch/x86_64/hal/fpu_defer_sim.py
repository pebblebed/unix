# Copyright 2026 Pebblebed Management Company, LLC.
# The save deferred to the switch, on executions (PLAN.md, S4's grain
# (7); HACKING.md, traps: check an invariant on executions before
# proving it). No Lean states this program yet: grain (8) will. It is
# fpu_loop.lean's progL, read from the file, with its work replaced
# and a hook put before the loop's switch; the rest is the loop's own
# text, its jumps moved by the inserted lengths. Changed from
# fpu_loop.lean:
#   - entry from ring 3 no longer saves: the registers stay live in
#     the CPU across the system call (the work's old 34, 35 are gone);
#   - `sync(x)`, the forced save: if this CPU's owner is x and x's
#     mark names this CPU, FXSAVE64 into x's area. Same two words as
#     the lazy restore (`owner`, `fcpu`), no third;
#   - the switch runs sync(cur) before the switch, on the path that
#     switches (dosw 1), so before sched_finish on this CPU publishes
#     the outgoing thread to a run queue or as BLOCKED;
#   - the kernel's uses of the thread's own area, as the C has them
#     (hal/fpu.c's fpu_area_copy and fpu_area_init clear the caller's
#     mark, then write): exec's reset and the handler's reset
#     (fk 1), rt_sigreturn's image (fk 5), both whole writes with no
#     save; the signal frame's copy (fk 3: sync, clear, read, then
#     the handler's reset) and clone's copy into the start block
#     (fk 4: sync, clear, read), each a read with its forced save
#     first, before the clear. fk 2 is the return to ring 3 as the
#     lazy restore has it, then ring 3, then the entry.
# Checked after every step, of the deferred scheme:
#   - the theorem (fpu_lazy.lean's, fpu_loop.lean's
#     user_registers_loop): a CPU in ring 3 has its thread's state in
#     its registers, and holds no other thread's: owner and mark name
#     the thread and this CPU;
#   - every kernel read of an area (the two copies, the return's load)
#     reads the thread's state (fpu.lean's area_is_state, where read);
#   - the state function: a thread's state is the registers of the
#     CPU its owner and mark both name (`held`), else its area,
#     outside its own CPU's windows (ring 3's write, a write of its
#     area, the load between the owner and the registers);
#   - live implies here: a held thread whose area is stale is the one
#     the holding CPU runs, before that CPU's switch;
#   - off_cpu_saved: a RUNNABLE or BLOCKED thread's area is its state;
#   - fpu_loop_sim.py's Sched, frame and x86-TSO stable-set clauses.
# `mut` runs a wrong program, one forced save dropped, and checks
# only the theorem and the reads, which must fail:
#   noswitch  the switch does not save (the hook gone)
#   nosig     the signal frame's copy does not save first
#   noclone   clone's copy does not save first
#   late      the signal frame's save after the mark clear, which is
#             where a sync inside fpu_image_copy would put it
# Random interleavings of 1 to 4 CPUs, one now and then stalled. From
# the repository root (about 100 s for the default 200 runs; a
# mutation stops at its third failure, within two seconds):
#   python3 arch/x86_64/hal/fpu_defer_sim.py [runs] [mut]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fpu_loop.lean')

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

OLD = load_prog()
assert len(OLD) == 269
OW0, OWEND, OSWITCH = 10, 37, 212     # the old work's body, the loop, the switch
assert OLD[7] == ('.load', 'self', ('Ref.at', 'current', ('.cpu',)))
assert OLD[OWEND][0] == '.choose' and OLD[OWEND][1] == 'op'
assert OLD[OSWITCH] == ('.switch', ('.var', 'cur'), ('.var', 'next'))
assert OLD[206] == ('.br', ('.eq', ('.var', 'dosw'), ('.lit', 1)), 268)

MUT = sys.argv[2] if len(sys.argv) > 2 else ''
if MUT not in ('', 'noswitch', 'nosig', 'noclone', 'late'):
    raise SystemExit('unknown mutation ' + MUT)

# Expressions and references, in model/Lang.lean's terms.
def V(x): return ('.var', x)
def L(n): return ('.lit', n)
CPU = ('.cpu',)
def at(w, e): return ('Ref.at', w, e)
def eq(a, b): return ('.eq', a, b)
def AND(a, b): return ('.and', a, b)
def CPU1(): return ('.add', CPU, L(1))

def sync(x, tag, keep=True):
    """fpu_sync(x): FXSAVE64 into x's area if this CPU holds x's
    registers. `keep` False is the mutant: the save is dropped."""
    end = '@sync_end_' + tag
    body = [
        ('.load', 'so', at('owner', CPU)),
        ('.load', 'sf', at('fcpu', V(x))),
        ('.br', AND(eq(V('so'), V(x)), eq(V('sf'), CPU1())), end),
        ('.load', 'sr', at('reg', V('me'))),
        ('#', 'save_' + tag),
        ('.store', at('area', V(x)), V('sr')),
        ('@', end[1:]),
    ]
    return body if keep else [('.label', 'mut')]

def clear():
    return [('.store', at('fcpu', V('self')), L(0))]   # fpu_mark_clear(self)

def whole(tag):
    """A whole write of the thread's own area: fpu_area_init's or
    fpu_area_copy's, the mark cleared first."""
    return [('#', 'clear_' + tag)] + clear() + [
        ('.choose', 'v', L(4)),
        ('#', 'write_' + tag),
        ('.store', at('area', V('self')), V('v')),
        ('.store', at('val', V('self')), V('v')),
    ]

def read(tag, word):
    """A kernel read of the thread's own area into `word` (the frame
    on the user stack, the start block)."""
    return [
        ('#', 'read_' + tag),
        ('.load', 'cp', at('area', V('self'))),
        ('.store', at(word, V('self')), V('cp')),
    ]

def nosig():
    return MUT == 'nosig' or MUT == 'late'

WORK = (
    [('.choose', 'fk', L(6)),
     ('.br', eq(V('fk'), L(1)), '@w2')] + whole('reset') + [('.jmp', '@wend'),
     ('@', 'w2'),
     ('.br', eq(V('fk'), L(2)), '@w3'),
     ('.label', 'cli'),
     ('.load', 'o', at('owner', CPU)),
     ('.load', 'f', at('fcpu', V('self'))),
     ('.br', AND(eq(V('o'), V('self')), eq(V('f'), CPU1())), '@load'),
     ('#', 'skip'),
     ('.label', "this CPU's registers are the thread's"),
     ('.load', 'a', at('area', V('self'))),     # the ghost load of fpu_lazy.lean
     ('.jmp', '@leave'),
     ('@', 'load'),
     ('#', 'load0'),
     ('.store', at('owner', CPU), V('self')),
     ('#', 'load1'),
     ('.load', 'a', at('area', V('self'))),
     ('#', 'load2'),
     ('.store', at('reg', V('me')), V('a')),
     ('.store', at('fcpu', V('self')), CPU1()),
     ('@', 'leave'),
     ('#', 'r3a'),
     ('.label', 'leave'),
     ('#', 'r3b'),
     ('.choose', 'v', L(4)),
     ('#', 'r3c'),
     ('.store', at('reg', V('me')), V('v')),
     ('#', 'r3w'),
     ('.store', at('val', V('self')), V('v')),
     ('#', 'r3d'),
     ('.label', 'enter'),                          # and no save
     ('.jmp', '@wend'),
     ('@', 'w3'),
     ('.br', eq(V('fk'), L(3)), '@w4')]
    + (clear() + sync('self', 'sig') if MUT == 'late' else sync('self', 'sig', not nosig()) + clear())
    + read('sig', 'frame') + whole('handler') + [('.jmp', '@wend'),
     ('@', 'w4'),
     ('.br', eq(V('fk'), L(4)), '@w5')]
    + sync('self', 'clone', MUT != 'noclone') + clear() + read('clone', 'sblk') + [('.jmp', '@wend'),
     ('@', 'w5'),
     ('.br', eq(V('fk'), L(5)), '@wend')]
    + whole('sigreturn') + [
     ('@', 'wend')])

HOOK = [('#', 'hook')] + sync('cur', 'switch', MUT != 'noswitch')

def assemble():
    """The new program: old 0..9, WORK, old 37..211, HOOK, old 212..
    Returns the program and the pcs of the '#' marks."""
    def items(seq, kind):
        return [(kind, x) for x in seq]
    seq = ([('old', i) for i in range(OW0)] + items(WORK, 'new')
           + [('old', i) for i in range(OWEND, OSWITCH)] + items(HOOK, 'new')
           + [('old', i) for i in range(OSWITCH, len(OLD))])
    newpc, labels, marks, pc = {}, {}, {}, 0
    for kind, x in seq:
        if kind == 'old':
            newpc[x] = pc; pc += 1
        elif x[0] == '@':
            labels[x[1]] = pc
        elif x[0] == '#':
            marks.setdefault(x[1], pc)
        else:
            pc += 1
    newpc[OW0] = newpc[OW0 - 1] + 1          # the old work's head is the new one's
    newpc[len(OLD)] = pc
    newpc[OSWITCH] = labels.get('hook', marks['hook'])   # into the switch through the hook
    marks['switch'] = pc - (len(OLD) - OSWITCH)
    def tgt(x, old):
        if isinstance(x, str):
            return labels[x[1:]]
        assert old, x
        return newpc[x]
    prog = []
    for kind, x in seq:
        if kind == 'new' and x[0] in ('@', '#'):
            continue
        old = kind == 'old'
        if old:
            x = OLD[x]
        h = x[0]
        if h == '.br': x = (h, x[1], tgt(x[2], old))
        elif h == '.jmp': x = (h, tgt(x[1], old))
        elif h == '.ctxinit': x = (h, x[1], tgt(x[2], old))
        prog.append(x)
    return prog, marks, newpc

PROG, MARK, NEWPC = assemble()
N = len(PROG)
SWITCH = MARK['switch']
ENTRY = SWITCH + 1
HOOK0 = MARK['hook']
assert PROG[SWITCH][0] == '.switch'
assert [x for x in PROG if x[0] == '.ctxinit'][0][2] == ENTRY
W0, WEND = 7, NEWPC[OWEND]                 # the work: W0 .. WEND - 1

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
OLD197 = NEWPC[197]
def selfB(pc): return 3 <= pc < WEND or OLD197 <= pc
def csB(pc):
    o = {NEWPC[i] for i in (197, 198, 199, 200, 201, 204)}
    return pc in o or NEWPC[206] <= pc <= SWITCH
def run(c):
    """The thread whose context this CPU runs (loop.lean's `run`)."""
    if c['pc'] in (ENTRY, ENTRY + 1) and L_(c, 'fresh') == 1:
        return L_(c, 't')
    return L_(c, 'self')

RING3 = {MARK[x] for x in ('r3a', 'r3b', 'r3c', 'r3d')}
R3W = MARK['r3w']                       # ring 3's write: reg is new, val not yet
LOADW = {MARK['load1'], MARK['load2']}  # the owner set, the registers not yet
# A whole write's window: from the mark's clear (the live registers
# are let go) to the ghost's store (the new image is the state).
VALW = {MARK['r3w']} | {pc for x in ('reset', 'handler', 'sigreturn')
                        for pc in range(MARK['clear_' + x] + 1, MARK['write_' + x] + 2)}
READS = {MARK['read_sig']: 'sig', MARK['read_clone']: 'clone', MARK['load1']: 'load'}
NTHREADS = 12
RUNNABLE, BLOCKED = 2, 0

def held(G, n, t):
    """The CPU whose registers are t's: its owner is t and t's mark
    names it. One at most, the mark being one word."""
    f = G('fcpu', t)
    if 1 <= f <= n and G('owner', f - 1) == t:
        return f - 1
    return None

def check(s, n):
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: gget(g, (w, i))
    for k in range(n):
        c = cpus[k]; pc = c['pc']
        self_ = L_(c, 'self')
        if pc in RING3:
            if G('reg', k) != G('val', self_):
                raise Bad(f'user_registers: cpu {k} at {pc} thread {self_}')
            if G('owner', k) != self_ or G('fcpu', self_) != k + 1:
                raise Bad(f'another\'s registers: cpu {k} at {pc} in ring 3 for {self_}, '
                          f'owner {G("owner", k)}, mark {G("fcpu", self_)}')
        if pc in READS and G('area', self_) != G('val', self_):
            raise Bad(f'read of a stale area ({READS[pc]}): cpu {k} at {pc} thread {self_}')
        if MUT:
            continue
        if inwork(pc):
            if L_(c, 'me') != k: raise Bad(f'me: cpu {k} at {pc}')
            if G('current', k) != self_:
                raise Bad(f'current: cpu {k} at {pc} has self {self_}, current {G("current", k)}')
            for j in range(k):
                if inwork(cpus[j]['pc']) and L_(cpus[j], 'self') == self_:
                    raise Bad(f'unique: cpus {j} and {k} both run {self_}')
        if HOOK0 <= pc <= SWITCH and L_(c, 'cur') != self_:
            raise Bad(f'hook: cpu {k} at {pc} switches {L_(c, "cur")} out, runs {self_}')
        if pc == MARK['skip'] and G('reg', k) != G('val', self_):
            raise Bad(f'skip: cpu {k} thread {self_}')
    if MUT:
        return
    for t in range(1, NTHREADS + 1):
        k = held(G, n, t)
        mine = [j for j in range(n) if cpus[j]['pc'] >= 3 and run(cpus[j]) == t]
        win = any(cpus[j]['pc'] in VALW | LOADW for j in mine)
        state = G('reg', k) if k is not None else G('area', t)
        if state != G('val', t) and not win:
            raise Bad(f'state: thread {t} held by {k}, state {state}, val {G("val", t)}')
        if k is not None and G('area', t) != G('val', t) and k not in mine and not win:
            raise Bad(f'live not here: thread {t} live on cpu {k}, which runs '
                      f'{L_(cpus[k], "self")} at {cpus[k]["pc"]}')
        if G('state', t) in (RUNNABLE, BLOCKED) and t > 4 and G('area', t) != G('val', t):
            raise Bad(f'off_cpu_saved: thread {t} in state {G("state", t)}')
    for t, cx in s['ctx'].items():
        if cx['pc'] != ENTRY: raise Bad(f'ctx: thread {t} saved at {cx["pc"]}')
    # fpu_loop_tso.lean's `stable`, as fpu_loop_sim.py has it, with
    # the hook inside the window of the thread being switched out.
    for i in range(n):
        ci = cpus[i]
        if ci['pc'] >= N: continue
        ins = PROG[ci['pc']]
        if ins[0] in ('.store', '.xchg', '.cas', '.fetchAdd'):
            w, x = ref(ci, ins[1] if ins[0] == '.store' else ins[2])
            if w in ('reg', 'owner') and x != i:
                raise Bad(f'apart: cpu {i} at {ci["pc"]} writes {w}[{x}]')
            if w in ('area', 'fcpu'):
                for j in range(n):
                    if j != i and selfB(cpus[j]['pc']) and run(cpus[j]) == x:
                        raise Bad(f'apart: cpu {i} at {ci["pc"]} writes {w}[{x}], '
                                  f'cpu {j} at {cpus[j]["pc"]} runs it')
                    if j != i and csB(cpus[j]['pc']) and L_(cpus[j], 'next') == x:
                        raise Bad(f'apart: cpu {i} at {ci["pc"]} writes {w}[{x}], '
                                  f'cpu {j} at {cpus[j]["pc"]} is about to resume it')
        if ins[0] == '.load':
            w, x = ref(ci, ins[2])
            if w in ('reg', 'owner') and x != i: raise Bad(f'load: {w}[{x}] by cpu {i}')
            if w in ('area', 'fcpu') and not (selfB(ci['pc']) and x == L_(ci, 'self')):
                raise Bad(f'load: {w}[{x}] by cpu {i} at {ci["pc"]}')

COUNT = {'switch': 0, 'switchsave': 0, 'skip': 0, 'load': 0, 'moved': 0, 'live': 0,
         'sig': 0, 'sigsave': 0, 'clone': 0, 'clonesave': 0, 'reset': 0, 'sigreturn': 0}

def one_run(seed, n, steps):
    rng = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    lastcpu = {}
    stall = -1; stall_left = 0
    VSTORE = {MARK['r3w']} | {MARK['write_' + x] + 1 for x in ('reset', 'handler', 'sigreturn')}
    for i in range(steps):
        if stall_left == 0 and rng.random() < 0.002:
            stall = rng.randrange(n); stall_left = rng.randrange(50, 400)
        k = rng.randrange(n)
        if stall_left > 0:
            stall_left -= 1
            if k == stall and n > 1:
                continue
        c = s['cpu'][k]; pc = c['pc']
        val0 = {t: gget(s['g'], ('val', t)) for t in range(NTHREADS + 2)}
        self0 = L_(c, 'self')
        if pc == SWITCH: COUNT['switch'] += 1
        if pc == HOOK0:
            t = L_(c, 'cur')
            if gget(s['g'], ('area', t)) != gget(s['g'], ('val', t)): COUNT['live'] += 1
        exec1(s, k, rng.randrange(1 << 16))
        if pc == MARK.get('save_switch'): COUNT['switchsave'] += 1
        if pc == MARK.get('save_sig'): COUNT['sigsave'] += 1
        if pc == MARK.get('save_clone'): COUNT['clonesave'] += 1
        if pc == MARK['skip']: COUNT['skip'] += 1
        if pc == MARK['load1']: COUNT['load'] += 1
        if pc == MARK['read_sig']: COUNT['sig'] += 1
        if pc == MARK['read_clone']: COUNT['clone'] += 1
        if pc == MARK['write_reset']: COUNT['reset'] += 1
        if pc == MARK['write_sigreturn']: COUNT['sigreturn'] += 1
        if pc == MARK['r3b']:
            if lastcpu.get(self0, k) != k: COUNT['moved'] += 1
            lastcpu[self0] = k
        for t in range(NTHREADS + 2):
            if gget(s['g'], ('val', t)) != val0[t] and not (pc in VSTORE and self0 == t):
                raise Bad(f'frame: val[{t}] changed by cpu {k} at {pc} running {self0}')
        try:
            check(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {i} (cpu {k} from pc {pc}): {e}')

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    bad = 0
    for seed in range(runs):
        n = 1 + seed % 4
        try:
            one_run(seed, n, 20000)
        except Bad as e:
            bad += 1
            print('FAIL', e)
            if bad >= 3:
                break
    print(f'{runs} runs{" of mutation " + MUT if MUT else ""}: {bad} failed; counts {COUNT}')
    if MUT:
        sys.exit(0 if bad else 1)
    never = [x for x, v in COUNT.items() if v == 0]
    if never and not bad:
        print(f'FAIL: never taken: {never}')
        sys.exit(1)
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
