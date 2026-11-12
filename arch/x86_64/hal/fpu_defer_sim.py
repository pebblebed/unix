# Copyright 2026 Pebblebed Management Company, LLC.
# The save deferred to the switch, on executions (PLAN.md, S4's grains
# (7) and (8); HACKING.md, traps: check an invariant on executions
# before proving it). The program is hal/fpu_defer.lean's progL, read
# from the file: scheduler/whole2.lean's loop with the work at the
# head of its body and the hook before its switch.
#   - entry from ring 3 does not save: the registers stay live in the
#     CPU across the system call;
#   - `sync x`, the forced save (13..18, 25..30, 36..41 of `self`,
#     239..244 of `cur`): if this CPU's owner is x and x's mark names
#     this CPU, FXSAVE64 into x's area. The same two words as the lazy
#     restore (`owner`, `fcpu`), no third;
#   - the kernel's uses of the thread's own area, as hal/fpu.c has
#     them: fpu_area_init and fpu_area_copy sync, clear the caller's
#     mark, then write the area (20, 21; 32, 33) or read it (43, 44).
# Checked after every step, clause for clause what hal/fpu_defer_inv.lean
# proves (`CpuF`, `FInv`) and what hal/fpu_defer.lean reads of the loop
# (`Sched`):
#   - the theorem: a CPU in ring 3 has its thread's state in its
#     registers and holds no other thread's: owner and mark name the
#     thread and this CPU;
#   - every kernel read of an area reads the thread's state (44, 55);
#   - `area`: a thread's area is its state unless the CPU that runs it
#     holds it, or is between a whole write and its ghost;
#   - `V`: a CPU that holds a thread has the thread's state in its
#     registers, outside the load's and ring 3's two windows;
#   - off_cpu_saved: a thread that is not RUNNING has its state in
#     its area;
#   - hal/fpu_defer_tso.lean's stable set: no CPU writes an area or a
#     mark that another may plainly load in its window.
# `mut` runs a wrong program, one forced save dropped or misplaced,
# and checks only the theorem and the reads, which must fail:
#   noswitch  the switch does not save (243 gone)
#   nocopy    the copy out does not save first (40 gone)
#   late      the copy out's save after the mark's clear
# Random interleavings of 1 to 4 CPUs, one now and then stalled. From
# the repository root (about two minutes for the default 200 runs; a
# mutation stops at its third failure, within seconds):
#   python3 arch/x86_64/hal/fpu_defer_sim.py [runs] [mut]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fpu_defer.lean')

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
assert N == 302
SWITCH, ENTRY = 245, 246
assert PROG[SWITCH] == ('.switch', ('.var', 'cur'), ('.var', 'next'))
assert [x for x in PROG if x[0] == '.ctxinit'][0][2] == ENTRY
assert PROG[7] == ('.load', 'self', ('Ref.at', 'current', ('.cpu',)))
for b_, x in ((13, 'self'), (25, 'self'), (36, 'self'), (239, 'cur')):
    assert PROG[b_ + 4] == ('.store', ('Ref.at', 'area', ('.var', x)), ('.var', 'sr')), b_
for b_ in (19, 31, 42):
    assert PROG[b_] == ('.store', ('Ref.at', 'fcpu', ('.var', 'self')), ('.lit', 0)), b_
assert PROG[43][0] == '.load' and PROG[43][1] == 'cp'
assert PROG[61] == ('.store', ('Ref.at', 'val', ('.var', 'self')), ('.var', 'v'))

MUT = sys.argv[2] if len(sys.argv) > 2 else ''
if MUT not in ('', 'noswitch', 'nocopy', 'late'):
    raise SystemExit('unknown mutation ' + MUT)
if MUT == 'noswitch':
    PROG[243] = ('.label', 'mut')
if MUT == 'nocopy':
    PROG[40] = ('.label', 'mut')
if MUT == 'late':
    o = PROG[36:43]
    PROG[36:43] = [o[6], o[0], o[1], ('.br', o[2][1], 43), o[3], o[4], ('.jmp', 43)]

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
def inwork(pc): return 7 <= pc <= 64
def inhook(pc): return 239 <= pc <= 245
def selfB(pc): return 3 <= pc <= 63 or 224 <= pc
def csB(pc): return 224 <= pc <= 228 or pc == 231 or 233 <= pc <= 245
def run(c):
    """The thread whose context this CPU runs (fpu_defer.lean's `runC`)."""
    if c['pc'] in (ENTRY, ENTRY + 1) and L_(c, 'fresh') == 1:
        return L_(c, 't')
    return L_(c, 'self')

RING3 = (58, 59, 60, 62, 63)
BDIRTY = (21, 33)
VDIRTY = (55, 56, 61)
NTHREADS = 12
RUNNING = 1

def check(s, n):
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: gget(g, (w, i))
    def need(ok, what, k):
        if not ok:
            raise Bad(f'{what}: cpu {k} at {cpus[k]["pc"]} thread {L_(cpus[k], "self")}')
    for k in range(n):
        c = cpus[k]; pc = c['pc']; S = L_(c, 'self'); l = lambda x: L_(c, x)
        if pc in RING3:
            need(G('reg', k) == G('val', S), 'user_registers', k)
            need(G('owner', k) == S and G('fcpu', S) == k + 1, "another's registers", k)
        if pc == 44: need(l('cp') == G('val', S), 'read of a stale area', k)
        if MUT:
            continue
        # CpuF
        if pc in (14, 15, 26, 27, 37, 38, 240, 241): need(l('so') == G('owner', k), 'soLoc', k)
        if pc in (15, 27, 38, 241): need(l('sf') == G('fcpu', S), 'sfLoc', k)
        if pc in (16, 17, 28, 29, 39, 40, 242, 243):
            need(G('owner', k) == S and G('fcpu', S) == k + 1, 'sv', k)
        if pc in (17, 29, 40, 243): need(l('sr') == G('reg', k), 'srLoc', k)
        if pc in (18, 19, 30, 31, 41, 42, 43, 244, 245): need(G('area', S) == G('val', S), 'syn', k)
        if pc in (20, 21, 32, 33): need(G('fcpu', S) == 0, 'clr', k)
        if pc in (21, 33): need(G('area', S) == l('v'), 'a21', k)
        if pc in (49, 50): need(l('o') == G('owner', k), 'oLoc', k)
        if pc == 50: need(l('f') == G('fcpu', S), 'fLoc', k)
        if 51 <= pc <= 53 or 58 <= pc <= 63:
            need(G('owner', k) == S and G('fcpu', S) == k + 1, 'marked', k)
        if pc == 61: need(G('reg', k) == l('v'), 'r61', k)
        if 54 <= pc <= 57: need(G('area', S) == G('val', S), 'fresh', k)
        if 55 <= pc <= 57: need(G('owner', k) == S, 'own', k)
        if pc == 56: need(l('a') == G('val', S), 'a56', k)
        if pc == 57: need(G('reg', k) == G('val', S), 'r57', k)
        if pc == 247: need(l('fresh') == 1, 'f247', k)
        # Sched
        if inwork(pc):
            need(l('me') == k, 'me', k)
            need(G('current', k) == S, 'current', k)
        if inhook(pc): need(l('cur') == S, 'hook', k)
        if pc >= 4:
            need(G('state', run(c)) == RUNNING, 'running', k)
            for j in range(n):
                if j != k and run(cpus[j]) == run(c):
                    raise Bad(f'uniq: cpus {j} and {k} both run {run(c)}')
    if MUT:
        return
    for t in range(0, NTHREADS + 2):
        # FInv.area
        if G('area', t) != G('val', t):
            if not any(cpus[k]['pc'] >= 4 and run(cpus[k]) == t and
                       ((G('owner', k) == t and G('fcpu', t) == k + 1) or cpus[k]['pc'] in BDIRTY)
                       for k in range(n)):
                raise Bad(f'area: thread {t} stale and neither held by its CPU nor in a write')
        # FInv.V
        for k in range(n):
            if G('owner', k) == t and G('fcpu', t) == k + 1 and G('reg', k) != G('val', t):
                if not (cpus[k]['pc'] in VDIRTY and run(cpus[k]) == t):
                    raise Bad(f'V: cpu {k} holds {t}, registers not its state')
        if G('state', t) != RUNNING and G('area', t) != G('val', t):
            raise Bad(f'off_cpu_saved: thread {t} in state {G("state", t)}')
    for t, cx in s['ctx'].items():
        if cx['pc'] != ENTRY: raise Bad(f'ctx: thread {t} saved at {cx["pc"]}')
    # fpu_defer_tso.lean's `Stab`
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
            if w in ('area', 'fcpu') and not (selfB(ci['pc']) and x == run(ci)):
                raise Bad(f'load: {w}[{x}] by cpu {i} at {ci["pc"]}')

COUNT = {'switch': 0, 'switchsave': 0, 'live': 0, 'skip': 0, 'load': 0, 'moved': 0,
         'copyout': 0, 'copysave': 0, 'reset': 0, 'resetsave': 0, 'copyin': 0}
VSTORE = (21, 33, 61)

def one_run(seed, n, steps):
    rng = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    lastcpu = {}
    stall = -1; stall_left = 0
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
        if pc == 239:
            t = L_(c, 'cur')
            if gget(s['g'], ('area', t)) != gget(s['g'], ('val', t)): COUNT['live'] += 1
        exec1(s, k, rng.randrange(1 << 16))
        if pc == 243: COUNT['switchsave'] += 1
        if pc == 40: COUNT['copysave'] += 1
        if pc == 17: COUNT['resetsave'] += 1
        if pc == 52: COUNT['skip'] += 1
        if pc == 55: COUNT['load'] += 1
        if pc == 43: COUNT['copyout'] += 1
        if pc == 20: COUNT['reset'] += 1
        if pc == 32: COUNT['copyin'] += 1
        if pc == 59:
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
