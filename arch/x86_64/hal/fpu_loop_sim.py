# Copyright 2026 Pebblebed Management Company, LLC.
# The FPU switch composed with the scheduler loop, on executions
# (arch/x86_64/hal/fpu_loop.lean; HACKING.md, traps: check an invariant
# on executions before proving it). The program is read from
# fpu_loop.lean's progL literal and run by model/Sem.lean's semantics,
# transliterated, contexts and switches included. Checked after every
# step:
#   - what the loop gives the FPU's text (fpu_loop.lean, `Sched`): at
#     every pc of the work `me` is the CPU, `current` of the CPU is
#     `self`, and no two CPUs in the work have one `self`;
#   - fpu_loop.lean's `FInv`: the registers of a thread in ring 3 are
#     its own, an area is its thread's state outside the windows, the
#     owner and the mark naming each other mean the registers are the
#     area (`V`), and the locals the stores read;
#   - the frame: `val[t]` is changed only by the CPU running `t`, at
#     the two instructions that write it;
#   - of fpu_loop_tso.lean's `stable`, the clauses about the five
#     words: no CPU writes an area or a mark that another may plainly
#     load before its store buffer drains (scheduler/loop_tso3_sim.py
#     checks the loop's own).
# Counted, so the checks are known to have been tried: switches,
# returns to ring 3 that skip the load, returns of a thread on a CPU
# other than the one it last loaded on, and area writes in the kernel.
# `mut` runs a wrong program, one change each, and checks only the
# theorem (a thread in ring 3 has its own registers), which must fail:
#   nomark   the area's writer does not clear the mark (pc 13)
#   nosave   the entry does not save (pc 35)
#   markonly the skip is decided by the mark alone (pc 21)
# Random interleavings of 1 to 4 CPUs. From the repository root:
#   python3 arch/x86_64/hal/fpu_loop_sim.py [runs] [mut]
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

PROG = load_prog()
N = len(PROG)
W0, WEND = 7, 37                      # the work: pcs W0 .. WEND - 1
SWITCH = [i for i, x in enumerate(PROG) if x[0] == '.switch'][0]
ENTRY = SWITCH + 1
assert N == 279 and ENTRY == 223, (N, ENTRY)
assert PROG[W0] == ('.load', 'self', ('Ref.at', 'current', ('.cpu',)))
assert PROG[WEND][0] == '.choose' and PROG[WEND][1] == 'op'

MUT = sys.argv[2] if len(sys.argv) > 2 else ''
if MUT == 'nomark':
    assert PROG[13][0] == '.store' and PROG[13][1][1] == 'fcpu'
    PROG[13] = ('.label', 'mut')
elif MUT == 'nosave':
    assert PROG[35][0] == '.store' and PROG[35][1][1] == 'area'
    PROG[35] = ('.label', 'mut')
elif MUT == 'markonly':
    assert PROG[21][0] == '.br' and PROG[21][1][0] == '.and'
    PROG[21] = ('.br', PROG[21][1][2], PROG[21][2])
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
def selfB(pc): return 3 <= pc <= 36 or 207 <= pc
def csB(pc): return 207 <= pc <= 211 or pc == 214 or 216 <= pc <= 222
def run(c):
    """The thread whose context this CPU runs (loop.lean's `run`)."""
    if c['pc'] in (ENTRY, ENTRY + 1) and L_(c, 'fresh') == 1:
        return L_(c, 't')
    return L_(c, 'self')

RING3 = (29, 30, 31, 33, 34)          # loaded, computing, crossed and not yet saved
BDIRTY = (15, 33, 34, 35)             # the area is not the thread's state
VDIRTY = (26, 27, 32, 33, 34, 35)     # the registers are not the area
MARKED = (22, 23, 24, 29, 30, 31, 32, 33, 34, 35)
NTHREADS = 12

def check(s, n):
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: gget(g, (w, i))
    for k in range(n):
        c = cpus[k]; pc = c['pc']
        if not inwork(pc):
            continue
        me, self_ = L_(c, 'me'), L_(c, 'self')
        if me != k: raise Bad(f'me: cpu {k} at {pc} has me {me}')
        if G('current', k) != self_:
            raise Bad(f'current: cpu {k} at {pc} has self {self_}, current {G("current", k)}')
        for j in range(k):
            if inwork(cpus[j]['pc']) and L_(cpus[j], 'self') == self_:
                raise Bad(f'unique: cpus {j} and {k} both run {self_}')
        if pc in RING3 and G('reg', k) != G('val', self_):
            raise Bad(f'user_registers: cpu {k} at {pc} thread {self_}')
        if MUT:
            continue
        if pc == 32 and G('reg', k) != L_(c, 'v'): raise Bad(f'32: reg')
        if pc == 35 and not (L_(c, 'r') == G('val', self_) == G('reg', k)): raise Bad('35: r')
        if pc in MARKED and not (G('owner', k) == self_ and G('fcpu', self_) == k + 1):
            raise Bad(f'marked: cpu {k} at {pc} thread {self_}')
        if pc in (14, 15) and G('fcpu', self_) != 0: raise Bad(f'{pc}: mark not clear')
        if pc == 15 and G('area', self_) != L_(c, 'v'): raise Bad('15: area')
        if pc in (20, 21) and L_(c, 'o') != G('owner', k): raise Bad(f'{pc}: o')
        if pc == 21 and L_(c, 'f') != G('fcpu', self_): raise Bad('21: f')
        if pc in (26, 27, 28) and G('owner', k) != self_: raise Bad(f'{pc}: owner')
        if pc == 27 and L_(c, 'a') != G('area', self_): raise Bad('27: a')
        if pc == 28 and G('reg', k) != G('area', self_): raise Bad('28: reg')
    if MUT:
        return
    def at(pcs, t):
        return any(cpus[k]['pc'] in pcs and L_(cpus[k], 'self') == t for k in range(n))
    for t in range(NTHREADS + 2):
        if G('area', t) != G('val', t) and not at(BDIRTY, t):
            raise Bad(f'area_is_state: thread {t}')
    for k in range(n):
        t = G('owner', k)
        if G('fcpu', t) == k + 1 and G('reg', k) != G('area', t):
            if not (cpus[k]['pc'] in VDIRTY and L_(cpus[k], 'self') == t):
                raise Bad(f'V: cpu {k} thread {t}')
    for t, cx in s['ctx'].items():
        if cx['pc'] != ENTRY: raise Bad(f'ctx: thread {t} saved at {cx["pc"]}')
    # fpu_loop_tso.lean, `stable`: what a CPU may plainly load before
    # its buffer drains is written by no other CPU meanwhile. Of the
    # five words: its own registers and owner; the area and the mark
    # of the thread it runs, from the boot context's first store or
    # the decision to switch or keep on (`selfB`); and those of the
    # thread it is about to resume (`csB`), since the window runs
    # across the switch into the resumed thread's work.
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

COUNT = {'switch': 0, 'skip': 0, 'load': 0, 'moved': 0, 'areawrite': 0, 'ring3': 0}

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
        exec1(s, k, rng.randrange(1 << 16))
        if pc == SWITCH: COUNT['switch'] += 1
        if pc == 22: COUNT['skip'] += 1
        if pc == 27: COUNT['load'] += 1
        if pc == 14: COUNT['areawrite'] += 1
        if pc == 31:
            COUNT['ring3'] += 1
            if lastcpu.get(self0, k) != k: COUNT['moved'] += 1
            lastcpu[self0] = k
        for t in range(NTHREADS + 2):
            if gget(s['g'], ('val', t)) != val0[t] and not (pc in (15, 32) and self0 == t):
                raise Bad(f'frame: val[{t}] changed by cpu {k} at {pc} running {self0}')
        try:
            check(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {i} (cpu {k} from pc {pc}): {e}')

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 210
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
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
