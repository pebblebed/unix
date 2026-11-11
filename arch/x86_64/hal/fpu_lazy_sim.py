# Copyright 2026 Pebblebed Management Company, LLC.
# The lazy restore's invariant on executions (HACKING.md, traps: check
# an invariant on executions before proving it). The program is read
# from hal/fpu_lazy.lean's prog_eq literal and run by model/Sem.lean's
# semantics, transliterated, contexts included, from fpu_entry.lean's
# start (two workers parked).
#
#   plain   the clauses of fpu_lazy.lean's `V` after every step, and
#           what they are for: at the skip (pc 60) the registers are
#           the area, and a worker in ring 3 has reg[c] = val[t].
#   nomark  the same program without the store at pc 47, the clear of
#           a new thread's mark (user_thread_start's copy into its own
#           area, in the C): a recycled thread id, made again, returns
#           to ring 3 on the CPU its last life ran on with the
#           registers of that life. The run must find it, by the
#           theorem alone (the clauses are not checked).
#
# One CPU in four now and then stalls for hundreds of steps. The run
# fails if it saw no skip, no load, no reap or no thread made again:
# a theorem about a path never taken is about nothing.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 arch/x86_64/hal/fpu_lazy_sim.py [runs] [nomark]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fpu_lazy.lean')
NCPU, NWORK, NLIVE = 2, 4, 2
FREE, PARKED, MAKING, ON = 0, 1, 2, 3
RESUME = 25

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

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
    a = text.index('theorem prog_eq : prog =')
    b = text.index('] := by', a)
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1)); i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((toks[0],) + tuple(args))
    return prog

PROG = load_prog()
assert len(PROG) == 70

class Cpu:
    def __init__(self, i):
        self.pc, self.id, self.l = 0, i, {}
    def get(self, x):
        return self.l.get(x, 0)

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c.get(e[1])
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.cpu': return c.id
    raise ValueError(e)

def cond(c, e):
    h = e[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, e[1]) == ev(c, e[2])
    if h == '.ne': return ev(c, e[1]) != ev(c, e[2])
    if h == '.and': return cond(c, e[1]) and cond(c, e[2])
    if h == '.or': return cond(c, e[1]) or cond(c, e[2])
    raise ValueError(e)

def ref(c, r):
    return (r[1], 0) if r[0] == 'Ref.scalar' else (r[1], ev(c, r[2]))

class Sys:
    def __init__(self, n):
        self.g = {}
        self.cpu = [Cpu(i) for i in range(n)]
        self.ctx = {}
        for t in range(NCPU + 1, NCPU + NLIVE + 1):
            self.g[('st', t)] = PARKED
            self.ctx[t] = (RESUME, {'self': t})
    def w(self, name, i=0):
        return self.g.get((name, i), 0)

def step(s, k, v, nomark):
    c = s.cpu[k]
    if c.pc >= len(PROG):
        return None
    ins = PROG[c.pc]; h = ins[0]
    if h == '.assign':
        c.l[ins[1]] = ev(c, ins[2]); c.pc += 1
    elif h == '.load':
        c.l[ins[1]] = s.g.get(ref(c, ins[2]), 0); c.pc += 1
    elif h == '.store':
        if not (nomark and c.pc == 47):
            s.g[ref(c, ins[1])] = ev(c, ins[2])
        c.pc += 1
    elif h == '.cas':
        r = ref(c, ins[2]); old = s.g.get(r, 0)
        if old == ev(c, ins[3]):
            s.g[r] = ev(c, ins[4])
        c.l[ins[1]] = old; c.pc += 1
    elif h == '.xchg':
        r = ref(c, ins[2]); old = s.g.get(r, 0)
        s.g[r] = ev(c, ins[3]); c.l[ins[1]] = old; c.pc += 1
    elif h == '.choose':
        b = ev(c, ins[2]); c.l[ins[1]] = v % b if b else 0; c.pc += 1
    elif h == '.br':
        c.pc = c.pc + 1 if cond(c, ins[1]) else ins[2]
    elif h == '.jmp':
        c.pc = ins[1]
    elif h == '.label':
        c.pc += 1
    elif h == '.switch':
        a, b = ev(c, ins[1]), ev(c, ins[2])
        s.ctx[a] = (c.pc + 1, dict(c.l))
        pc, l = s.ctx.get(b, (0, {}))
        c.pc, c.l = pc, dict(l)
    elif h == '.ctxinit':
        s.ctx[ev(c, ins[1])] = (ins[2], dict(c.l)); c.pc += 1
    else:
        raise ValueError(ins)
    return h

def run(c):
    return c.get('u') if c.pc in (25, 26) and c.get('fresh') == 1 else c.get('self')

def worker(t):
    return t > NCPU

# The pcs of the clauses (fpu_lazy.lean: `dirtyPc`, `ownPc`, `VCpu`, `ring3`).
DIRTY = {16, 17, 18, 19, 62, 63, 64}    # reg and area may differ for the thread on the CPU
OWN = {58, 59, 60, 65, 66, 67, 68, 69, 3, 4, 14, 15, 16, 17, 18, 19}
RING3 = {3, 4, 14, 15, 17, 65, 66, 67, 68, 69}

def check(s, only_headline=False):
    """The clauses of V; returns the name of the first that fails."""
    for k, c in enumerate(s.cpu):
        t = run(c)
        if only_headline:
            if c.pc == 60 and s.w('reg', k) != s.w('area', t):
                return 'skip', k, t
            if c.pc in RING3 and worker(t) and s.w('reg', k) != s.w('val', t):
                return 'user_registers', k, t
            continue
        for x in range(NCPU + 1, NCPU + NWORK + 1):
            st = s.w('st', x)
            if s.w('owner', k) == x and s.w('fcpu', x) == k + 1 and st not in (FREE, MAKING):
                dirty = st == ON + k and c.pc in DIRTY
                if s.w('reg', k) != s.w('area', x) and not dirty:
                    return 'main', k, x
        if c.pc in OWN and worker(t):
            if s.w('owner', k) != t or s.w('fcpu', t) != k + 1:
                return 'own', k, t
        if c.pc in (56, 57) and c.get('o') != s.w('owner', k):
            return 'oLoc', k, t
        if c.pc == 57 and c.get('f') != s.w('fcpu', t):
            return 'fLoc', k, t
        if c.pc == 35 and s.w('fcpu', t) != 0:
            return 'cleared', k, t
        if 48 <= c.pc <= 51 and s.w('fcpu', c.get('u')) != 0:
            return 'clearedU', k, c.get('u')
        if c.pc in (62, 63, 64) and s.w('owner', k) != t:
            return 'owned', k, t
        if c.pc == 2 and c.get('self') != k + 1:
            return 'boot', k, t
        if c.pc == 64 and s.w('reg', k) != s.w('area', t):
            return 'loaded', k, t
        # what the clauses are for
        if c.pc == 60 and s.w('reg', k) != s.w('area', t):
            return 'skip', k, t
        if c.pc in RING3 and worker(t) and s.w('reg', k) != s.w('val', t):
            return 'user_registers', k, t
    return None

def one_run(seed, steps, nomark):
    rnd = random.Random(seed)
    s = Sys(NCPU)
    stall, count = {}, {'skip': 0, 'load': 0, 'reap': 0, 'remade': 0}
    reaped = set()
    for i in range(steps):
        k = rnd.randrange(NCPU)
        if stall.get(k, 0) > 0:
            stall[k] -= 1
            continue
        if rnd.random() < 0.002:
            stall[k] = rnd.randrange(50, 400)
        c = s.cpu[k]; pc = c.pc
        if pc == 68 and rnd.random() < 0.97:
            # steer: most passes reap nothing (the choose named a thread
            # that is not parked), or the test dies out
            alive = [x for x in range(NCPU + 1, NCPU + NWORK + 1) if s.w('st', x) != PARKED]
            if alive:
                c.l['t'] = rnd.choice(alive)
        before = s.w('st', c.get('t')), s.w('st', c.get('u'))
        step(s, k, rnd.randrange(1 << 16), nomark)
        if pc == 60: count['skip'] += 1
        if pc == 63: count['load'] += 1
        if pc == 68 and before[0] == PARKED:
            count['reap'] += 1; reaped.add(c.get('t'))
        if pc == 51 and c.get('u') in reaped:
            count['remade'] += 1
        bad = check(s, nomark)
        if bad:
            return bad, i, count
    return None, steps, count

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 40
    nomark = 'nomark' in sys.argv
    total = {'skip': 0, 'load': 0, 'reap': 0, 'remade': 0}
    for seed in range(runs):
        bad, i, count = one_run(seed, 60000, nomark)
        for x in total: total[x] += count[x]
        if bad:
            if nomark:
                print(f'nomark: {bad[0]} fails on CPU {bad[1]} for thread {bad[2]} '
                      f'at step {i} of run {seed}, as it must')
                return 0
            print(f'FAIL: {bad} at step {i} of run {seed}')
            return 1
    if nomark:
        print('FAIL: the program without the mark clear broke nothing')
        return 1
    if min(total.values()) == 0:
        print(f'FAIL: a path was never taken: {total}')
        return 1
    print(f'ok: {runs} runs, {total}')
    return 0

if __name__ == '__main__':
    sys.exit(main())
