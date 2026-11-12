# Copyright 2026 Pebblebed Management Company, LLC.
# The group's fatal signal on executions (HACKING.md, traps: check an
# invariant on executions before proving it). The program is read from
# proc/sigfatal.lean's progL literal and run by model/Sem.lean's
# semantics, transliterated (proc/sigtake_sim.py's machine): every CPU
# is a thread and, on random interleavings with one CPU now and then
# stalled for hundreds of steps, reads a group's word outside the lock
# (leaving()) or, under proc_lock, calls sig_fatal_set for a group
# with any number.
#
# After every step:
#   the lock: at most one CPU between its compare-and-swap and its
#       release, and the owner word names it;
#   a group's word that was not 0 is unchanged (fatal_stays).
# At every write of a group's word (pc 20): the writer holds the lock,
#   its read was 0 and the word is 0, and the value is its sig, 1 to
#   NSIG (put_found_zero, fatal_set).
# Counted: words set, calls that found a word set (the first kept),
# calls with a number that is no signal, reads outside the lock that
# saw a set word; a run fails if one never happened. With `nolock`
# the compare-and-swap always succeeds, and with `blind` the read is
# not tested: a run must then fail.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 proc/sigfatal_sim.py [runs] [steps] [nolock|blind]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sigfatal.lean')
NSIG = 64
MODE = next((m for m in ('nolock', 'blind') if m in sys.argv), 'plain')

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
    a = text.index('def progL : List Instr :=')
    b = text.index('theorem prog_eq', a)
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
assert len(PROG) == 24
CAS, RELEASE, PUT = 13, 22, 20
assert PROG[CAS][0] == '.cas' and PROG[RELEASE][0] == '.xchg' and PROG[PUT][0] == '.store'
if MODE == 'nolock':
    PROG[CAS] = ('.assign', 'old', ('.lit', 0))
if MODE == 'blind':
    assert PROG[19][0] == '.br'
    PROG[19] = ('.br', ('.and', ('.lt', ('.lit', 0), ('.var', 'sig')),
                        ('.lt', ('.var', 'sig'), ('.lit', NSIG + 1))), PROG[19][2])

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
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

def ref(c, r):
    if r[0] == 'Ref.scalar': return (r[1], 0)
    return (r[1], ev(c, r[2]))

def step(g, c, v):
    ins = PROG[c['pc']]; op = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if op == '.assign': l[ins[1]] = ev(c, ins[2])
    elif op == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif op == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif op == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif op == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif op == '.choose': l[ins[1]] = v if v < ev(c, ins[2]) else 0
    elif op == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif op == '.jmp': nxt = ins[1]
    elif op in ('.label', '.prim'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def holds(c):
    pc = c['pc']
    return (pc == CAS + 1 and c['l'].get('old', 0) == 0) or pc == CAS + 2 or 18 <= pc <= RELEASE

class Bad(Exception): pass
def need(ok, what, c):
    if not ok:
        raise Bad('%s (CPU %d at pc %d, %r)' % (what, c['id'], c['pc'], c['l']))

def before(g, c, evs):
    pc, l = c['pc'], c['l']
    ins = PROG[pc]
    if ins[0] in ('.store', '.cas', '.xchg') and (ins[1] if ins[0] == '.store' else ins[2])[1] == 'pf':
        need(pc == PUT, 'a write of a group\'s word but the store', c)
    if pc == PUT:
        r = ref(c, ins[1]); sig = l.get('sig', 0)
        need(holds(c), 'a write of a group\'s word without proc_lock', c)
        need(l.get('pd', 0) == 0 and g.get(r, 0) == 0, 'a group\'s word written while set', c)
        need(1 <= sig <= NSIG, 'a fatal signal that is no signal', c)
        evs['set'] += 1
    if pc == 19:
        sig = l.get('sig', 0)
        if l.get('pd', 0) != 0: evs['kept'] += 1
        elif not 1 <= sig <= NSIG: evs['nosig'] += 1
    if pc == 7 and g.get(ref(c, ins[2]), 0) != 0: evs['seen'] += 1

def after(g, old, cpus, k):
    hs = [c for c in cpus if holds(c)]
    need(len(hs) <= 1, 'two holders of proc_lock', cpus[k])
    if hs: need(g.get(('owner', 1), 0) == hs[0]['id'] + 1, 'the owner word does not name the holder', hs[0])
    for r, w in old.items():
        if r[0] == 'pf' and w != 0:
            need(g.get(r, 0) == w, 'a group\'s fatal signal changed', cpus[k])

def run(seed, n, steps):
    rng = random.Random(seed)
    g = {}
    cpus = [{'id': i, 'pc': 0, 'l': {}} for i in range(n)]
    evs = dict(set=0, kept=0, nosig=0, seen=0)
    stalled, until = -1, 0
    for i in range(steps):
        if i >= until:
            stalled = rng.randrange(n) if rng.random() < 0.5 else -1
            until = i + rng.randrange(50, 600)
        k = rng.randrange(n)
        if k == stalled:
            continue
        c = cpus[k]
        ins = PROG[c['pc']]
        v = 0
        if ins[0] == '.choose':
            x = ins[1]
            if x == 'op': v = rng.randrange(2)
            elif x == 'p': v = rng.randrange(1 + i // 20000)  # a new group now and then
            elif x == 'sig': v = rng.choice((0, 65, 64, 1)) if rng.random() < 0.2 else rng.randrange(1, 12)
            else: v = rng.randrange(ev(c, ins[2]))
        before(g, c, evs)
        old = dict(g)
        step(g, c, v)
        after(g, old, cpus, k)
    return evs

def main():
    nums = [int(a) for a in sys.argv[1:] if a.isdigit()]
    runs = nums[0] if nums else 20
    steps = nums[1] if len(nums) > 1 else 200000
    tot = {}
    for seed in range(runs):
        try:
            evs = run(seed, 2 + seed % 3, steps)
        except Bad as e:
            if MODE != 'plain':
                print('%s, seed %d: %s' % (MODE, seed, e)); print('ok'); return
            print('FAIL seed %d: %s' % (seed, e)); sys.exit(1)
        for a in evs: tot[a] = tot.get(a, 0) + evs[a]
    if MODE != 'plain':
        print('FAIL: no run broke the invariant'); sys.exit(1)
    print('%d runs: %s' % (runs, tot))
    if min(tot.values()) == 0:
        print('FAIL: an event the theorems are about never happened'); sys.exit(1)
    print('ok')

main()
