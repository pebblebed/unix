# Copyright 2026 Pebblebed Management Company, LLC.
# The exit's released mark on executions (HACKING.md: check an
# invariant on executions, with mutants, before proving it). The
# program is read from proc/exitmark.lean's progL literal and run by
# model/Sem.lean's semantics, transliterated (proc/sigfatal_sim.py's
# machine): every CPU, on random interleavings with one CPU now and
# then stalled for hundreds of steps, is a group's last thread out
# (the zombie's store, the three puts, the mark) or a wait4 of a
# group (proc_collectable, and the collecting when it answers so).
#
# After every step:
#   a group marked released has its three puts made (released_after);
#   a group collected is marked released (collect_follows_release);
#   no word that was not 0 is 0 (stays).
# Counted: marks set, groups collected, and answers of 0 for a group
# that was a zombie and not yet marked, the case the mark is for; a
# run fails if one never happened. With `early` the mark's store
# stands before the filesystem context's put, and with `zombie`
# proc_collectable tests the state alone, as wait4 did before the
# mark: a run must then fail.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 proc/exitmark_sim.py [runs] [steps] [early|zombie]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exitmark.lean')
MODE = next((m for m in ('early', 'zombie') if m in sys.argv), 'plain')
PUTS = ('mmput', 'fdput', 'fsput')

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
assert len(PROG) == 20
FSPUT, MARK, TEST, COLLECT = 7, 8, 13, 17
assert PROG[FSPUT][0] == '.store' and PROG[FSPUT][1][1] == 'fsput'
assert PROG[MARK][0] == '.store' and PROG[MARK][1][1] == 'rel'
assert PROG[TEST][0] == '.br' and PROG[TEST][1][0] == '.and'
assert PROG[COLLECT][0] == '.store' and PROG[COLLECT][1][1] == 'col'
if MODE == 'early':
    PROG[FSPUT], PROG[MARK] = PROG[MARK], PROG[FSPUT]
if MODE == 'zombie':
    PROG[TEST] = ('.br', PROG[TEST][1][1], PROG[TEST][2])

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.sym': return e[2]
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    if h == '.and': return evc(c, k[1]) and evc(c, k[2])
    raise ValueError(k)

def ref(c, r):
    return (r[1], ev(c, r[2]))

def step(g, c, v):
    ins = PROG[c['pc']]; op = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if op == '.assign': l[ins[1]] = ev(c, ins[2])
    elif op == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif op == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif op == '.choose': l[ins[1]] = v if v < ev(c, ins[2]) else 0
    elif op == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif op == '.jmp': nxt = ins[1]
    else: raise ValueError(ins)
    c['pc'] = nxt

class Bad(Exception): pass
def need(ok, what, c):
    if not ok:
        raise Bad('%s (CPU %d at pc %d, %r)' % (what, c['id'], c['pc'], c['l']))

def before(g, c, evs):
    pc, l = c['pc'], c['l']
    p = l.get('p', 0)
    if PROG[pc][0] == '.store' and PROG[pc][1][1] == 'rel': evs['marked'] += 1
    if pc == COLLECT: evs['collected'] += 1
    if pc == TEST and l.get('cs', 0) == 2 and l.get('rl', 0) == 0: evs['exiting'] += 1

def after(g, old, cpus, k):
    c = cpus[k]
    for (nm, i), w in g.items():
        if nm == 'rel' and w != 0:
            need(all(g.get((x, i), 0) == 1 for x in PUTS), 'group %d marked released before a put' % i, c)
        if nm == 'col' and w != 0:
            need(g.get(('rel', i), 0) != 0, 'group %d collected and not marked released' % i, c)
            need(all(g.get((x, i), 0) == 1 for x in PUTS), 'group %d collected before a put' % i, c)
    for r, w in old.items():
        if w != 0:
            need(g.get(r, 0) != 0, 'a word went back to 0', c)

def run(seed, n, steps):
    rng = random.Random(seed)
    g = {}
    cpus = [{'id': i, 'pc': 0, 'l': {}} for i in range(n)]
    evs = dict(marked=0, collected=0, exiting=0)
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
            if ins[1] == 'op': v = rng.randrange(2)
            else: v = rng.randrange(1 + i // 200)     # new groups as the run goes
        before(g, c, evs)
        old = dict(g)
        step(g, c, v)
        after(g, old, cpus, k)
    return evs

def main():
    nums = [int(a) for a in sys.argv[1:] if a.isdigit()]
    runs = nums[0] if nums else 20
    steps = nums[1] if len(nums) > 1 else 20000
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
