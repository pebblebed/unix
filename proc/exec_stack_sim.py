# Copyright 2026 Pebblebed Management Company, LLC.
# The initial stack's invariant on executions (HACKING.md, traps:
# check an invariant on executions before proving it): a fuzzer, on
# proc/exec_load_sim.py's machinery. The program is read from
# proc/exec_stack.lean's progL literal; the counts and every string's
# size are drawn hostile (the checks are the emitted code's own).
#
# Checked at every instruction: no sum or product reaches 2^64 and no
# difference goes below zero. Checked at each call that writes the
# stack or indexes a buffer (the sites of proc/exec_stack.lean): the
# bytes lie inside the stack's mapping, the vectors below the
# strings, the index inside its array, rsp 16-byte aligned.
#
#   python3 proc/exec_stack_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
_text = open(os.path.join(HERE, 'exec_load_sim.py')).read()
_text = _text[:_text.index('def site(pc, l):')]
_text = _text.replace("'exec_load.lean'", "'exec_stack.lean'")
G = {'__file__': os.path.join(HERE, 'exec_load_sim.py'), '__name__': 'exec_stack_engine'}
exec(compile(_text, G['__file__'], 'exec'), G)
PROG, ev, cond, need, Bad, W = (G[x] for x in ('PROG', 'ev', 'cond', 'need', 'Bad', 'W'))

B, T, PAGE = 140737488207872, 140737488351232, 4096

def site(pc, l):
    g = lambda x: l.get(x, 0)
    def inside(a, n):
        need(B <= a and a + n <= T, 'a write outside the stack', pc, l)
    if pc == 11:
        need(g('i') < 35 and g('page') == B + g('i') * PAGE and g('page') + PAGE <= T, 'a page outside the stack', pc, l)
        return 'frame'
    if pc in (27, 39):
        inside(g('sp'), g('n'))
        need(1 <= g('n') <= 4096 and T - g('sp') <= 131072, 'a string longer than its slot', pc, l)
        need((g('i') < 512) if pc == 27 else (g('slot') == 512 + g('j') and g('slot') < 1024), 'a slot outside the pack', pc, l)
        return 'put'
    if pc in (28, 40):
        need((g('i') < 512) if pc == 28 else (g('slot') < 1024), 'a pointer noted outside its array', pc, l); return 'note'
    if pc == 45:
        inside(g('sp'), 16); return 'random'
    if pc in (54, 59, 63, 69, 73):
        inside(g('at'), 8)
        need(g('at') + 8 <= g('rnd') and g('at') % 8 == 0 and g('sp') <= g('at'), 'a vector word among the strings', pc, l)
        return 'word'
    if pc in (58, 68):
        need((g('i') < 512) if pc == 58 else (g('slot') < 1024), 'a pointer read outside its array', pc, l); return 'noted'
    if pc == 75:
        inside(g('at'), 112)
        need(g('at') + 112 <= g('rnd'), 'the auxiliary vector among the strings', pc, l); return 'auxv'
    if pc == 76:
        need(g('sp') % 16 == 0 and B <= g('sp') < T, 'rsp', pc, l); return 'done'
    return None

def run(rng, stats, friendly):
    l = {}; pc = 1; steps = 0
    while pc != 78:
        steps += 1
        need(steps < 100000, 'the build does not end', pc, l)
        s = site(pc, l)
        if s: stats[s] += 1
        ins = PROG[pc]; op = ins[0]
        if op == '.assign':
            l[ins[1]] = ev(l, ins[2], pc); pc += 1
        elif op == '.choose':
            b = ev(l, ins[2], pc); x = ins[1]
            if b == 2:
                v = 1 if rng.random() < 0.99 else 0
            else:
                v = rng.choice((0, 1, 2, 31, 32, 33, 511, 512, 513, 4095, 4096, 4097, W - 1, rng.randrange(W)))
                if friendly:
                    if x in ('argc', 'envc'): v = rng.choice((0, 1, 5, 31, 32, 128, 511, 512))
                    if x == 'n': v = rng.choice((1, 2, 17, 255, 256, 4095, 4096)) if rng.random() < 0.999 else 0
            l[x] = v % b; pc += 1
        elif op == '.br':
            pc = pc + 1 if cond(l, ins[1], pc) else ins[2]
        elif op == '.jmp':
            pc = ins[1]
        elif op in ('.prim', '.label'):
            pc += 1
        else:
            raise ValueError(ins)
        for x, v in l.items():
            need(0 <= v < W, 'local %s is not a uint64_t' % x, pc, l)
    return l.get('r', 0)

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    rng = random.Random(1)
    stats = dict(frame=0, put=0, note=0, random=0, word=0, noted=0, auxv=0, done=0)
    res = {}
    try:
        for i in range(n):
            r = run(rng, stats, friendly=(i % 4 != 0))
            res[r] = res.get(r, 0) + 1
    except Bad as e:
        print('FAIL run %d: %s' % (i, e)); sys.exit(1)
    names = {0: 'built', W - 7: 'E2BIG', W - 12: 'ENOMEM'}
    print('%d runs: %s; sites %s' % (n, {names.get(k, k): v for k, v in res.items()}, stats))
    if min(stats.values()) == 0 or len(res) < 3:
        print('FAIL: a site or an outcome was never reached'); sys.exit(1)
    print('ok')

main()
