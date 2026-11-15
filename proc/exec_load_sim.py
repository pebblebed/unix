# Copyright 2026 Pebblebed Management Company, LLC.
# The ELF loader's invariant on executions (HACKING.md, traps: check
# an invariant on executions before proving it): a fuzzer. The
# program is read from proc/exec_load.lean's progL literal and run by
# model/Sem.lean's semantics for one CPU; every value the image
# supplies (a header field, a program header's) is drawn hostile:
# boundaries of the file, of a page, of the stack's base, of 2^64.
#
# Checked at every instruction: no sum or product reaches 2^64, no
# difference goes below zero, every local is a uint64_t. Checked at
# each call that touches the image, a buffer or the new space
# (the sites of proc/exec_load.lean): the read lies inside the file
# and inside its buffer or frame and is the file's page for that
# address, the page asked for is a page of the segment between
# EXEC_MIN_ADDR and the stack, the header index is one that was read.
#
# The run fails if a site was never reached: a theorem about a call
# that never happens is about nothing.
#
#   python3 proc/exec_load_sim.py [images]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec_load.lean')
W = 2 ** 64
PAGE = 4096
SB = 140737488285696            # EXEC_STACK_BASE
TOP = 140737488355328           # USER_TOP
MIN = 65536                     # EXEC_MIN_ADDR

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
assert len(PROG) == 139

class Bad(Exception):
    pass

def ev(l, e, pc):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return l.get(e[1], 0)
    if h == '.sym': return e[2]
    a, b = ev(l, e[1], pc), ev(l, e[2], pc)
    if h == '.add':
        if a + b >= W: raise Bad('pc %d: %d + %d wraps' % (pc, a, b))
        return a + b
    if h == '.mul':
        if a * b >= W: raise Bad('pc %d: %d * %d wraps' % (pc, a, b))
        return a * b
    if h == '.sub':
        if a < b: raise Bad('pc %d: %d - %d wraps' % (pc, a, b))
        return a - b
    if h == '.mod':
        return a % b if b else a
    raise ValueError(e)

def cond(l, e, pc):
    h = e[0]
    if h == '.tt': return True
    if h == '.eq': return ev(l, e[1], pc) == ev(l, e[2], pc)
    if h == '.ne': return ev(l, e[1], pc) != ev(l, e[2], pc)
    if h == '.lt': return ev(l, e[1], pc) < ev(l, e[2], pc)
    a, b = cond(l, e[1], pc), cond(l, e[2], pc)       # both operands, as the model has it
    return (a and b) if h == '.and' else (a or b)

def need(ok, what, pc, l):
    if not ok:
        raise Bad('pc %d: %s  %s' % (pc, what, {k: v for k, v in sorted(l.items())}))

def site(pc, l):
    g = lambda x: l.get(x, 0)
    p0 = g('pva') - g('pva') % PAGE
    def a_page(x):
        need(x % PAGE == 0, 'not a page', pc, l)
        need(MIN <= x, 'a page below EXEC_MIN_ADDR', pc, l)
        need(x + PAGE <= SB, 'a page at or above the stack', pc, l)
        need(p0 <= x < g('pva') + g('pmsz'), 'a page outside the segment', pc, l)
        need(g('prot') <= 2 and g('prot') == g('pw') + 2 * g('px'), 'not the segment\'s permission', pc, l)
    if pc == 8:
        need(64 <= g('len'), 'the header is read past the file', pc, l); return 'ehdr'
    if pc == 26:
        need(1 <= g('phnum') <= 73, 'more program headers than the buffer holds, or none', pc, l)
        need(g('phoff') + 56 * g('phnum') <= g('len'), 'the program headers are read past the file', pc, l)
        return 'phdrs'
    if 32 <= pc <= 39:
        need(g('i') < g('phnum') <= 73, 'a program header that was not read', pc, l); return 'field'
    if pc in (80, 115):
        a_page(g('page')); return 'frame'
    if pc == 104:
        a_page(g('zpage'))
        need(g('zpage') < g('pva') + g('pfsz'), 'the tail\'s page is not a file page', pc, l)
        return 'tail'
    if pc == 91:
        need(g('nb') <= PAGE and (g('nb') == 0 or g('fo') + g('nb') <= g('len')),
             'the image is read past the file or the frame', pc, l)
        need(g('fo') % PAGE == 0, 'not a page of the file', pc, l)
        need(g('fo') + g('pva') == g('page') + g('poff'), 'the file\'s page lands at another address', pc, l)
        return 'fill'
    if pc == 108:
        need(0 < g('zo') < PAGE and g('zpage') + g('zo') == g('pva') + g('pfsz'), 'the tail', pc, l); return 'zero'
    if pc == 136:
        need(g('entry') < TOP, 'an entry outside the user half', pc, l)
        need(g('end') <= SB and g('phdr') < SB and 1 <= g('phnum') <= 73, 'the result', pc, l)
        return 'set'
    return None

def hostile(rng, l, bound):
    """A value an image may hold, near whatever would hurt."""
    if bound == 2:
        return rng.randrange(2)
    g = lambda x: l.get(x, 0)
    near = [0, 1, 55, 56, 63, 64, 65, PAGE - 1, PAGE, PAGE + 1, 0x400000, 0x401000,
            g('len'), g('len') // 2, g('poff'), g('pva'), g('pfsz'), g('pmsz'), g('phoff'),
            SB, TOP, MIN, W - 1, W - PAGE, 2 ** 63, 2 ** 32, 2 ** 47]
    r = rng.random()
    if r < 0.45:
        v = rng.choice(near) + rng.randrange(-3, 4) * rng.choice((1, 1, 56, PAGE))
    elif r < 0.6:
        v = max(0, rng.choice((g('len'), SB, TOP)) - rng.choice(near[:13]))
    elif r < 0.8:
        v = rng.randrange(0, 1 << rng.randrange(1, 65))
    else:
        v = rng.randrange(0, 3 * PAGE)
    return max(0, v) % bound

def run_image(rng, stats, friendly):
    l = {}; pc = 1; steps = 0
    while pc != 138:
        steps += 1
        need(steps < 2000000, 'the load does not end', pc, l)
        s = site(pc, l)
        if s: stats[s] += 1
        ins = PROG[pc]; op = ins[0]
        if op == '.assign':
            l[ins[1]] = ev(l, ins[2], pc); pc += 1
        elif op == '.choose':
            b = ev(l, ins[2], pc)
            x = ins[1]
            v = hostile(rng, l, b)
            if friendly:                 # steer toward images that load, so the deep sites are reached
                if x in ('ok', 'rd', 'fr', 'zr'): v = 1 if rng.random() < 0.985 else 0
                if x == 'len': v = rng.randrange(64, 1 << 20)
                if x == 'phnum': v = rng.randrange(0, 5)
                if x == 'phoff': v = 64
                if x == 'ptype': v = 1 if rng.random() < 0.8 else rng.randrange(0, 8)
                if x == 'pw': v = rng.randrange(2)
                if x == 'px': v = 0 if l.get('pw') == 1 and rng.random() < 0.9 else rng.randrange(2)
                if x == 'poff': v = rng.randrange(0, l['len'] + 1) if rng.random() < 0.9 else v
                if x == 'pva':
                    v = rng.choice((0x400000, SB - 5 * PAGE, MIN)) + rng.randrange(0, 3) * PAGE
                    v += l['poff'] % PAGE if rng.random() < 0.9 else rng.randrange(PAGE)
                if x == 'pfsz':
                    v = rng.randrange(0, max(1, min(l['len'] - min(l['len'], l['poff']), 5 * PAGE) + 1))
                    if rng.random() < 0.15: v += rng.randrange(0, 3 * PAGE)     # file bytes past the file's end
                if x == 'pmsz': v = l['pfsz'] + rng.choice((0, 0, 1, PAGE, 3 * PAGE + 7))
                if x == 'entry': v = 0x401000
                v %= b
            need(v < b, 'choose', pc, l)
            l[x] = v; pc += 1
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
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    rng = random.Random(1)
    stats = dict(ehdr=0, phdrs=0, field=0, frame=0, tail=0, fill=0, zero=0, set=0)
    res = {}
    try:
        for i in range(n):
            r = run_image(rng, stats, friendly=(i % 2 == 0))
            res[r] = res.get(r, 0) + 1
    except Bad as e:
        print('FAIL image %d: %s' % (i, e)); sys.exit(1)
    names = {0: 'loaded', W - 8: 'ENOEXEC', W - 12: 'ENOMEM', W - 22: 'EINVAL'}
    print('%d images: %s; sites %s' % (n, {names.get(k, k): v for k, v in res.items()}, stats))
    if min(stats.values()) == 0 or len(res) < 4:
        print('FAIL: a site or an outcome was never reached'); sys.exit(1)
    print('ok')

main()
