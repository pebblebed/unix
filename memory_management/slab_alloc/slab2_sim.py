# Copyright 2026 Pebblebed Management Company, LLC.
# The invariant of the slab with per-frame state, on executions
# (HACKING.md, traps: check an invariant on executions before proving
# it). The program is read from slab2.lean's progA_eq literal and run
# by model/Sem.lean's semantics, transliterated: objects allocated,
# written and freed by their holders, any number at all freed (a
# second free, an interior pointer, a foreign frame's address), and
# other owners taking and returning frames, across CPUs, one CPU now
# and then stalled.
#
# The discipline (slab2.lean): a CPU does not enter slab_free's
# section with an object that is in another CPU's hand. The scheduler
# here does not run the step that would.
#
# After every step:
#   the lock: at most one CPU in a section;
# and when no CPU is in a section (Stable):
#   every frame the slab owns has a class; its free objects are a
#       chain from mhead without repeats, each at a multiple of the
#       class's size in the frame; minuse plus the chain's length is
#       the frame's objects; minuse is the number of objects of the
#       frame in hands;
#   an object in a hand is at a multiple of its class's size in a
#       frame the slab owns, on no chain, and in no other hand;
#   each class's list is doubly linked without repeats, and its
#       frames are exactly the class's frames that have a free object;
#   taken[c] is the number of frames class c holds.
# In a section:
#   a bad path stores nothing;
#   a free of any number at all never pushes (it takes the bad path);
#   a frame goes back only with no object out and every object of it
#       on its chain, and is then on no list;
#   the section is at most SLAB2_MAX steps.
# The events are counted and a run fails if one never happened.
#
# From the root: python3 memory_management/slab_alloc/slab2_sim.py [runs] [steps]
import os, re, random, sys

SRC = os.environ.get('SLAB2_SRC') or os.path.join(os.path.dirname(os.path.abspath(__file__)), 'slab2.lean')
FRAME = 4096
SLAB, OTHER = 2, 3
SLAB2_MAX = 60 + 7 * 256

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.&][A-Za-z_.0-9&]*|\d+', s)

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
    a = text.index('theorem progA_eq : progA =')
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
assert len(PROG) == 226

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    if h == '.mod': return ev(c, e[1]) % ev(c, e[2]) if ev(c, e[2]) else ev(c, e[1])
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
    wrote = None
    if op == '.assign': l[ins[1]] = ev(c, ins[2])
    elif op == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif op == '.store': wrote = ref(c, ins[1]); g[wrote] = ev(c, ins[2])
    elif op == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old; wrote = r
    elif op == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4]); wrote = r
        l[ins[1]] = old
    elif op == '.choose': l[ins[1]] = v if v < ev(c, ins[2]) else 0
    elif op == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif op == '.jmp': nxt = ins[1]
    elif op in ('.label', '.prim'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt
    return wrote

# Roles by pc.
def in_sec(pc): return 25 <= pc <= 34 or 37 <= pc <= 68 or 89 <= pc <= 142 or 163 <= pc <= 216
def hand(c):
    pc = c['pc']; l = c['l']
    if 69 <= pc <= 73: return l.get('o', 0)
    if 74 <= pc <= 88: return l.get('p', 0)
    return 0
BAD = {91: 'foreign', 102: 'interior', 109: 'double', 165: 'foreign', 176: 'interior', 183: 'double'}
SLABW = ('pl', 'taken', 'onext', 'faux', 'mhead', 'minuse', 'mprev', 'mnext')

def chain(g, h, lim=4096):
    out = []
    while h != 0:
        assert h not in out, 'a free list loops'
        out.append(h); h = g.get(('onext', h), 0)
        assert len(out) <= lim
    return out

def stable(g, cpus):
    frames = [f for (w, f), v in g.items() if w == 'fown' and v == SLAB]
    hands = [hand(c) for c in cpus if hand(c)]
    assert len(set(hands)) == len(hands), 'an object in two hands'
    per = {}
    for f in frames:
        c = g.get(('faux', f), 0); assert c < 8
        sz = 16 << c; nobj = FRAME // sz
        ch = chain(g, g.get(('mhead', f), 0))
        for x in ch:
            assert x - x % FRAME == f and (x - f) % sz == 0, 'a free object out of place'
        out = [h for h in hands if h - h % FRAME == f]
        for h in out:
            assert (h - f) % sz == 0 and h not in ch, 'a held object free or out of place'
        assert g.get(('minuse', f), 0) == len(out), 'the count is not the objects out'
        assert len(ch) + len(out) == nobj, 'an object lost'
        per.setdefault(c, []).append(f)
    for h in hands:
        assert h - h % FRAME in frames, 'a held object in no frame of the slab'
    for c in range(8):
        fs = per.get(c, [])
        assert g.get(('taken', c), 0) == len(fs), 'taken is not the frames'
        lst = []; f = g.get(('pl', c), 0); prev = 0
        while f != 0:
            assert f not in lst, 'a class list loops'
            assert f in fs and g.get(('mhead', f), 0) != 0, 'a frame on a list it should not be on'
            assert g.get(('mprev', f), 0) == prev, 'a back link is wrong'
            lst.append(f); prev = f; f = g.get(('mnext', f), 0)
        assert set(lst) == {f for f in fs if g.get(('mhead', f), 0) != 0}, 'a frame with a free object off its list'

def run(rng, ncpu, steps, evc_):
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(ncpu)]
    last = [0] * ncpu           # the last object each CPU freed
    snap = [None] * ncpu; bad = [None] * ncpu; nsec = [0] * ncpu
    stall = -1; stall_left = 0
    sizes = [1, 16, 17, 100, 600, 1024, 1025, 2048, 2048, 2048, 0, 2049]
    for _ in range(steps):
        if stall_left == 0 and rng.random() < .002:
            stall = rng.randrange(ncpu); stall_left = rng.randrange(50, 400)
        k = rng.randrange(ncpu)
        if stall_left > 0:
            stall_left -= 1
            if k == stall: continue
        c = cpus[k]; pc = c['pc']; ins = PROG[pc]; l = c['l']
        # the discipline
        if pc in (84, 158) and g.get(('owner', 1), 0) == 0:
            if any(hand(o) == l.get('p', 0) for j, o in enumerate(cpus) if j != k):
                evc_['discipline held a free back'] += 1
                continue
        v = 0
        if ins[0] == '.choose':
            x = ins[1]
            if x == 'op': v = rng.choice([0, 0, 0, 0, 1, 1, 2, 3])
            elif x == 'size': v = rng.choice(sizes)
            elif x == 'f': v = rng.randrange(0, 10)
            elif x == 'ef': v = rng.randrange(0, 10)
            elif x == 'x': v = rng.randrange(0, 1 << 64)
            elif x == 'p':
                r = rng.random()
                frames = [f for (w, f), vv in g.items() if w == 'fown' and vv == SLAB]
                if r < .3 and last[k]: v = last[k]
                elif r < .5 and frames: v = rng.choice(frames) + rng.randrange(0, FRAME)
                elif r < .7 and frames: v = rng.choice(frames) + 16 * rng.randrange(0, 256)
                elif r < .85: v = FRAME * rng.randrange(0, 14) + 16 * rng.randrange(0, 256)
                else: v = rng.randrange(0, 1 << 64)
        was_in = in_sec(pc)
        if pc in BAD: bad[k] = BAD[pc]; evc_['bad: ' + BAD[pc]] += 1
        if pc in (185,): raise AssertionError('a free of any number at all pushed')
        if pc in (139, 213):
            f = l['f']; cl = g.get(('faux', f), 0)
            assert g.get(('minuse', f), 0) == 0
            assert len(chain(g, g.get(('mhead', f), 0))) == FRAME // (16 << cl), 'a frame returned with an object out'
            assert all(hand(o) - hand(o) % FRAME != f for o in cpus if hand(o)), 'a frame returned under a held object'
            for cc in range(8):
                x = g.get(('pl', cc), 0)
                while x: assert x != f, 'a returned frame still on a list'; x = g.get(('mnext', x), 0)
            evc_['frame returned'] += 1
        if pc == 37: evc_['grow'] += 1
        if pc == 34: evc_['no frame to be had'] += 1
        if pc == 8: evc_['size refused'] += 1
        if pc == 61: evc_['frame filled, off the list'] += 1
        if pc == 118: evc_['full frame freed into, onto the list'] += 1
        if pc in (131, 205) : evc_['unlinked after another'] += 1
        if pc in (133, 207): evc_['unlinked at the head'] += 1
        if pc == 129 and l.get('pv', 0) == 0 and l.get('nx', 0) == 0: evc_['the one frame kept'] += 1
        if pc == 113: last[k] = l['p']; evc_['freed'] += 1
        if pc == 57: evc_['allocated'] += 1
        wrote = step(g, c, v)
        now_in = in_sec(c['pc'])
        if not was_in and now_in:
            snap[k] = {kk: vv for kk, vv in g.items() if kk[0] in SLABW}; bad[k] = None; nsec[k] = 0
        if now_in:
            nsec[k] += 1
            assert nsec[k] <= SLAB2_MAX, 'a section too long'
        if was_in and not now_in and bad[k]:
            # a holder may have written its own object's first word meanwhile
            hs = {('onext', hand(o)) for o in cpus if hand(o)}
            cur = {kk: vv for kk, vv in g.items() if kk[0] in SLABW and kk not in hs}
            old = {kk: vv for kk, vv in snap[k].items() if kk not in hs}
            assert cur == old, 'a bad path wrote'
        holders = [o for o in cpus if in_sec(o['pc'])]
        assert len(holders) <= 1, 'two CPUs in a section'
        if not holders:
            stable(g, cpus)

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
    rng = random.Random(7)
    keys = ['allocated', 'freed', 'grow', 'no frame to be had', 'size refused', 'frame filled, off the list',
            'full frame freed into, onto the list', 'frame returned', 'the one frame kept',
            'unlinked after another', 'unlinked at the head', 'bad: foreign', 'bad: interior', 'bad: double',
            'discipline held a free back']
    evc_ = {k: 0 for k in keys}
    for r in range(runs):
        run(rng, 2 + r % 5, steps, evc_)
    for k in keys:
        print(f'{k}: {evc_[k]}')
        assert evc_[k] > 0, f'never happened: {k}'
    print(f'slab2_sim: {runs} runs of {steps} steps, the invariant held')

main()
