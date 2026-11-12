# Copyright 2026 Pebblebed Management Company, LLC.
# The invariant of the slab with per-frame state, on executions
# (HACKING.md, traps: check an invariant on executions before proving
# it). The program is read from slab.lean's progA_eq literal and run
# by model/Sem.lean's semantics, transliterated: objects allocated,
# written and freed by their holders, any number at all freed (a
# second free, an interior pointer, a foreign frame's address), and
# other owners taking and returning frames, across CPUs, one CPU now
# and then stalled. One run in ten adds a crowd: eight CPUs allocating
# 1024-byte objects (four to a frame), each holder parked with its
# object for a while, so that several objects of one frame are out at
# once with another frame of the class listed (each CPU of the
# program holds one object at a time, and without the crowd that
# state was never reached).
#
# The discipline (slab.lean): a CPU does not enter slab_free's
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
# In a section:
#   a bad path stores nothing;
#   a free of any number at all never pushes (it takes the bad path),
#       and a holder's free of its own object always does;
#   a frame goes back only with no object out and every object of it
#       on its chain, and is then on no list;
#   the section is at most SLAB2_MAX steps.
# The events are counted and a run fails if one never happened.
#
# From the root: python3 memory_management/slab_alloc/slab_sim.py [runs] [steps]
#
# With --mutants, the same runs on each of five edits of the parsed
# program, one at a time, and every one must fail (a check that never
# fails is no evidence, HACKING.md): the walk of the free chain skipped
# (its loop test made a jump past it, so x is the chain's head), the
# remainder test skipped (an interior pointer goes on), the owner test
# skipped (a foreign frame's address goes on), and the frame's return
# made unconditional (the test that minuse is zero made a jump toward
# the return, and the test that keeps a class's one frame made a jump
# into the unlink: both tests that stand between a free and the
# return), and the count test alone made the same jump (the frame
# returned with objects still out; only the crowd reaches it). Each
# prints the check that caught it; the exit is nonzero if a mutant
# survives. SLAB2_SRC, as boot_alloc_sim.py's
# BOOT_ALLOC_SRC, still names another copy of the program's text.
import os, re, random, sys

SRC = os.environ.get('SLAB2_SRC') or os.path.join(os.path.dirname(os.path.abspath(__file__)), 'slab.lean')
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
assert len(PROG) == 155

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

# Places in the program, found by their instructions.
def find(pred, nth=0):
    hits = [i for i, ins in enumerate(PROG) if pred(ins)]
    return hits[nth]
def R(name, var): return ('Ref.at', name, ('.var', var))
V = lambda x: ('.var', x)
ACQ = [i for i, ins in enumerate(PROG) if ins[0] == '.cas' and ins[1] == 'old']
REL = [i for i, ins in enumerate(PROG) if ins[0] == '.xchg' and ins[2] == R('owner', 'l')]
assert len(ACQ) == 2 and len(REL) == 3
BADPC = [i for i, ins in enumerate(PROG) if ins == ('.prim', 'slab_bad_free')]
BAD = dict(zip(BADPC, ('foreign', 'interior', 'double')))
PC_POP = find(lambda i: i == ('.store', R('mhead', 'f'), V('h')))
PC_PUSH = find(lambda i: i == ('.store', R('mhead', 'f'), V('p')))
PC_RET = find(lambda i: i[0] == '.xchg' and i[2] == R('fown', 'f'))
PC_GROW = find(lambda i: i == ('.store', R('faux', 'f'), V('c')))
PC_FILLED = find(lambda i: i == ('.load', 'nx', R('mnext', 'f')), 0)
PC_JOIN = find(lambda i: i == ('.load', 'nx', R('pl', 'c')))
PC_UNL_MID = find(lambda i: i == ('.store', R('mnext', 'pv'), V('nx')))
PC_UNL_HEAD = find(lambda i: i == ('.store', R('pl', 'c'), V('nx')), 1)
PC_KEEP = find(lambda i: i[0] == '.br' and i[1][0] == '.or' and i[1][1] == ('.ne', V('pv'), ('.sym', 'FRAME_NONE', 0)))
PC_REFUSED = find(lambda i: i[0] == '.br' and i[1][0] == '.or' and i[1][1][0] == '.eq') + 1
PC_NTEST = find(lambda i: i[0] == '.br' and i[1] == ('.eq', V('n'), ('.lit', 0)))
PC_SCRIB = find(lambda i: i == ('.store', R('onext', 'o'), V('x')))
SLABW = ('pl', 'onext', 'faux', 'mhead', 'minuse', 'mprev', 'mnext')

def chain(g, h, lim=4096):
    out = []
    while h != 0:
        assert h not in out, 'a free list loops'
        out.append(h); h = g.get(('onext', h), 0)
        assert len(out) <= lim
    return out

def stable(g, hands):
    frames = [f for (w, f), v in g.items() if w == 'fown' and v == SLAB]
    hands = [h for h in hands if h]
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
        lst = []; f = g.get(('pl', c), 0); prev = 0
        while f != 0:
            assert f not in lst, 'a class list loops'
            assert f in fs and g.get(('mhead', f), 0) != 0, 'a frame on a list it should not be on'
            assert g.get(('mprev', f), 0) == prev, 'a back link is wrong'
            lst.append(f); prev = f; f = g.get(('mnext', f), 0)
        assert set(lst) == {f for f in fs if g.get(('mhead', f), 0) != 0}, 'a frame with a free object off its list'

def run(rng, ncpu, steps, evc_, crowd=False):
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(ncpu)]
    hands = [0] * ncpu          # the object in each CPU's hand
    last = [0] * ncpu           # the last object each CPU freed
    snap = [None] * ncpu; bad = [None] * ncpu; nsec = [0] * ncpu
    stall = -1; stall_left = 0
    park = [0] * ncpu           # in a crowd, a holder parked with its object
    sizes = [1, 16, 17, 100, 600, 1024, 1025, 2048, 2048, 2048, 0, 2049]
    if crowd: sizes = [600, 1024]
    def holder(): return g.get(('owner', 1), 0)
    for _ in range(steps):
        if stall_left == 0 and rng.random() < .002:
            stall = rng.randrange(ncpu); stall_left = rng.randrange(50, 400)
        k = rng.randrange(ncpu)
        if park[k] > 0:
            park[k] -= 1; continue
        if stall_left > 0:
            stall_left -= 1
            if k == stall: continue
        c = cpus[k]; pc = c['pc']; ins = PROG[pc]; l = c['l']
        # the discipline
        if pc == ACQ[1] and holder() == 0:
            if any(hands[j] == l.get('p', 0) for j in range(ncpu) if j != k):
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
        was_in = holder() == k + 1
        if pc in BAD:
            bad[k] = BAD[pc]; evc_['bad: ' + BAD[pc]] += 1
            assert l.get('hd', 0) == 0, "a holder's own free took the bad path"
        if pc == PC_PUSH:
            assert l.get('hd', 0) == 1 and hands[k] == l['p'], 'a free of any number at all pushed'
            last[k] = l['p']; evc_['freed'] += 1
        if pc == PC_RET:
            f = l['f']; cl = g.get(('faux', f), 0)
            assert g.get(('minuse', f), 0) == 0, 'a frame returned with its count not zero'
            assert len(chain(g, g.get(('mhead', f), 0))) == FRAME // (16 << cl), 'a frame returned with an object out'
            assert all(h - h % FRAME != f for j, h in enumerate(hands) if h and j != k), 'a frame returned under a held object'
            for cc in range(8):
                x = g.get(('pl', cc), 0)
                while x: assert x != f, 'a returned frame still on a list'; x = g.get(('mnext', x), 0)
            evc_['frame returned'] += 1
        if pc == PC_GROW: evc_['grow'] += 1
        if pc == REL[0]: evc_['no frame to be had'] += 1
        if pc == PC_REFUSED: evc_['size refused'] += 1
        if pc == PC_FILLED: evc_['frame filled, off the list'] += 1
        if pc == PC_JOIN: evc_['full frame freed into, onto the list'] += 1
        if pc == PC_UNL_MID: evc_['unlinked after another'] += 1
        if pc == PC_UNL_HEAD: evc_['unlinked at the head'] += 1
        if pc == PC_KEEP and l.get('pv', 0) == 0 and l.get('nx', 0) == 0: evc_['the one frame kept'] += 1
        if pc == PC_POP: evc_['allocated'] += 1
        if pc == PC_NTEST and l.get('n', 0) != 0 and (g.get(('mprev', l['f']), 0) or g.get(('mnext', l['f']), 0)):
            evc_['freed into a frame with objects out, another listed'] += 1
        if pc == PC_SCRIB: assert hands[k] == l['o'] != 0
        step(g, c, v)
        now_in = holder() == k + 1
        if not was_in and now_in:
            snap[k] = {kk: vv for kk, vv in g.items() if kk[0] in SLABW}; bad[k] = None; nsec[k] = 0
        if now_in:
            nsec[k] += 1
            assert nsec[k] <= SLAB2_MAX, 'a section too long'
        if was_in and not now_in:
            if pc == REL[1]:                                    # slab_alloc's release
                hands[k] = l.get('o', 0)
                if hands[k] and crowd: park[k] = rng.randrange(200, 3000)
            if pc == REL[2] and not bad[k] and l.get('hd', 0) == 1 and l.get('p', 0): hands[k] = 0
            if bad[k]:
                # a holder may have written its own object's first word meanwhile
                hs = {('onext', h) for h in hands if h}
                cur = {kk: vv for kk, vv in g.items() if kk[0] in SLABW and kk not in hs}
                old = {kk: vv for kk, vv in snap[k].items() if kk not in hs}
                assert cur == old, 'a bad path wrote'
        assert holder() in range(0, ncpu + 1)
        if holder() == 0:
            stable(g, hands)

KEYS = ['allocated', 'freed', 'grow', 'no frame to be had', 'size refused', 'frame filled, off the list',
        'full frame freed into, onto the list', 'frame returned', 'the one frame kept',
        'unlinked after another', 'unlinked at the head', 'freed into a frame with objects out, another listed', 'bad: foreign', 'bad: interior', 'bad: double',
        'discipline held a free back']

def simulate(runs, steps, quiet=False):
    rng = random.Random(7)
    evc_ = {k: 0 for k in KEYS}
    for r in range(runs):
        run(rng, 2 + r % 5, steps, evc_)
        if r % 10 == 9: run(rng, 8, steps, evc_, crowd=True)
    for k in KEYS:
        if not quiet: print(f'{k}: {evc_[k]}')
        assert evc_[k] > 0, f'never happened: {k}'

# The five mutants, each a list of tests replaced by jumps, found by
# their instructions as the places above are.
def br_to_jmp(pred, to_next=False):
    pc = find(lambda i: i[0] == '.br' and pred(i[1]))
    return pc, ('.jmp', pc + 1 if to_next else PROG[pc][2])
MUTANTS = {
    'the walk skipped': [br_to_jmp(lambda k: k == ('.and', ('.ne', V('x'), ('.lit', 0)), ('.ne', V('x'), V('p'))))],
    'the remainder test skipped': [br_to_jmp(lambda k: k == ('.ne', V('r'), ('.lit', 0)))],
    'the owner test skipped': [br_to_jmp(lambda k: k == ('.ne', V('ow'), ('.sym', 'FRAME_OWNER_SLAB', SLAB)))],
    "the frame's return unconditional": [br_to_jmp(lambda k: k == ('.eq', V('n'), ('.lit', 0)), to_next=True),
                                         br_to_jmp(lambda k: k == ('.or', ('.ne', V('pv'), ('.sym', 'FRAME_NONE', 0)),
                                                                    ('.ne', V('nx'), ('.sym', 'FRAME_NONE', 0))), to_next=True)],
    'the count test skipped': [br_to_jmp(lambda k: k == ('.eq', V('n'), ('.lit', 0)), to_next=True)],
}

def mutants(runs, steps):
    survived = 0
    for name, edits in MUTANTS.items():
        orig = list(PROG)
        for pc, ins in edits: PROG[pc] = ins
        pcs = ', '.join(str(pc) for pc, _ in edits)
        try:
            simulate(runs, steps, quiet=True)
            print(f'mutant {name} (pc {pcs}): SURVIVED'); survived += 1
        except AssertionError as e:
            print(f'mutant {name} (pc {pcs}): failed: {e}')
        finally:
            PROG[:] = orig
    print(f'slab_sim --mutants: {len(MUTANTS) - survived} of {len(MUTANTS)} failed')
    return survived == 0

def main():
    args = [a for a in sys.argv[1:] if a != '--mutants']
    runs = int(args[0]) if len(args) > 0 else 60
    steps = int(args[1]) if len(args) > 1 else 40000
    if '--mutants' in sys.argv:
        sys.exit(0 if mutants(runs, steps) else 1)
    simulate(runs, steps)
    print(f'slab_sim: {runs} runs of {steps} steps, the invariant held')

main()
