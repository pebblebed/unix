# Copyright 2026 Pebblebed Management Company, LLC.
# The slab's invariant on executions (HACKING.md, traps: check an
# invariant on executions before proving it). The program is read from
# memory_management/slab_alloc/slab.lean's progA_eq literal and run by
# model/Sem.lean's semantics, transliterated: random allocations and
# frees of objects of every class across CPUs, each holder writing its
# object's first word, the other owners of frames taking and returning
# them, one CPU now and then stalled for hundreds of steps.
#
# After every step:
#   the lock: no two CPUs hold it, and the owner word names the holder;
#   CpuOK: each CPU's facts by pc, and no CPU at a dead pc (the free of
#       a null pointer inside the test, the free of a pointer outside a
#       slab frame);
#   Stable, when no CPU is inside a section's body: each class's free
#       objects are a chain from its head with no repeats; every free
#       and every held object lies in a frame the slab owns whose class
#       is the object's, at a multiple of the class size, whole inside
#       the frame, and below the carve mark of a frame being carved; no
#       held object is free or held twice; a frame being claimed is the
#       slab's; a head a CPU has just read is the head;
#   the consequences the theorems state: no two of the held and free
#       objects overlap; a held object is at least the size asked;
#   the count, when no CPU is inside a body: frames_taken[c] times the
#       objects a frame of class c holds is the class's free objects
#       plus its held ones.
# At every entry to a section's body: the CPU run alone reaches its
#   release within SLAB_MAX steps (the witness of the invariant's
#   clause for a CPU in a section) and Stable holds there.
# The events the theorems are about are counted and a run fails if one
# never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 memory_management/slab_alloc/slab_sim.py [runs] [steps]
import copy, os, re, random, sys

# SLAB_SRC names another copy of the program's text: a mutant, to see
# that the checks bite.
SRC = os.environ.get('SLAB_SRC') or os.path.join(os.path.dirname(os.path.abspath(__file__)), 'slab.lean')
FRAME, SLAB, OTHER, NFR = 4096, 2, 3, 1024
SLAB_MAX = 10 + 7 * 256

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
assert len(PROG) == 91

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
    """One instruction of CPU c on memory g; v is the environment's value."""
    if c['pc'] >= len(PROG):
        return
    ins = PROG[c['pc']]; op = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if op == '.assign': l[ins[1]] = ev(c, ins[2])
    elif op == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif op == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif op == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif op == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif op == '.choose': l[ins[1]] = v if v < ev(c, ins[2]) else 0
    elif op == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif op == '.jmp': nxt = ins[1]
    elif op in ('.label', '.prim'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

# Roles by pc and the view (slab_inv.lean).
def crit_body(pc): return 37 <= pc <= 52 or 77 <= pc <= 80
def rel_pc(pc): return pc == 53 or pc == 81
def holds(c):
    pc = c['pc']; old = c['l'].get('old', 0)
    return (pc == 21 and old == 0) or pc == 22 or 25 <= pc <= 34 or 37 <= pc <= 53 or \
           (pc == 69 and old == 0) or pc == 70 or 73 <= pc <= 81
DEAD = (60, 61, 75, 76)

def view(c):
    l = c['l']; pc = c['pc']
    hold = l.get('o', 0) if 53 <= pc <= 80 else 0
    grow = l.get('f', 0) if (pc == 30 and l.get('ow', 0) == 0) or pc == 33 else 0
    top = (l.get('c', 0), l.get('o', 0)) if pc == 26 else None
    return {'hold': hold, 'hc': l.get('c', 0), 'grow': grow, 'goff': 0, 'top': top}

def szof(c): return 16 << c
def is_frame(f): return f != 0 and f % FRAME == 0
def cls_ok(c, sz): return c <= 7 and sz == szof(c)

def cpu_ok(g, c):
    l = c['l']; pc = c['pc']; L = lambda x: l.get(x, 0)
    assert pc not in DEAD, ('dead pc', pc)
    assert pc <= 90
    if pc >= 2: assert g.get(('current', c['id']), 0) == c['id'] + 1
    if holds(c): assert g.get(('owner', 1), 0) == c['id'] + 1, 'holder is not the owner'
    if 17 <= pc <= 53 or 65 <= pc <= 81: assert L('l') == 1
    if 18 <= pc <= 53 or 66 <= pc <= 81: assert L('me') == c['id']
    if 19 <= pc <= 53 or 67 <= pc <= 81: assert L('self') == c['id'] + 1
    if 10 <= pc <= 53: assert 1 <= L('size') <= 2048
    if pc in (12, 13) or 15 <= pc <= 53: assert cls_ok(L('c'), L('sz'))
    if pc in (13, 14): assert L('sz') < L('size')
    if pc == 14: assert L('c') >= 1 and cls_ok(L('c') - 1, L('sz'))
    if 16 <= pc <= 53: assert L('size') <= L('sz')
    if pc == 28: assert L('f') < NFR
    if pc in (29, 30): assert is_frame(L('f'))
    if pc == 31: assert L('ow') != 0
    if pc == 33: assert L('f') == 0 or is_frame(L('f'))
    if pc in (34, 35): assert L('o') == 0
    if pc in (8, 9): assert L('o') == 0
    if 55 <= pc <= 76: assert L('o') != 0
    if 59 <= pc <= 76: assert L('p') == L('o')
    if pc == 63: assert L('off') == L('p') % FRAME
    if 64 <= pc <= 76: assert L('f') == L('p') - L('p') % FRAME
    if pc == 74: assert L('ow') == SLAB
    if pc == 85: assert L('ef') < NFR
    if 86 <= pc <= 89: assert is_frame(L('ef'))

def chain(g, h):
    out = []
    while h != 0:
        assert h not in out, 'chain loops'
        out.append(h); h = g.get(('onext', h), 0)
    return out

def obj_ok(g, V, c, o):
    f = o - o % FRAME
    assert c <= 7
    assert is_frame(f), ('object in no frame', o)
    assert g.get(('fown', f), 0) == SLAB, ('object in a frame not the slab\'s', o)
    assert g.get(('faux', f), 0) == c, ('object of another class', o, c)
    assert (o % FRAME) % szof(c) == 0 and o % FRAME + szof(c) <= FRAME, ('misplaced object', o)
    for v in V:
        if v['grow'] == f: assert o % FRAME < v['goff'], ('object above the carve mark', o)

def stable(g, V, count=True):
    lists = [chain(g, g.get(('fl', c), 0)) for c in range(8)]
    for c in range(8):
        for o in lists[c]: obj_ok(g, V, c, o)
    allfree = [o for L in lists for o in L]
    assert len(set(allfree)) == len(allfree), 'an object free twice'
    helds = []
    for v in V:
        if v['hold'] != 0:
            obj_ok(g, V, v['hc'], v['hold'])
            assert v['hold'] not in allfree, 'a held object is free'
            helds.append((v['hold'], v['hc']))
        if v['grow'] != 0:
            assert is_frame(v['grow']) and g.get(('fown', v['grow']), 0) == SLAB
        if v['top'] is not None:
            assert g.get(('fl', v['top'][0]), 0) == v['top'][1], 'a stale head'
    assert len(set(o for o, _ in helds)) == len(helds), 'an object held twice'
    # no two of the held and free objects overlap
    ivs = sorted([(o, o + szof(c)) for o, c in helds] +
                 [(o, o + szof(c)) for c in range(8) for o in lists[c]])
    for a, b in zip(ivs, ivs[1:]):
        assert a[1] <= b[0], ('objects overlap', a, b)
    if count:
        for c in range(8):
            per = FRAME // szof(c)
            nheld = sum(1 for _, hc in helds if hc == c)
            assert g.get(('taken', c), 0) * per == len(lists[c]) + nheld, ('count', c)
    return lists

SIZES = [0, 1, 15, 16, 17, 32, 33, 64, 100, 128, 200, 256, 500, 512, 1000, 1024, 1025, 2047, 2048, 2049]

def run(seed, ncpu, steps, ev_count):
    rnd = random.Random(seed)
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(ncpu)]
    stalled, until = None, 0
    nframes = rnd.choice([3, 6, 40])
    for n in range(steps):
        if stalled is not None and n >= until: stalled = None
        if stalled is None and rnd.random() < 0.002:
            stalled, until = rnd.randrange(ncpu), n + rnd.randrange(50, 600)
        k = rnd.randrange(ncpu)
        if k == stalled: continue
        c = cpus[k]; pc = c['pc']
        ins = PROG[pc]
        v = rnd.randrange(1 << 20)
        if pc == 3: v = rnd.choice([0, 0, 0, 0, 1, 2])
        elif pc == 5: v = rnd.choice(SIZES) if rnd.random() < 0.5 else rnd.choice([2048, 1025, 2000])
        elif pc in (27, 84): v = rnd.randrange(nframes)
        elif pc == 56:
            # write what would hurt most: an object's address, or anything
            objs = [x['l'].get('o', 0) for x in cpus] + [g.get(('fl', i), 0) for i in range(8)]
            v = rnd.choice(objs + [0, 1, rnd.randrange(1 << 64)])
        was_body = crit_body(pc)
        before = dict(c['l'])
        view_before = view(c)
        step(g, c, v)
        npc = c['pc']
        # Stable reads memory and the views: it is checked again only
        # when one of them may have moved
        moved = ins[0] in ('.store', '.xchg', '.cas') or view(c) != view_before or was_body
        # events
        if pc == 29 and c['l']['ow'] == 0: ev_count['grow'] += 1
        if pc == 29 and c['l']['ow'] != 0: ev_count['nomem'] += 1
        if pc == 52: ev_count['alloc'] += 1
        if pc == 80: ev_count['free'] += 1
        if pc == 57: ev_count['scribble'] += 1
        if pc == 7 and npc == 8: ev_count['badsize'] += 1
        if pc == 87 and c['l']['eo'] == 0: ev_count['other_take'] += 1
        if pc == 89 and c['l']['eo'] == OTHER: ev_count['other_give'] += 1
        if pc == 20 and c['l']['old'] != 0: ev_count['contended'] += 1
        # checks
        hs = [x for x in cpus if holds(x)]
        assert len(hs) <= 1, 'two holders'
        for x in cpus: cpu_ok(g, x)
        V = [view(x) for x in cpus]
        if moved and not any(crit_body(x['pc']) for x in cpus):
            lists = stable(g, V)
            if g.get(('taken', 7), 0) >= 2: ev_count['two_frames'] += 1
            for x in cpus:
                if 53 <= x['pc'] <= 76 and x['l'].get('o', 0) != 0:
                    assert x['l']['size'] <= szof(x['l']['c']), 'object smaller than asked'
        if crit_body(npc) and not was_body:
            # the run to the release, alone
            g2 = copy.deepcopy(g); c2 = copy.deepcopy(c); m = 0
            while not rel_pc(c2['pc']):
                assert crit_body(c2['pc']), ('run left the body', c2['pc'])
                assert PROG[c2['pc']][0] in ('.assign', '.load', '.store', '.br', '.jmp'), c2['pc']
                step(g2, c2, 0); m += 1
                assert m <= SLAB_MAX, 'section too long'
            ev_count['maxrun'] = max(ev_count['maxrun'], m)
            V2 = list(V); V2[k] = view(c2)
            stable(g2, V2)
            if c2['pc'] == 81:
                # the freed object is its class's head
                assert g2.get(('fl', before.get('c', 0)), 0) == before['p'], 'freed to another class'

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    names = ['grow', 'nomem', 'alloc', 'free', 'scribble', 'badsize', 'other_take', 'other_give',
             'contended', 'two_frames', 'maxrun']
    ev_count = {x: 0 for x in names}
    for seed in range(runs):
        run(seed, 2 + seed % 4, steps, ev_count)
    print(ev_count)
    for x in names:
        assert ev_count[x] > 0, ('never happened', x)
    print('ok')

main()
