# Copyright 2026 Pebblebed Management Company, LLC.
# The boot allocator's invariant on executions (HACKING.md, traps:
# check an invariant on executions before proving it). The program is
# read from memory_management/boot_alloc.lean's prog_eq literal and run
# by model/Sem.lean's semantics, transliterated, on one CPU: a module,
# a map of entries that overlap, abut, straddle the module and the
# limits, a bump, allocations, the release, allocations after it.
#
# After every step:
#   the regions: each non-empty, page-aligned, inside
#       [BOOT_LOW_MEMORY, BOOT_MAP_LIMIT), below maxend, no two
#       overlapping, none meeting the module; at most BOOT_MAX_REGIONS;
#   the bump, once started: KERNEL_LMA <= bnext <= blimit, page-aligned,
#       inside one region up to its end; bnext never decreases; after
#       the release it does not move;
#   the hand-over: no page freed twice; a freed page is page-aligned,
#       in a region and not in [KERNEL_LMA, bnext); once the release
#       is done every such page is freed.
# At every allocation: its pages are inside the bump's region, above
# every earlier allocation, and never freed.
# The events the theorems are about are counted and a run fails if one
# never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 memory_management/boot_alloc_sim.py [runs]
import os, re, random, sys

# BOOT_ALLOC_SRC names another copy of the program's text: a mutant, to
# see that the checks bite.
SRC = os.environ.get('BOOT_ALLOC_SRC') or os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boot_alloc.lean')
F = 4096
LOW = KL = 1 << 20
LIM = 549755813888
MAXR = 32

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
assert len(PROG) == 204

def ev(l, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return l.get(e[1], 0)
    if h == '.add': return ev(l, e[1]) + ev(l, e[2])
    if h == '.mul': return ev(l, e[1]) * ev(l, e[2])
    if h == '.sub': return max(0, ev(l, e[1]) - ev(l, e[2]))
    if h == '.mod': return ev(l, e[1]) % ev(l, e[2]) if ev(l, e[2]) else ev(l, e[1])
    if h == '.sym': return e[2]
    raise ValueError(e)

def evc(l, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(l, k[1]) == ev(l, k[2])
    if h == '.ne': return ev(l, k[1]) != ev(l, k[2])
    if h == '.lt': return ev(l, k[1]) < ev(l, k[2])
    if h == '.and': return evc(l, k[1]) and evc(l, k[2])
    if h == '.or': return evc(l, k[1]) or evc(l, k[2])
    raise ValueError(k)

def ref(l, r):
    if r[0] == 'Ref.scalar': return (r[1], 0)
    return (r[1], ev(l, r[2]))

def step(g, c, v):
    ins = PROG[c['pc']]; op = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if op == '.assign': l[ins[1]] = ev(l, ins[2])
    elif op == '.load': l[ins[1]] = g.get(ref(l, ins[2]), 0)
    elif op == '.store': g[ref(l, ins[1])] = ev(l, ins[2])
    elif op == '.fetchAdd':
        r = ref(l, ins[2]); old = g.get(r, 0); g[r] = old + ev(l, ins[3]); l[ins[1]] = old
    elif op == '.choose': l[ins[1]] = v if v < ev(l, ins[2]) else 0
    elif op == '.br': nxt = c['pc'] + 1 if evc(l, ins[1]) else ins[2]
    elif op == '.jmp': nxt = ins[1]
    elif op in ('.label', '.prim'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def regions(g):
    return [(g.get(('rs', i), 0), g.get(('re', i), 0)) for i in range(g.get(('nreg', 0), 0))]

def check(g, c, st):
    G = lambda x: g.get((x, 0), 0)
    pc = c['pc']
    R = regions(g)
    assert len(R) <= MAXR
    ms, me = G('ms'), G('me')
    for j, (s, e) in enumerate(R):
        assert s < e and s % F == 0 and e % F == 0, 'a region empty or unaligned'
        assert LOW <= s and e <= LIM and e <= G('maxend')
        if pc >= 7 and ms < me:
            assert e <= ms or me <= s, 'a region meets the module'
        for (s2, e2) in R[:j]:
            assert e <= s2 or e2 <= s, 'two regions overlap'
    bn, bl = G('bnext'), G('blimit')
    assert bn >= st['bn'], 'the bump went back'
    st['bn'] = bn
    if pc >= 158:                       # the bump is started
        assert bl != 0 and KL <= bn <= bl and bn % F == 0
        if pc < 190:
            assert any(s <= bn and e == bl for (s, e) in R), 'the bump is in no region'
    if pc >= 190:
        assert bn == bl
        if st['closed'] is None: st['closed'] = bn
        assert bn == st['closed'], 'an allocation after the release'
    for (w, p), k in g.items():
        if w != 'freed' or k == 0: continue
        assert k == 1, 'a page freed twice'
        assert p % F == 0 and any(s <= p < e for (s, e) in R)
        assert not (KL <= p < bn), 'a page of the image or the bump freed'
        assert not (ms < me and ms <= p < me)
    if pc >= 190:
        for (s, e) in R:
            for p in range(s, e, F):
                if not (KL <= p < bn):
                    assert g.get(('freed', p), 0) == 1, 'a usable page not handed over'

def run(rng, ev_count):
    g = {}; c = {'pc': 0, 'l': {}}
    st = {'bn': 0, 'closed': None}
    base = KL - 4 * F
    def addr(): return base + rng.randrange(0, 40 * F) if rng.random() < .9 else LIM - 3 * F + rng.randrange(0, 6 * F)
    many = rng.random() < .1          # a map of many small regions apart
    plan_adds = 36 if many else rng.randrange(0, 40)
    adds = 0; allocs = rng.randrange(0, 6); late = 0; hi = 0
    for _ in range(40000):
        pc = c['pc']
        if pc in (155, 156): ev_count['no image region'] += 1; return
        ins = PROG[pc]
        v = 0
        if ins[0] == '.choose':
            x = ins[1]
            if x in ('s', 'e'):
                v = addr() if rng.random() < .8 else 0
                if x == 'e' and rng.random() < .6: v = c['l'].get('s', 0) + rng.randrange(0, 6 * F)
            elif x == 'st': v = KL + (64 + 2 * adds) * F if many else addr()
            elif x == 'en': v = c['l']['st'] + F if many else c['l']['st'] + rng.randrange(0, 12 * F) if rng.random() < .8 else base + rng.randrange(0, 40 * F)
            elif x == 'go':
                if pc in (7, 119):
                    v = 1 if adds < plan_adds else 0; adds += 1
                else:
                    v = 1 if allocs > 0 else 0; allocs -= 1
            elif x == 'x': v = rng.randrange(0, 6)
            elif x == 'np': v = rng.randrange(0, 4)
        if pc in (40, 71, 103): ev_count['overlap refused'] += 1
        if pc in (43, 74, 106): ev_count['a thirty-third region'] += 1
        if pc == 56 : ev_count['module cut out'] += 1
        if pc == 143: ev_count['bump past the module'] += 1
        if pc in (166, 198): ev_count['out of pages'] += 1
        if pc == 182: ev_count['page freed'] += 1
        step(g, c, v)
        check(g, c, st)
        if c['pc'] in (170, 202) and pc in (169, 201):
            p = c['l']['p']; w = c['l']['w']
            assert p >= hi and p % F == 0, 'allocations overlap'
            hi = p + w
            assert any(s <= p and p + w <= e for (s, e) in regions(g)) or w == 0
            assert KL <= p
            if w: ev_count['allocation'] += 1
            if pc == 201 and w: raise AssertionError('pages after the release')
        if c['pc'] == 202:
            late += 1
            if late > 6:
                # no allocation was ever freed
                for p in range(KL, hi, F):
                    assert g.get(('freed', p), 0) == 0
                ev_count['released'] += 1
                if any(KL <= s and s < g[('bnext', 0)] for (s, e) in regions(g)): ev_count['skipped the bump'] += 1
                return
    raise AssertionError('run did not finish')

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(1)
    keys = ['overlap refused', 'a thirty-third region', 'module cut out', 'bump past the module',
            'out of pages', 'page freed', 'allocation', 'released', 'no image region', 'skipped the bump']
    ev_count = {k: 0 for k in keys}
    for _ in range(runs):
        run(rng, ev_count)
    for k in keys:
        print(f'{k}: {ev_count[k]}')
        assert ev_count[k] > 0, f'never happened: {k}'
    print(f'boot_alloc_sim: {runs} runs, the invariant held')

main()
