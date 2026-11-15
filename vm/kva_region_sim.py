# Copyright 2026 Pebblebed Management Company, LLC.
# The region allocator's invariant on executions (HACKING.md, traps:
# check an invariant on executions before proving it). The program is
# read from vm/kva_region.lean's prog_eq literal and run by
# model/Sem.lean's semantics, transliterated: random allocs and frees
# of runs across CPUs, the boot CPU donating records and freeing the
# whole area, one CPU now and then stalled for hundreds of steps.
#
# After every step:
#   the lock: no two CPUs in a section;
#   CpuOK: each CPU's facts by pc, and no CPU at a dead pc (the four
#       bad paths the proof shows dead);
#   Stable, when no CPU is inside a section's body: the free extents
#       are a chain from head, sorted, valid and not adjacent; the
#       pool is a chain; no record on both or twice; every record is
#       one the boot CPU donated; every held run is a run of the area,
#       meets no free extent and no other held run.
#   The count, when no CPU is inside a section's body: nfree is the
#       sum of np over the free list plus the pages dropped so far at
#       the live bad path (pc 135, a free with the pool empty, which
#       the C panics at and the model falls through). With
#       COUNT_STRICT=1 a CPU at pc 135 never steps again, as in the
#       C (vm/kva_region_count.lean's CReach), and the count is the
#       sum alone: count_is_sum as proved.
#   At alloc's subtraction (pc 65): npages <= fp, so it does not wrap
#       (count_no_wrap).
# At every entry to a section: the CPU run alone reaches its release
#   within KVAREGION_MAX steps (the witness of the invariant's clause
#   for a CPU in a section) and Stable holds there, and unless the run
#   passed pc 135 nfree is the sum of the free list there plus the
#   pages dropped before (count_in_section; none dropped, strictly).
# With BOOT_ORDER=1 the runs are vm/kva_region_pool.lean's BReach: the
#   boot CPU does not take its first run before every record is
#   donated. Then no CPU is ever at pc 135 (pool_never_empty; these
#   runs have at most eight CPUs, so it is the invariant that is
#   tried, not the bound), and when no CPU is inside a section's body
#   the free extents and the held runs are the whole area (Tight's
#   cover, with Stable's disjointness: their pages sum to KVA_PAGES),
#   every donated record is on a list, and the free extents are at
#   most the holders and one (ext_le).
# The events the theorems are about are counted and a run fails if
# one never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 vm/kva_region_sim.py [runs] [steps]
import copy, os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'kva_region.lean')
PAGE, BASE, SIZE, PAGES, EXT = 4096, 0xffff808000000000, 0x8000000000, 0x8000000, 11
END = BASE + SIZE
# The boot CPU mostly donates its first EARLY records: a fraction of
# the pool, so the runs at large can still find it empty.
EARLY = min(40, EXT // 4)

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
COUNT_STRICT = os.environ.get('COUNT_STRICT') == '1'
BOOT_ORDER = os.environ.get('BOOT_ORDER') == '1'
assert len(PROG) == 152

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
    elif op == '.store':
        g[ref(c, ins[1])] = ev(c, ins[2])
        g['stores'] = g.get('stores', 0) + 1        # for the lists' cache (lists)
    elif op == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif op == '.choose': l[ins[1]] = v if v < ev(c, ins[2]) else 0
    elif op == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif op == '.jmp': nxt = ins[1]
    elif op in ('.label', '.prim'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

# Roles by pc, the view and CpuOK (vm/kva_region_inv.lean).
def in_crit(pc): return 12 <= pc <= 15 or 37 <= pc <= 67 or 88 <= pc <= 148
def crit_body(pc): return 12 <= pc <= 14 or 37 <= pc <= 66 or 88 <= pc <= 147
def held_pc(pc): return pc == 24 or 67 <= pc <= 147
DEAD = (28, 29, 72, 73, 78, 79, 106, 107, 113, 114)

def hold(c):
    l = c['l']
    if c['id'] == 0 and l.get('bt', 0) == 0: return (BASE, PAGES)
    if held_pc(c['pc']) and l.get('va', 0) != 0: return (l['va'], l.get('npages', 0))
    return None

def dn(c):
    if c['id'] != 0: return 0
    d = c['l'].get('dn', 0)
    return d + 1 if 15 <= c['pc'] <= 17 else d

def chain(g, h):
    out, seen = [], set()
    while h != 0:
        assert h not in seen, 'chain loops'
        out.append(h); seen.add(h); h = g.get(('next', h), 0)
    return out

def run_ok(r):
    va, n = r
    return n >= 1 and BASE <= va and va + n * PAGE <= END and va % PAGE == 0

# The two lists of a memory, walked again only after a store: with
# KVA_EXTENTS records on the pool a walk a step is most of a run.
LISTS = {}
def lists(g, cached):
    if not cached:
        return chain(g, g.get(('head', 0), 0)), chain(g, g.get(('pool', 0), 0))
    if LISTS.get('at') != g.get('stores', 0):
        LISTS['at'] = g.get('stores', 0)
        LISTS['L'] = chain(g, g.get(('head', 0), 0))
        LISTS['P'] = chain(g, g.get(('pool', 0), 0))
        assert len(set(LISTS['L'] + LISTS['P'])) == len(LISTS['L'] + LISTS['P']), 'a record twice'
        LISTS['max'] = max(LISTS['L'] + LISTS['P'] + [0])
        LISTS['min'] = min(LISTS['L'] + LISTS['P'] + [1])
    return LISTS['L'], LISTS['P']

def stable(g, views, cached=False):
    L, P = lists(g, cached)
    if cached:
        dmax = max([d for _, d in views] + [0])
        assert dmax <= EXT
        assert 1 <= LISTS['min'] and LISTS['max'] <= dmax, 'a record nobody donated'
        return stable_ivs(g, views, L)
    assert len(set(L + P)) == len(L + P), 'a record twice'
    dmax = max([d for _, d in views] + [0])
    assert dmax <= EXT
    assert all(1 <= e <= dmax for e in L + P), 'a record nobody donated'
    return stable_ivs(g, views, L)

def stable_ivs(g, views, L):
    iv = [(g.get(('base', e), 0), g.get(('np', e), 0)) for e in L]
    assert all(run_ok(i) for i in iv), 'a free extent is not a run'
    for a, b in zip(iv, iv[1:]):
        assert a[0] + a[1] * PAGE < b[0], 'extents out of order or adjacent'
    hs = [h for h, _ in views if h is not None]
    assert all(run_ok(h) for h in hs), 'a held run is not a run'
    spans = sorted([(a, a + n * PAGE) for a, n in iv + hs])
    for a, b in zip(spans, spans[1:]):
        assert a[1] <= b[0], 'two runs overlap'
    return L

def cpu_ok(c):
    pc, l = c['pc'], c['l']; g = l.get
    boot = c['id'] == 0 and g('bt', 0) == 0
    assert pc not in DEAD, f'dead pc {pc}'
    if 4 <= pc <= 11 or 15 <= pc <= 17: assert c['id'] == 0 and g('dn', 0) < EXT
    if 5 <= pc <= 11 or 15 <= pc <= 16: assert g('e', 0) == g('dn', 0) + 1
    if 21 <= pc <= 23: assert boot
    if pc in (22, 23): assert g('va') == BASE
    if pc == 23: assert g('npages') == PAGES
    if pc == 24 or 25 <= pc <= 36 or 67 <= pc <= 87: assert not boot
    if pc == 27: assert g('npages', 0) >= 1
    if 70 <= pc <= 87: assert g('va', 0) != 0
    if 75 <= pc <= 80: assert g('len') == g('npages') * PAGE
    if 76 <= pc <= 77: assert g('off') == g('va') - BASE
    if pc == 77: assert g('room') == SIZE - g('len')
    if 81 <= pc <= 87: assert g('end') == g('va') + g('npages') * PAGE

# The section bound: KVAREGION_MAX = 30 + 7 * KVA_EXTENTS, and for a
# list of len extents 30 + 7 * len: seven steps for each extent the
# walk passes, and at most 30 around it (vm/kva_region_inv.lean,
# BODY_MAX; the proof adds its stages' worst cases, so it is one more
# than any run takes).
def body_max(nlist): return 30 + 7 * nlist

def run(seed, n, steps):
    rnd = random.Random(seed)
    g = {}
    LISTS.clear()
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
    ev_count = dict.fromkeys(['donate', 'alloc', 'fail', 'exact_head', 'exact_mid', 'shrink',
                              'both', 'below', 'above', 'new_head', 'new_mid', 'nopool', 'walk3', 'sub', 'count', 'release'], 0)
    stall, stall_left, worst, dropped = None, 0, 0, 0
    for _ in range(steps):
        if stall_left == 0 and rnd.random() < 0.002:
            stall, stall_left = rnd.randrange(n), rnd.randrange(50, 600)
        k = rnd.randrange(n)
        if BOOT_ORDER and cpus[0]['l'].get('bt', 0) == 0:
            k, stall_left = 0, 0        # the boot runs alone, as kva_region_init does
        if stall_left > 0:
            stall_left -= 1
            if k == stall and n > 1:
                continue
        c = cpus[k]; pc = c['pc']; ins = PROG[pc]
        if COUNT_STRICT and pc == 135:
            continue                    # the C does not return from it
        if BOOT_ORDER and pc == 20 and c['id'] == 0 and c['l'].get('bt', 0) == 0 \
                and c['l'].get('dn', 0) != EXT:
            continue                    # BootOrder: not before the last donation
        if pc == 70 and rnd.random() < 0.97:
            continue                    # a holder keeps its run a while
        v = rnd.randrange(4)
        if ins[0] == '.choose' and ins[1] == 'op':
            # the boot CPU donates first, mostly; then a little of all
            d = c['l'].get('dn', 0)
            first = d < 4 and seed % 5 != 4     # one run in five may free with the pool empty
            if BOOT_ORDER and c['id'] == 0 and d < EXT:
                first = True                    # the boot donates, then frees
            v = 0 if (c['id'] == 0 and (first or (d < EARLY and rnd.random() < 0.9))) else rnd.choice([0, 1, 1, 1])
        if ins[0] == '.choose' and ins[1] == 'npages':
            r = rnd.random()
            sizes = [g.get(('np', e), 0) for e in chain(g, g.get(('head', 0), 0))]
            if r < 0.25 and sizes: v = rnd.choice(sizes) - 1          # an exact fit
            elif r < 0.9: v = rnd.randrange(6)
            elif r < 0.95: v = PAGES                                   # cannot fit
            else: v = rnd.randrange(PAGES)
        was_body = crit_body(pc)
        if pc == 65:
            # count_no_wrap: the subtraction is of a smaller from a larger
            assert c['l'].get('npages', 0) <= c['l'].get('fp', 0), 'nfree - npages wraps'
            ev_count['sub'] += 1
        if pc == 135:
            dropped += c['l'].get('npages', 0)
        step(g, c, v)
        # events, by the pc just executed
        e = {14: 'donate', 55: 'exact_head', 57: 'exact_mid', 63: 'shrink', 124: 'both', 126: 'below',
             131: 'above', 143: 'new_head', 145: 'new_mid'}.get(pc)
        if e: ev_count[e] += 1
        if c['pc'] == 135: ev_count['nopool'] += 1
        assert not (BOOT_ORDER and c['pc'] == 135), 'pool_never_empty: a CPU at pc 135'
        if pc == 67: ev_count['alloc' if c['l'].get('va', 0) else 'fail'] += 1
        # the invariant
        ins_crit = [j for j in range(n) if in_crit(cpus[j]['pc'])]
        assert len(ins_crit) <= 1, 'two CPUs in a section'
        for x in cpus: cpu_ok(x)
        views = [(hold(x), dn(x)) for x in cpus]
        if not any(crit_body(x['pc']) for x in cpus):
            L = stable(g, views, cached=True)
            tot = sum(g.get(('np', e), 0) for e in L)
            nf = g.get(('nfree', 0), 0)
            if COUNT_STRICT:
                assert nf == tot, f'count_is_sum: nfree {nf}, list {tot}, dropped {dropped}'
            assert nf == tot + dropped, f'nfree {nf}, list {tot} + dropped {dropped}'
            ev_count['count'] += 1
            if BOOT_ORDER:
                hs = [h for h, _ in views if h is not None]
                assert tot + sum(m for _, m in hs) == PAGES, 'the cover: pages free and held'
                P = lists(g, True)[1]
                assert max(d for _, d in views) == len(L) + len(P), 'a donated record on no list'
                assert len(L) <= len(hs) + 1, 'ext_le: more free extents than holders and one'
        elif crit_body(c['pc']) and not was_body:
            # just entered: the run to the release, alone
            L = chain(g, g.get(('head', 0), 0))
            if len(L) >= 3: ev_count['walk3'] += 1
            g2, c2, m, dropped_here = dict(g), copy.deepcopy(c), 0, False
            while crit_body(c2['pc']):
                dropped_here = dropped_here or c2['pc'] == 135
                step(g2, c2, 0); m += 1
                assert m <= body_max(len(L)), f'section of {m} steps over {len(L)} extents'
            assert c2['pc'] in (15, 67, 148)
            cpu_ok(c2)
            views[k] = (hold(c2), dn(c2))
            L2 = stable(g2, views)
            tot2 = sum(g2.get(('np', e), 0) for e in L2)
            over = dropped + (c['l'].get('npages', 0) if dropped_here else 0)
            assert g2.get(('nfree', 0), 0) == tot2 + over, 'the count at the release'
            if not dropped_here: ev_count['release'] += 1
            worst = max(worst, m - 7 * len(L))
    return ev_count, worst

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
    total, worst = {}, 0
    for seed in range(runs):
        n = 1 + seed % 8
        ev_count, w = run(seed, n, steps)
        worst = max(worst, w)
        for a, b in ev_count.items(): total[a] = total.get(a, 0) + b
    print('events:', ' '.join(f'{a}={b}' for a, b in total.items()))
    print('section: worst steps beyond 7 per extent:', worst, '(bound 30)')
    zero = [a for a, b in total.items() if b == 0 and not (BOOT_ORDER and a == 'nopool')]
    if BOOT_ORDER:
        assert total['nopool'] == 0
    assert not zero, f'never happened: {zero}'
    print('ok')

if __name__ == '__main__':
    main()
