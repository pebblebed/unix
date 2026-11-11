# Copyright 2026 Pebblebed Management Company, LLC.
# The group table's invariant on executions (HACKING.md, traps: check
# an invariant on executions before proving it). The program is read
# from proc/proc_table.lean's prog_eq literal and run by model/Sem.lean's
# semantics, transliterated: CPUs enter records, remove their own,
# look pids up and take ids, on random interleavings, one CPU now and
# then stalled for hundreds of steps.
#
# After every step:
#   the lock: at most one CPU between its compare-and-swap and its
#       release, and the owner word names it;
#   no CPU at the dead pc (a removal of a record not on the table).
# Stable, when no CPU is inside a section's body:
#   the chain T from `all` through `nall` has no record twice; each
#   record of it has a pid of 1..npid that no other has; a record a
#   CPU owns (taken from the allocator and not yet freed) is
#   allocated and no other CPU's; one it has entered and not removed
#   is on T, one it has not entered or has removed is off it; and T
#   is exactly the entered records.
# At events:
#   an id (a pid or a thread's) is never handed out twice;
#   proc_table_find returns the record of T with the pid, or NULL and
#   none has it;
#   a free is of an allocated record that is off the table.
# At every entry to a section: the CPU run alone reaches its release
#   within SECTION_MAX(|T|) steps and Stable holds there.
# The events the theorems are about are counted and a run fails if
# one never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 proc/proc_table_sim.py [runs] [steps]
import copy, os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'proc_table.lean')
NPROC = 4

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
assert len(PROG) == 96

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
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
    """One instruction of CPU c on memory g; v is the environment's value."""
    ins = PROG[c['pc']]; op = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if op == '.assign': l[ins[1]] = ev(c, ins[2])
    elif op == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif op == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif op == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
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

# Roles by pc. A section's body is from the instruction after the lock
# is taken to the one before its release.
BODIES = ((19, 25), (40, 53), (69, 78), (90, 92))
RELEASE = (26, 54, 79, 93)
CAS = (14, 35, 64, 85)
DEAD = (48, 49)

def body(pc): return any(a <= pc <= b for a, b in BODIES)
def holds(c):
    pc = c['pc']
    return body(pc) or pc in RELEASE or (pc - 1 in CAS and c['l'].get('old', 0) == 0) or (pc - 2 in CAS)

def view(c):
    """What the shared clauses read of a CPU outside a section's body:
    the record it owns and has not entered or has removed (its hand),
    and the record it has entered and not removed."""
    pc, l = c['pc'], c['l']
    hand = inn = 0
    if (pc == 9 and l.get('old', 0) == 0) or 10 <= pc <= 25: hand = l.get('p', 0)
    elif 26 <= pc <= 27: inn = l.get('p', 0)
    elif 54 <= pc <= 55: hand = l.get('z', 0)
    elif pc != 56: inn = l.get('mine', 0)
    return hand, inn

def chain(g, h, link):
    out = []
    while h != 0:
        assert h not in out, f'{link} chain loops at {h}'
        assert 1 <= h <= NPROC, f'{link} chain leaves the records at {h}'
        out.append(h); h = g.get((link, h), 0)
    return out

def stable(g, views):
    W = lambda w, p: g.get((w, p), 0)
    T = chain(g, W('all', 0), 'nall')
    npid = W('npid', 0)
    pids = [W('pid', p) for p in T]
    assert len(set(pids)) == len(pids), f'a pid twice: {pids}'
    for p in T:
        assert 1 <= W('pid', p) <= npid, f'pid {W("pid", p)} beyond the counter {npid}'
    owned = [x for v in views for x in v if x != 0]
    assert len(set(owned)) == len(owned), f'a record owned twice: {owned}'
    for x in owned: assert W('used', x) == 1, f'{x} owned and not allocated'
    assert sorted(T) == sorted(v[1] for v in views if v[1] != 0), f'table {T}, entered {views}'
    return T

def section_max(t): return 9 + 4 * t

def run(seed, n, steps):
    rng = random.Random(seed)
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
    count = dict.fromkeys(('enter', 'remove_head', 'remove_mid', 'free', 'id', 'find_hit', 'find_miss', 'stable',
                           'full', 'busy'), 0)
    handed = set()
    stalled, until = -1, 0
    worst = 0
    for t in range(steps):
        if t >= until:
            stalled = rng.randrange(n) if rng.random() < 0.5 else -1
            until = t + rng.randrange(50, 600)
        k = rng.randrange(n)
        if k == stalled:
            continue
        c = cpus[k]; pc = c['pc']; l = c['l']
        ins = PROG[pc]
        v = 0
        if ins[0] == '.choose':
            if ins[1] == 'want':
                v = rng.randrange(l.get('wb', 0) + 3)
                if rng.random() < 0.5: v = g.get(('pid', rng.randrange(1, NPROC + 1)), 0)
            else: v = rng.randrange(5)
        if pc in (22, 92):
            assert l['id'] not in handed, f'id {l["id"]} handed out twice'
            handed.add(l['id'])
            count['enter' if pc == 22 else 'id'] += 1
        if pc == 51: count['remove_head'] += 1
        if pc == 53: count['remove_mid'] += 1
        if pc == 55:
            z = l.get('z', 0)
            assert g.get(('used', z), 0) == 1 and z not in chain(g, g.get(('all', 0), 0), 'nall'), f'free of {z}'
            count['free'] += 1
        if pc == 9 and l.get('old', 0) != 0: count['busy'] += 1
        if pc == 78:
            T = chain(g, g.get(('all', 0), 0), 'nall')
            have = [p for p in T if g.get(('pid', p), 0) == l.get('want', 0)]
            q = l.get('q', 0)
            assert (have == [q]) if q != 0 else (have == []), f'find({l.get("want", 0)}) = {q}, table has {have}'
            count['find_hit' if q != 0 else 'find_miss'] += 1
        was_body = body(pc)
        step(g, c, v)
        hs = [j for j in range(n) if holds(cpus[j])]
        assert len(hs) <= 1, f'two CPUs hold proc_lock: {hs}'
        own = g.get(('owner', 1), 0)
        assert own == (hs[0] + 1 if hs else 0), f'owner word {own}, holders {hs}'
        for x in cpus: assert x['pc'] not in DEAD, f'bad path at {x["pc"]}'
        views = [view(x) for x in cpus]
        if not any(body(x['pc']) for x in cpus):
            T = stable(g, views)
            count['stable'] += 1
            if len(T) == min(n, NPROC): count['full'] += 1
        elif body(c['pc']) and not was_body:
            T = chain(g, g.get(('all', 0), 0), 'nall')
            g2, c2, m = dict(g), copy.deepcopy(c), 0
            while body(c2['pc']):
                step(g2, c2, rng.randrange(5)); m += 1
                assert m <= section_max(len(T)), f'section of {m} steps over a table of {len(T)}'
                assert c2['pc'] not in DEAD
            assert c2['pc'] in RELEASE
            views[k] = view(c2)
            stable(g2, views)
            worst = max(worst, m - 4 * len(T))
    return count, worst

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 40000
    total, worst = {}, 0
    for seed in range(runs):
        n = 1 + seed % 8
        count, w = run(seed, n, steps)
        worst = max(worst, w)
        for a, b in count.items(): total[a] = total.get(a, 0) + b
    print('events:', ' '.join(f'{a}={b}' for a, b in total.items()))
    print('section: worst steps beyond 4 per record:', worst, '(bound 9)')
    zero = [a for a, b in total.items() if b == 0]
    assert not zero, f'never happened: {zero}'
    print('ok')

if __name__ == '__main__':
    main()
