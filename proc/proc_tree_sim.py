# Copyright 2026 Pebblebed Management Company, LLC.
# The process tree's invariant on executions (HACKING.md, traps: check
# an invariant on executions before proving it). The program is read
# from proc/proc_tree.lean's prog_eq literal and run by model/Sem.lean's
# semantics, transliterated: CPUs that are threads of groups fork, make
# threads, leave, wait and look pids up, on random interleavings, one
# CPU now and then stalled for hundreds of steps.
#
# After every step:
#   the lock: at most one CPU between its compare-and-swap and its
#       release, and the owner word names it;
#   no CPU at a dead pc (the bad paths: an unlink of a record that is
#       not on its list).
# Stable, when no CPU is inside a section's body:
#   table     the chain T from `all` through `nall` has no record
#             twice; each record of it is allocated (`used`), LIVE or
#             ZOMBIE, with a pid of 1..npid that no other has;
#   tree      for p in T the chain K(p) from kids[p] through sib has
#             no record twice and is exactly the c in T with
#             par[c] = p; a parent is in T and LIVE (a zombie has no
#             children) and its pid is less than its child's, so the
#             parent words make a forest;
#   init      initp, when set, is in T, LIVE, with pid 1 and no
#             parent, and every other record of T has a parent; with
#             it clear no LIVE record has pid 1; a ZOMBIE always has a
#             parent (one with none left the table as it exited);
#   threads   for p in T: nthr[p] is unborn[p] plus the CPUs that are
#             threads of p plus the creators between their count and
#             their `unborn`; LIVE exactly when it is not 0; a record
#             off T has unborn 0;
#   hands     a record a CPU took from the allocator and has not
#             entered, or took off the table and has not freed, is
#             allocated, off T, and no other CPU's; a CPU's group is
#             in T and LIVE.
# At events:
#   a free    the record is allocated, off the table, nobody's parent
#             or child there, no CPU's group, and no other CPU's hand:
#             freed once, and no orphan is left naming it;
#   a pid or a thread id is never handed out twice;
#   thread_out's count is not 0 before its decrement;
#   proc_tree_find returns the record of T with the pid, or NULL and
#             none has it.
# At every entry to a section: the CPU run alone reaches its release
#   within SECTION_MAX(|T|) steps and Stable holds there.
#
# What the row's brief expected and executions refute (set the name
# in the environment to see the failing run):
#   LIVE_PARENT=1  "every live process but init has a parent that is
#       live": false once init has exited, when a group's children
#       lose their parent (proc/INVARIANTS.md says so in a
#       parenthesis); true while init lives, which is the clause
#       above.
# The events the theorems are about are counted and a run fails if
# one never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 proc/proc_tree_sim.py [runs] [steps]
import copy, os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'proc_tree.lean')
NPROC, LIVE, ZOMBIE = 4, 1, 2
LIVE_PARENT = os.environ.get('LIVE_PARENT') == '1'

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
assert len(PROG) == 281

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
BODIES = ((25, 44), (79, 98), (115, 119), (135, 194), (213, 252), (269, 278))
RELEASE = (45, 99, 120, 195, 253, 279)
CAS = (20, 74, 110, 130, 208, 264)
DEAD = (163, 164, 187, 188, 232, 233, 246, 247)

def body(pc): return any(a <= pc <= b for a, b in BODIES)
def holds(c):
    pc = c['pc']
    return body(pc) or pc in RELEASE or (pc - 1 in CAS and c['l'].get('old', 0) == 0) or (pc - 2 in CAS)

def view(c):
    """What the shared clauses read of a CPU outside a section's body:
    the group it is a thread of, the group it has counted a thread
    for and not yet made unborn, and the record in its hand."""
    pc, l = c['pc'], c['l']
    grp = l.get('grp', 0)
    if 138 <= pc <= 199: grp = 0                     # thread_out has counted it out
    owes = 0
    if 34 <= pc <= 46 or 88 <= pc <= 100: owes = l.get('np', 0)
    if 117 <= pc <= 121: owes = l.get('grp', 0)
    if pc == 56 or (pc == 55 and l.get('old', 0) == l.get('u', 0)): owes = l.get('a', 0)
    hand = 0
    if (pc in (10, 64) and l.get('old', 0) == 0) or 11 <= pc <= 31 or 65 <= pc <= 85:
        hand = l.get('np', 0)                        # allocated, not yet on the table
        if pc in (11, 12, 65, 66): hand = 0          # the record tried was in use
    if 253 <= pc <= 255: hand = l.get('z', 0)        # reaped, not yet freed
    if 195 <= pc <= 197 and l.get('parent', 0) == 0: hand = l.get('p', 0)
    return grp, owes, hand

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
    npid, ip = W('npid', 0), W('initp', 0)
    pids = [W('pid', p) for p in T]
    assert len(set(pids)) == len(pids), f'a pid twice: {pids}'
    for p in T:
        assert W('used', p) == 1, f'{p} on the table and not allocated'
        assert W('st', p) in (LIVE, ZOMBIE), f'{p} has state {W("st", p)}'
        assert 1 <= W('pid', p) <= npid, f'pid {W("pid", p)} beyond the counter {npid}'
        K = chain(g, W('kids', p), 'sib')
        assert sorted(K) == sorted(c for c in T if W('par', c) == p), f'children of {p}: {K}'
        if K: assert W('st', p) == LIVE, f'zombie {p} has children'
        q = W('par', p)
        if q != 0:
            assert q in T, f'parent {q} of {p} is off the table'
            assert W('pid', q) < W('pid', p), f'parent pid {W("pid", q)} not below {W("pid", p)}'
        elif W('st', p) == ZOMBIE:
            assert False, f'zombie {p} has no parent'
        if LIVE_PARENT and W('st', p) == LIVE and W('pid', p) != 1:
            assert q != 0 and W('st', q) == LIVE, f'live {p} (pid {W("pid", p)}) has no live parent'
        if ip != 0 and p != ip:
            assert q != 0, f'{p} has no parent while init lives'
        if ip == 0:
            assert not (W('pid', p) == 1 and W('st', p) == LIVE), 'init lives and initp is clear'
        members = sum(1 for v in views if v[0] == p) + sum(1 for v in views if v[1] == p)
        assert W('nthr', p) == W('unborn', p) + members, \
            f'nthr[{p}] = {W("nthr", p)}, unborn {W("unborn", p)}, threads and creators {members}'
        assert (W('st', p) == LIVE) == (W('nthr', p) != 0), f'{p}: state {W("st", p)}, nthr {W("nthr", p)}'
    if ip != 0:
        assert ip in T and W('st', ip) == LIVE and W('pid', ip) == 1 and W('par', ip) == 0, 'initp'
    for p in range(1, NPROC + 1):
        if p not in T: assert W('unborn', p) == 0, f'{p} off the table with unborn threads'
    hands = [v[2] for v in views if v[2] != 0]
    assert len(set(hands)) == len(hands), f'a record in two hands: {hands}'
    for h in hands:
        assert W('used', h) == 1 and h not in T, f'hand {h}'
    for v in views:
        for x in (v[0], v[1]):
            if x != 0: assert x in T and W('st', x) == LIVE, f'group {x} of a thread is not live'
    return T

def section_max(t):
    """The bound a section's run is checked against: the exit's loop
    visits each child and may walk the table for each."""
    return 30 + 14 * t + 4 * t * t

def freed(g, cpus, k, p):
    """Record p is being freed by CPU k (the exchange is its next step)."""
    W = lambda w, x: g.get((w, x), 0)
    assert W('used', p) == 1, f'free of {p}, not allocated'
    in_exit = cpus[k]['pc'] == 169
    T = chain(g, W('all', 0), 'nall')
    assert p not in T, f'free of {p}, on the table'
    for c in T:
        if in_exit and c == cpus[k]['l'].get('p', 0):
            continue                                  # the exiting group's own words are mid-section
        assert W('par', c) != p, f'free of {p}, the parent of {c}'
        assert p not in chain(g, W('kids', c), 'sib'), f'free of {p}, a child of {c}'
    for j, x in enumerate(cpus):
        grp, owes, hand = view(x)
        assert grp != p and owes != p, f'free of {p}, the group of CPU {j}'
        if j != k: assert hand != p, f'free of {p}, in the hand of CPU {j}'

def run(seed, n, steps):
    rng = random.Random(seed)
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
    count = dict.fromkeys(('boot', 'fork', 'thread', 'adopt', 'out', 'exit', 'to_init', 'orphan', 'orphan_freed',
                           'init_exit', 'parentless', 'reap', 'reap_mid', 'find_hit', 'find_miss', 'stable',
                           'unlink_mid', 'forest3'), 0)
    handed = set()
    stalled, until = -1, 0
    worst = 0
    for t in range(steps):
        if g.get(('all', 0), 0) == 0 and cpus[0]['l'].get('bt', 0) == 1 and all(x['pc'] <= 5 or x['pc'] >= 50 for x in cpus) \
                and all(x['l'].get('grp', 0) == 0 for x in cpus):
            break                                     # every group is gone: nothing more can happen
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
            if ins[1] == 'op': v = rng.choice((0, 0, 0, 0, 1, 2, 2, 3, 3, 3, 4))
            elif ins[1] == 'want':
                v = rng.randrange(l.get('wb', 0) + 3)
                if rng.random() < 0.5: v = g.get(('pid', rng.randrange(1, NPROC + 1)), 0)
            else: v = rng.randrange(6)
        # events and the checks made at them, by the pc about to run
        if pc in (169, 197, 255):
            p = l.get('c' if pc == 169 else 'p' if pc == 197 else 'z', 0)
            freed(g, cpus, k, p)
            count['orphan_freed' if pc == 169 else 'parentless' if pc == 197 else 'reap'] += 1
        if pc in (28, 82, 119):
            assert l['id'] not in handed, f'id {l["id"]} handed out twice'
            handed.add(l['id'])
            count['boot' if pc == 28 else 'fork' if pc == 82 else 'thread'] += 1
        if pc == 136:
            assert l.get('nt', 0) >= 1, 'thread_out of a group with no thread'
            count['out'] += 1
        if pc == 139: count['exit'] += 1
        if pc == 146: count['to_init'] += 1
        if pc == 151: count['orphan'] += 1
        if pc == 175: count['init_exit'] += 1
        if pc == 56: count['adopt'] += 1
        if pc in (168, 192, 251): count['unlink_mid'] += 1
        if pc == 237: count['reap_mid'] += 1
        if pc == 278:
            T = chain(g, g.get(('all', 0), 0), 'nall')
            have = [p for p in T if g.get(('pid', p), 0) == l.get('want', 0)]
            q = l.get('q', 0)
            assert (have == [q]) if q != 0 else (have == []), f'find({l.get("want", 0)}) = {q}, table has {have}'
            count['find_hit' if q != 0 else 'find_miss'] += 1
        was_body = body(pc)
        step(g, c, v)
        # the invariant
        hs = [j for j in range(n) if holds(cpus[j])]
        assert len(hs) <= 1, f'two CPUs hold proc_lock: {hs}'
        own = g.get(('owner', 1), 0)
        assert own == (hs[0] + 1 if hs else 0), f'owner word {own}, holders {hs}'
        for x in cpus: assert x['pc'] not in DEAD, f'bad path at {x["pc"]}'
        views = [view(x) for x in cpus]
        if not any(body(x['pc']) for x in cpus):
            T = stable(g, views)
            count['stable'] += 1
            depth = lambda p: 0 if g.get(('par', p), 0) == 0 else 1 + depth(g[('par', p)])
            if any(depth(p) >= 2 for p in T): count['forest3'] += 1
        elif body(c['pc']) and not was_body:
            # just entered: the run to the release, alone
            T = chain(g, g.get(('all', 0), 0), 'nall')
            g2, c2, m = dict(g), copy.deepcopy(c), 0
            while body(c2['pc']):
                step(g2, c2, rng.randrange(6)); m += 1
                assert m <= section_max(len(T)), f'section of {m} steps over a table of {len(T)}'
                assert c2['pc'] not in DEAD
            assert c2['pc'] in RELEASE
            views[k] = view(c2)
            stable(g2, views)
            worst = max(worst, m)
    return count, worst

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
    total, worst = {}, 0
    for seed in range(runs):
        n = 1 + seed % 8
        count, w = run(seed, n, steps)
        worst = max(worst, w)
        for a, b in count.items(): total[a] = total.get(a, 0) + b
    print('events:', ' '.join(f'{a}={b}' for a, b in total.items()))
    print('section: longest run', worst, 'steps (bound', section_max(NPROC), 'on a full table)')
    zero = [a for a, b in total.items() if b == 0]
    assert not zero, f'never happened: {zero}'
    print('ok')

if __name__ == '__main__':
    main()
