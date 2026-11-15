# Copyright 2026 Pebblebed Management Company, LLC.
# The slot arena's invariant on executions (HACKING.md, traps: check an
# invariant on executions before proving it). The program is read from
# vm/slot_arena.lean's prog_eq literal, the instance's base, size and
# count put in for A.base, A.size and A.count, and run by
# model/Sem.lean's semantics, transliterated: slots given by the fill
# and freed, slots taken by slot_arena_alloc, their addresses made and
# the slots freed, across CPUs, one CPU now and then stalled for
# hundreds of steps.
#
# After every step:
#   the lock: no two CPUs in a section;
#   CpuOK: each CPU's facts by pc;
#   the bad path (28, 30, 69, 71) is never reached;
#   an address made is base + (slot - 1) * size;
#   Stable, when no CPU is inside a section's body: the free slots are
#       a chain from the head with no repeats, each a slot of the
#       arena that was given; sa_in is 1 for a slot on the list and 0
#       for every other slot of the arena; a slot in a hand was given,
#       is in the arena, is not on the list and is in no other hand;
#       a slot given and not on the list is in a hand.
# At every entry to a section's body: the CPU run alone reaches its
#   release within BODY_MAX = 9 steps (SLOTARENA_MAX = 10 with the
#   release) and Stable holds there.
# The events the theorems are about are counted and a run fails if one
# never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 vm/slot_arena_sim.py [runs] [steps]
import copy, os, re, random, sys

# SLOT_ARENA_SRC names another copy of the program's text: a mutant, to
# see that the checks bite.
SRC = os.environ.get('SLOT_ARENA_SRC') or os.path.join(
    os.path.dirname(os.path.abspath(__file__)), 'slot_arena.lean')
BODY_MAX = 9           # a body to its release; SLOTARENA_MAX is one more
INST = {'A.base': 0, 'A.size': 0, 'A.count': 0}

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|A\.[a-z]+|[A-Za-z_.&][A-Za-z_.0-9&]*|\d+', s)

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
    if t in INST:
        return ('inst', t), i + 1
    return (t,), i + 1

def load_prog():
    text = open(SRC).read()
    a = text.index('theorem prog_eq (A : Arena) : prog A =')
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
assert len(PROG) == 76

def val(x):
    return INST[x[1]] if isinstance(x, tuple) and x[0] == 'inst' else x

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    if h == '.mod': return ev(c, e[1]) % ev(c, e[2]) if ev(c, e[2]) else ev(c, e[1])
    if h == '.cpu': return c['id']
    if h == '.sym': return val(e[2])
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
    elif op == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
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

# Roles by pc and the view (slot_arena_inv.lean).
def in_crit(pc): return 20 <= pc <= 31 or 42 <= pc <= 48 or 61 <= pc <= 72
def crit_body(pc): return 20 <= pc <= 30 or 42 <= pc <= 47 or 61 <= pc <= 71
def rel_pc(pc): return pc in (31, 48, 72)
BAD = (28, 30, 69, 71)

def hold(c):
    l = c['l']; pc = c['pc']
    if (pc == 8 and l.get('ub', 0) == 0) or pc == 9: return l.get('u', 0)
    if 10 <= pc <= 30 or 48 <= pc <= 71: return l.get('i', 0)
    return 0

def cpu_ok(c):
    l = c['l']; pc = c['pc']; L = lambda x: l.get(x, 0); N = INST['A.count']
    assert pc <= 75
    assert pc not in BAD, ('the bad path', pc)
    if 4 <= pc <= 9: assert L('i') == 0
    if pc == 6: assert L('u') < N
    if 7 <= pc <= 9: assert 1 <= L('u') <= N
    if 13 <= pc <= 19 or 51 <= pc <= 60: assert L('i') != 0
    if 53 <= pc <= 60:
        assert L('va') == INST['A.base'] + (L('i') - 1) * INST['A.size'], 'an address off its slot'

def chain(g, h):
    out = []
    while h != 0:
        assert h not in out, 'the list loops'
        out.append(h); h = g.get(('sa_next', h), 0)
    return out

def stable(g, V):
    N = INST['A.count']
    L = chain(g, g.get(('sa_head', 0), 0))
    for i in L:
        assert 1 <= i <= N, 'a listed slot outside the arena'
        assert g.get(('given', i), 0) == 1, 'a listed slot never given'
    for i in range(1, N + 1):
        assert g.get(('sa_in', i), 0) == (1 if i in L else 0), ('sa_in wrong', i)
    held = [v for v in V if v != 0]
    for i in held:
        assert 1 <= i <= N, 'a held slot outside the arena'
        assert g.get(('given', i), 0) == 1, 'a held slot never given'
        assert i not in L, 'a slot out is on the list'
    assert len(set(held)) == len(held), 'a slot in two hands'
    for i in range(1, N + 1):
        if g.get(('given', i), 0) == 1 and i not in L:
            assert i in held, ('a slot given, out and in no hand', i)
    return L

def run(seed, ncpu, steps, evc_):
    rnd = random.Random(seed)
    INST['A.count'] = rnd.choice([0, 1, 2, 3, 5, 40])
    INST['A.base'] = rnd.choice([0, 0xffff808000000000, 4096])
    INST['A.size'] = rnd.choice([1, 4096, 5 * 4096])
    N = INST['A.count']
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(ncpu)]
    stalled, until = None, 0
    for n in range(steps):
        if stalled is not None and n >= until: stalled = None
        if stalled is None and rnd.random() < 0.002:
            stalled, until = rnd.randrange(ncpu), n + rnd.randrange(50, 600)
        k = rnd.randrange(ncpu)
        if k == stalled: continue
        c = cpus[k]; pc = c['pc']
        v = rnd.randrange(1 << 20)
        if pc == 1: v = rnd.choice([0, 1, 1, 1])
        elif pc == 4: v = rnd.randrange(max(N, 1))
        was_body = crit_body(pc)
        step(g, c, v)
        npc = c['pc']
        if pc == 7 and c['l']['ub'] == 0: evc_['given'] += 1
        if pc == 7 and c['l']['ub'] != 0: evc_['regiven'] += 1
        if pc == 46: evc_['pop'] += 1
        if pc == 43 and npc == 48: evc_['empty'] += 1
        if pc == 26: evc_['fill'] += 1
        if pc == 67: evc_['free'] += 1
        if pc == 52: evc_['va'] += 1
        if pc in (16, 38, 57) and npc == pc + 1: evc_['contended'] += 1
        assert sum(1 for x in cpus if in_crit(x['pc'])) <= 1, 'two CPUs in a section'
        for x in cpus: cpu_ok(x)
        V = [hold(x) for x in cpus]
        if N > 0: evc_['maxout'] = max(evc_['maxout'], sum(1 for x in V if x != 0))
        if not any(crit_body(x['pc']) for x in cpus):
            stable(g, V)
        if crit_body(npc) and not was_body:
            g2 = copy.deepcopy(g); c2 = copy.deepcopy(c); m = 0
            while not rel_pc(c2['pc']):
                assert crit_body(c2['pc']), ('run left the body', c2['pc'])
                assert PROG[c2['pc']][0] in ('.assign', '.load', '.store', '.br', '.jmp'), c2['pc']
                step(g2, c2, 0); m += 1
                assert m <= BODY_MAX, 'section too long'
            evc_['maxrun'] = max(evc_['maxrun'], m)
            V2 = list(V); V2[k] = hold(c2)
            stable(g2, V2)

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
    names = ['given', 'regiven', 'pop', 'empty', 'fill', 'free', 'va', 'contended', 'maxrun',
             'maxout']
    evc_ = {x: 0 for x in names}
    for seed in range(runs):
        run(seed, 2 + seed % 4, steps, evc_)
    print(evc_)
    for x in names:
        assert evc_[x] > 0, ('never happened', x)
    print('slot_arena_sim: %d runs of %d steps, the invariant held' % (runs, steps))

main()
