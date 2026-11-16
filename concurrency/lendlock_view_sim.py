# Copyright 2026 Pebblebed Management Company, LLC.
# concurrency/lendlock.lean's queue as a run of concurrency/
# turnstile2.lean's program, on executions (concurrency/
# lendlock_view.lean, lendlock_view_step.lean; PLAN.md, "G8b").
# Imported by concurrency/lendlock_sim.py under `view`: beside each
# run of the listing it keeps a state of turnstile2.lean's program
# with two agents to a CPU (agent k the thread, agent n + k the one
# that makes the walk's moves), steps the agents as `plan` says at
# each step of the listing (the Lean's cases and tables, by hand
# here), and checks the relation after every step (`check_rel`:
# lendlock_view.lean's `MemRel` and `CpuRel`, the tracked locals as
# `LOC`). A choice the plan makes for an agent out of the choice's
# bound, an agent not where the plan expects it, or a word that
# differs fails the run (`V:`). The relation was run here before
# lendlock_view_step.lean proved it: `40 n=4 view` and `40 n=4 deep
# view` pass (2026-11-16).
import os, re

HERE = os.path.dirname(os.path.abspath(__file__))
NPRIO, NLOCKS = 4, 3
T2_NCHAIN = 4

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        head = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        return (head,) + tuple(args), i + 1
    if t.startswith('"'): return t[1:-1], i + 1
    if t.isdigit(): return int(t), i + 1
    return (t,), i + 1

def load_t2():
    text = open(os.path.join(HERE, 'turnstile2.lean')).read()
    text = text[text.index('theorem prog_eq'):text.index('/-! ## The table of pcs')]
    prog = []
    for line in text.splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = tokenize(m.group(1)); head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((head,) + tuple(args))
    assert len(prog) == 126
    return prog

P2 = load_t2()

class Bad(Exception): pass

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.mod': return ev(c, e[1]) % ev(c, e[2])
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

def ref(c, r): return (r[1], ev(c, r[2]))

def exec2(g, c, v):
    """One instruction of turnstile2.lean's program (model/Sem.lean)."""
    ins = P2[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

# ---- the plan: what the agents do at a step of lendlock from p to q ----
# ('a' | 'm', [v, ...]): that agent takes len steps with those values.
ONE_A = {}    # p -> expected turnstile2 pc of agent a (one step, value 0)
for p, t in ([(0, 0), (1, 1), (2, 2), (24, 8), (25, 9), (26, 10), (27, 11), (28, 12), (29, 13),
              (33, 123), (34, 124), (35, 125), (37, 16), (38, 17)] +
             [(63 + i, 20 + i) for i in range(18)] +
             [(216, 38), (217, 39), (218, 40), (219, 41), (220, 42), (221, 43), (222, 44), (223, 45),
              (242, 8), (243, 9), (244, 10), (245, 11), (246, 12), (247, 13)] +
             [(259, 49), (260, 50), (261, 51), (262, 52)] +
             [(263 + i, 54 + i) for i in range(38)] +
             [(335, 92), (336, 93), (343, 123)]):
    ONE_A[p] = t
ONE_M = {}
for p, t in ([(170, 8), (171, 9), (172, 10), (173, 11), (174, 12), (175, 13), (179, 123), (180, 124),
              (181, 125), (186, 123), (187, 124), (188, 125), (189, 98), (190, 99), (191, 100),
              (192, 101)] + [(194 + i, 103 + i) for i in range(19)] +
             [(89, 122), (90, 123), (91, 124), (92, 125), (161, 122), (162, 123), (163, 124), (164, 125)]):
    ONE_M[p] = t

def plan(p, q, c):
    """c: the lendlock CPU after the step."""
    L = lambda x: c['l'].get(x, 0)
    out = []
    if p in ONE_A: out.append(('a', [0], ONE_A[p]))
    if p in ONE_M: out.append(('m', [0], ONE_M[p]))
    if p == 3: out.append(('m', [0, 0, 0], 0))
    if p in (23, 241): out.append(('a', [0, L('l') - 1, 0, 0, 0], 3))
    if p == 32 and q == 33: out.append(('a', [2, 0, 0, 0, 0, 0, 0], 14))
    if p == 32 and q == 37: out.append(('a', [0, 0], 14))
    if p == 62: out.append(('a', [0, L('p')], 18))
    if p == 224: out.append(('a', [0, 0, 0], 46))
    if p == 344: out.append(('a', [0, 0], 124))
    if p == 248: out.append(('a', [1, 0, 0], 14))
    if p == 169: out.append(('m', [0, L('l2') - 1, 0, 0, 0], 3))
    if (p == 178 and q == 179) or (p == 184 and q == 186): out.append(('m', [2, 0, 0, 0, 0, 0, 0], 14))
    if p == 184 and q == 185: out.append(('m', [2, 0, 0, L('p'), L('o'), 0, 0], 14))
    return out

def hopOld(p): return p == 214 or 82 <= p <= 90 or 95 <= p <= 162

def phiA(p):
    if p <= 2: return p
    if p in ONE_A: return ONE_A[p]
    if 30 <= p <= 32 or p == 248: return 14
    if 39 <= p <= 62: return 18
    if 81 <= p <= 215: return 38
    if p == 224: return 46
    if p == 344: return 124
    if 249 <= p <= 258: return 49
    if 301 <= p <= 334: return 92
    if 337 <= p <= 342: return 123
    return 3

def phiM(p, c):
    L = lambda x: c['l'].get(x, 0)
    if p <= 3: return 0
    if hopOld(p) and L('x') != L('l'): return 123 if p in (90, 162) else 122
    if p in (213,): return 122
    if p in ONE_M and p not in (89, 90, 91, 92, 161, 162, 163, 164): return ONE_M[p]
    if p in (91, 163): return 124
    if p in (92, 164): return 125
    if 176 <= p <= 178 or p in (183, 184): return 14
    if p == 185: return 98
    return 3

LISTW = ('head', 'tail', 'tnext', 'tprev', 'tpri', 'cnt', 'lts', 'sobj', 'on')
def mask(x): return 1 if x == 2 else x

# locals related: (agent, name2, name1, range of lendlock pc)
def rng(*iv): return lambda p: any(a <= p <= b for a, b in iv)
LOC = [
    ('a', 'l', 'l', lambda p: phiA(p) != 3 and p > 2),
    ('a', 'tk', 'tk', rng((25, 29), (243, 247))),
    ('a', 'sv', 'sv', lambda p: p in (26, 29, 244, 247)),
    ('a', 'self', 'self', rng((38, 80), (216, 224))),
    ('a', 'p', 'p', rng((63, 80))),
    ('a', 'ts', 'tq', rng((64, 80), (260, 300))),
    ('a', 'tl', 'tl', rng((71, 76))),
    ('a', 'c', 'c', rng((79, 79), (281, 282))),
    ('a', 'q', 'q', rng((264, 299))),
    ('a', 't', 't', rng((265, 335))),
    ('a', 'n', 'n', rng((270, 278))),
    ('a', 'pv', 'pv', rng((271, 278))),
    ('a', 'm', 'm', rng((288, 288), (296, 296))),
    ('a', 'w', 'wk', rng((290, 298))),
    ('m', 'l', 'l2', rng((170, 179), (183, 186), (189, 213))),
    ('m', 'tk', 'tk', rng((171, 175))),
    ('m', 'sv', 'sv', lambda p: p in (172, 175)),
    ('m', 'p', 'p', rng((185, 185), (189, 212))),
    ('m', 't', 'o', rng((185, 185), (189, 212))),
    ('m', 'ts', 'tq', rng((190, 212))),
    ('m', 'q', 'q', rng((191, 203))),
    ('m', 'n', 'n', rng((195, 203))),
    ('m', 'pv', 'pv', rng((196, 203))),
    ('m', 'tl', 'tl', rng((206, 210))),
]

def check_rel(s, s2, n):
    g, g2 = s['g'], s2['g']
    keys = set(g) | set(g2)
    for (w, i) in keys:
        if w in LISTW and g.get((w, i), 0) != g2.get((w, i), 0): raise Bad(f'word {w}[{i}]: {g.get((w, i), 0)} vs {g2.get((w, i), 0)}')
        if w == 'ts' and i <= n and g.get((w, i), 0) != g2.get((w, i), 0): raise Bad(f'ts[{i}]')
        if w == 'state' and i <= n and mask(g.get((w, i), 0)) != g2.get((w, i), 0): raise Bad(f'state[{i}]: {g.get((w, i), 0)} vs {g2.get((w, i), 0)}')
        if w == 'current' and i < n and g.get((w, i), 0) != g2.get((w, i), 0): raise Bad('current')
    for l in range(1, NLOCKS + 1):
        for w in ('lk_owner', 'lk_next'):
            if g.get((w, l), 0) != g2.get((w, l % T2_NCHAIN + 1), 0): raise Bad(f'{w}[{l}]')
    for k in range(n):
        c = s['cpu'][k]; a = s2['cpu'][k]; m = s2['cpu'][n + k]; p = c['pc']
        if a['pc'] != phiA(p): raise Bad(f'cpu {k} at {p}: agent at {a["pc"]}, phi {phiA(p)}')
        if m['pc'] != phiM(p, c): raise Bad(f'cpu {k} at {p}: second agent at {m["pc"]}, phi {phiM(p, c)}')
        for (ag, x2, x1, R) in LOC:
            if R(p):
                u = (a if ag == 'a' else m)['l'].get(x2, 0); w = c['l'].get(x1, 0)
                if u != w: raise Bad(f'cpu {k} at {p}: {ag}.{x2} = {u}, {x1} = {w}')
        if 220 <= p <= 223 and mask(c['l'].get('st2', 0)) != a['l'].get('st2', 0): raise Bad('st2')
        if phiA(p) >= 8 and a['l'].get('b', 0) != c['l'].get('l', 0) % T2_NCHAIN + 1: raise Bad(f'cpu {k} at {p}: a.b')
        if phiM(p, c) >= 8:
            want = c['l'].get('x', 0) if (hopOld(p) and c['l'].get('x', 0) != c['l'].get('l', 0)) else c['l'].get('l2', 0)
            if p in (91, 92, 163, 164): continue
            if m['l'].get('b', 0) != want % T2_NCHAIN + 1: raise Bad(f'cpu {k} at {p}: m.b = {m["l"].get("b", 0)}, want chain {want}')

def new_view(n):
    return {'g': {}, 'cpu': [{'id': k, 'pc': 0, 'l': {}} for k in range(2 * n)]}

def step_view(s, s2, n, k, p, stats):
    """After CPU `k` of the listing stepped from `p`: the agents' steps,
    then the relation."""
    c = s['cpu'][k]; q = c['pc']
    for (ag, vs, at) in plan(p, q, c):
        d = s2['cpu'][k if ag == 'a' else n + k]
        if d['pc'] != at: raise Bad(f'V: {p}->{q}: agent {ag} at {d["pc"]}, expected {at}')
        for v2 in vs:
            if P2[d['pc']][0] == '.choose' and not v2 < ev(d, P2[d['pc']][2]):
                raise Bad(f'V: {p}->{q}: choice {P2[d["pc"]]} given {v2}')
            exec2(s2['g'], d, v2); stats['agent'] += 1
    if p == 184 and q == 185: stats['moves'] += 1
    try: check_rel(s, s2, n)
    except Bad as e: raise Bad('V: ' + str(e))
