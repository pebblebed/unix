# Copyright 2026 Pebblebed Management Company, LLC.
# The first invariant of concurrency/gatelock2.lean's listing as data
# (concurrency/gatelock2_inv.lean; Linear PEB-1144; HACKING.md, "Slow
# step theorems": the clauses carried), and the gate layer's clauses
# for executions (`GATE`, `check_gate`: concurrency/gatelock2_gate.lean's
# `GateCpu` and `GInv`, kept by hand beside the Lean).
# concurrency/lendlock2_regen.py for the listing it was ported from.
#
# Two uses.
#
# 1. From the repository root, `python3 concurrency/gatelock2_regen.py`
#    reads the clauses of `CpuOK` out of gatelock2_inv.lean's text and
#    the listing out of gatelock2.lean's, and writes
#    concurrency/gatelock2_data.lean: each clause a `Cl` of
#    model/Clause.lean (its range a test of the pc, the locals and
#    the words its fact reads, the proof that it reads no more), the
#    structure tied to the list both ways, the roles as formulas
#    (`Holds`, and new: `inUse` and `retP`), and for every step the
#    table does not take (`neutral`, below) the kernel's check of
#    which clauses it carries, the others excepted by index. Lean
#    proves each datum is the definition it was read from, so this
#    script is trusted for nothing: a clause misread does not
#    compile. `check` as an argument writes nothing and fails if the
#    file on disk is not what would be written.
#
# 2. concurrency/gatelock2_sim.py with `inv` imports this module and
#    runs every clause, by its name here, after every step of its
#    runs (`check_inv`): the per-CPU clauses by `PY`, a Python
#    reading of each fact kept beside the Lean one, the chain locks'
#    clauses and the references' (`Life`); and the gate layer's by
#    `check_gate`. A clause is run there before it is proved.
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
INV = os.path.join(HERE, 'gatelock2_inv.lean')
SRC = os.path.join(HERE, 'gatelock2.lean')
OUT = os.path.join(HERE, 'gatelock2_data.lean')
NLOCKS = 3
NPRIO = 4
NCLASS = 3

# ---- the listing ----------------------------------------------------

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

def load_prog():
    text = open(SRC).read()
    text = text[text.index('theorem prog_eq'):text.index('theorem prog_storeKinds')]
    prog = []
    for line in text.splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = tokenize(m.group(1)); head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((head,) + tuple(args))
    return prog

def idef(ins):
    return ins[1] if ins[0] in ('.assign', '.load', '.fetchAdd', '.cas', '.xchg', '.choose') else None

def iwref(ins):
    if ins[0] == '.store': return ins[1][1]
    if ins[0] in ('.fetchAdd', '.cas', '.xchg'): return ins[2][1]
    return None

def succs(pc, ins):
    if ins[0] == '.br': return [pc + 1, ins[2]]
    if ins[0] == '.jmp': return [ins[1]]
    return [pc + 1]

# ---- the clauses, read from gatelock2_inv.lean -----------------------

def split_arrow(t):
    """The text before and after the first `→` outside parentheses."""
    d = 0
    for i, ch in enumerate(t):
        if ch == '(': d += 1
        elif ch == ')': d -= 1
        elif ch == '→' and d == 0: return t[:i].strip(), t[i + 1:].strip()
    return None, t

def py_range(r):
    """A range of the pc, Lean's text, as a Python function."""
    e = r.replace('c.pc', 'p').replace('∧', ' and ').replace('∨', ' or ').replace('≤', '<=')
    e = re.sub(r'(?<![<>=!])=(?!=)', '==', e)
    return eval('lambda p: ' + e)

def load_clauses():
    text = open(INV).read()
    text = text[text.index('structure CpuOK'):text.index('/-- The chain locks')]
    text = re.sub(r'/--.*?-/', '', text, flags=re.S)
    body = text.split('where', 1)[1]
    fields = re.split(r'\n  (?=\w+ : )', '\n' + body.rstrip())
    out = []
    for f in fields:
        f = ' '.join(f.split())
        if not f: continue
        name, t = f.split(' : ', 1)
        rng, fact = split_arrow(t)
        if rng is None or not re.fullmatch(r'[\sc.p0-9≤∧∨=()]+', rng):
            rng, fact = None, t
        rd = sorted(set(re.findall(r'c\.l "(\w+)"', fact)))
        rw = sorted(set(re.findall(r'g "(\w+)"', fact)))
        out.append({'name': name, 'range': rng, 'fact': fact, 'rd': rd, 'rw': rw,
                    'R': py_range(rng) if rng else (lambda p: True)})
    return out

# ---- the facts again, for executions --------------------------------
# g(w, i) is the word, c the CPU's locals (c('x')), me its thread.

def _all(f): return all(f(y) for y in range(0, NLOCKS + 2))

def _onstk(g, c, y):
    t = c('top')
    return t != 0 and g('cls', y) <= g('cls', t) and (g('cls', y) != g('cls', t) or y == t)

def _under(g, me, y, skip):
    """Under `y` lies the next lock `me` owns, of a lower class."""
    b = g('below', y)
    return (b <= NLOCKS and (b == 0 or (g('owner', b) == me and g('cls', b) < g('cls', y)))
            and _all(lambda z: not (g('owner', z) == me and z != skip and g('cls', z) < g('cls', y))
                     or (b != 0 and g('cls', z) <= g('cls', b) and (g('cls', z) != g('cls', b) or z == b))))

PY = {
    'dead':     lambda g, c, me: False,
    'cur':      lambda g, c, me: g('current', me - 1) == me,
    'meId':     lambda g, c, me: c('me') == me - 1,
    'selfId':   lambda g, c, me: c('self') == me,
    'lChosen':  lambda g, c, me: c('l') < NLOCKS,
    'lRange':   lambda g, c, me: 1 <= c('l') <= NLOCKS,
    'kcL':      lambda g, c, me: c('kc') == g('cls', c('l')),
    'ncK':      lambda g, c, me: c('nc') == g('cls', c('l')) + 1,
    'lAbove':   lambda g, c, me: c('tc') < c('nc'),
    'topB':     lambda g, c, me: c('top') <= NLOCKS,
    'tcK':      lambda g, c, me: c('tc') == (0 if c('top') == 0 else g('cls', c('top')) + 1),
    'topL':     lambda g, c, me: c('top') == c('l'),
    'topOwned': lambda g, c, me: c('top') == 0 or g('owner', c('top')) == me,
    'topPos':   lambda g, c, me: c('top') != 0,
    'wonA':     lambda g, c, me: g('owner', c('l')) == me,
    'wonB':     lambda g, c, me: c('old') != 0 or g('owner', c('l')) == me,
    'pushed':   lambda g, c, me: g('below', c('l')) == c('top'),
    'gave':     lambda g, c, me: g('owner', c('l')) != me,
    'relL':     lambda g, c, me: c('l') == c('top') and c('l') != 0,
    'ownsA':    lambda g, c, me: _all(lambda y: g('owner', y) != me or _onstk(g, c, y)),
    'ownsB':    lambda g, c, me: _all(lambda y: g('owner', y) != me or y == c('l') or _onstk(g, c, y)),
    'ownsC':    lambda g, c, me: c('old') == 0 or _all(lambda y: g('owner', y) != me or _onstk(g, c, y)),
    'stackA':   lambda g, c, me: _all(lambda y: g('owner', y) != me or _under(g, me, y, None)),
    'stackB':   lambda g, c, me: _all(lambda y: g('owner', y) != me or y == c('l')
                                      or _under(g, me, y, c('l'))),
    'nbOK':     lambda g, c, me: (c('nb') <= NLOCKS
                                  and (c('nb') == 0 or (g('owner', c('nb')) == me
                                                        and g('cls', c('nb')) < g('cls', c('l'))))
                                  and _all(lambda z: not (g('owner', z) == me and g('cls', z) < g('cls', c('l')))
                                           or (c('nb') != 0 and g('cls', z) <= g('cls', c('nb'))
                                               and (g('cls', z) != g('cls', c('nb')) or z == c('nb'))))),
    'nbOwn':    lambda g, c, me: (c('nb') <= NLOCKS
                                  and (c('nb') == 0 or g('owner', c('nb')) == me)
                                  and _all(lambda z: g('owner', z) != me
                                           or (c('nb') != 0 and g('cls', z) <= g('cls', c('nb'))
                                               and (g('cls', z) != g('cls', c('nb')) or z == c('nb'))))),
    'nbTop':    lambda g, c, me: c('top') == c('nb'),
    'nbZero':   lambda g, c, me: c('nb') == 0,
    'nbPos':    lambda g, c, me: c('nb') != 0,
    'kcNb':     lambda g, c, me: c('kc') == g('cls', c('nb')),
    'chB':      lambda g, c, me: c('b') == c('oc'),
    'ocK':      lambda g, c, me: c('oc') == g('cls', c('l')) + 1,
    'chOwn':    lambda g, c, me: c('ch') == c('oc'),
    'mcOc':     lambda g, c, me: c('mc') == c('oc'),
    'scAbove':  lambda g, c, me: c('oc') < c('sc') <= NCLASS,
    'chAbove':  lambda g, c, me: c('ch') == 0 or c('oc') < c('ch') <= NCLASS,
    'chPos':    lambda g, c, me: c('ch') != 0,
    'chNz':     lambda g, c, me: c('ch') != 0,
    'flagOuter': lambda g, c, me: g('waiters', c('l')) == 1,
    'pChosen':  lambda g, c, me: c('p') < NPRIO,
    'baseB':    lambda g, c, me: g('base', me) < NPRIO,
    'bB':       lambda g, c, me: c('b') < NPRIO,
    'qB':       lambda g, c, me: c('q') < c('b'),
    'rB':       lambda g, c, me: c('r') < NPRIO,
    'pB':       lambda g, c, me: c('p') < NPRIO,
    'qP':       lambda g, c, me: c('q') < c('p'),
    'onB':      lambda g, c, me: all(g('on', t) <= NLOCKS for t in range(0, 10)),
    'l2B':      lambda g, c, me: c('l2') <= NLOCKS,
    'l2Pos':    lambda g, c, me: c('l2') != 0,
    'xB':       lambda g, c, me: 1 <= c('x') <= NLOCKS,
    'selfOff':  lambda g, c, me: c('self') == me,
    'csId':     lambda g, c, me: c('cs') == me,
    'rlChosen': lambda g, c, me: c('rl') < NLOCKS,
    'rlRange':  lambda g, c, me: 1 <= c('rl') <= NLOCKS,
    'rpPuts':   lambda g, c, me: c('rp') <= g('puts', c('rl')),
    'retA':     lambda g, c, me: c('rg') != c('rp') or (g('gets', c('rl')) % 2 == 1
                                                         and c('rp') == g('puts', c('rl'))),
    'retB':     lambda g, c, me: g('gets', c('rl')) % 2 == 1 and c('rp') == g('puts', c('rl')),
    'hvB':      lambda g, c, me: c('hv') < NCLASS,
    'retC':     lambda g, c, me: g('cls', c('rl')) < NCLASS,
    'tchK':     lambda g, c, me: g('tchain', me) == g('cls', c('l')) + 1,
    'e0le':     lambda g, c, me: c('e0') <= g('ep', c('o')),
    'chSc':     lambda g, c, me: c('ch') == 0 or c('ch') == c('sc'),
}

# ---- the roles (gatelock2_inv.lean's, by hand; `roles_text` checks) -

outerP = lambda p: 47 <= p <= 50 or 54 <= p <= 245
relP = lambda p: 295 <= p <= 555
hopNewP = lambda p: (202 <= p <= 205 or 209 <= p <= 212 or 215 <= p <= 239
                     or 421 <= p <= 424 or 428 <= p <= 431 or 434 <= p <= 458)
hopOldP = lambda p: (p == 240 or 101 <= p <= 108 or 113 <= p <= 179
                     or p == 459 or 320 <= p <= 327 or 332 <= p <= 398)
waitP = lambda p: 42 <= p <= 46 or 197 <= p <= 201 or 290 <= p <= 294 or 416 <= p <= 420
freshP = lambda p: p in (43, 46, 198, 201, 291, 294, 417, 420)
hopP = lambda p: 185 <= p <= 214 or 404 <= p <= 433
ROLES = {'outerP': outerP, 'relP': relP, 'hopNewP': hopNewP, 'hopOldP': hopOldP,
         'waitP': waitP, 'freshP': freshP, 'hopP': hopP}

def roles_text():
    """The ranges above are the abbreviations of gatelock2_inv.lean."""
    text = open(INV).read()
    for name, f in ROLES.items():
        m = re.search(r'abbrev ' + name + r' \(p : Nat\) : Prop :=\s*(.*?)\n\n', text, re.S)
        assert m, name
        h = py_range(' '.join(m.group(1).split()).replace('p', 'c.pc'))
        for p in range(600): assert bool(h(p)) == bool(f(p)), (name, p)

def holds(c):
    """The chains CPU `c` (a simulator's record) holds."""
    p, l = c['pc'], c['l']
    out = set()
    if outerP(p) or relP(p): out.add(l.get('oc', 0))
    if hopNewP(p): out.add(l.get('ch', 0))
    if hopOldP(p) and l.get('ch', 0) != 0: out.add(l.get('ch', 0))
    return out

# `inUse` and `retP` (gatelock2_inv.lean's, by hand; the formulas the
# Lean below states are proved to be them).
def in_use(c):
    p, l = c['pc'], c['l']
    return ((p == 11 and l.get('u', 0) % 2 == 0) or 12 <= p <= 254
            or (p == 255 and l.get('old', 0) != 0) or p in (257, 258)
            or p == 263 or 272 <= p <= 557)

def ret_p(c):
    p, l = c['pc'], c['l']
    return (p == 588 and l.get('rg', 0) == l.get('rp', 0)) or 589 <= p <= 595

# The two as formulas (model/Clause.lean's `Fm`): ('pc', test),
# ('loc', the locals read), ('and', a, b), ('or', a, b).
USE_F = ('or', ('and', ('pc', lambda p: p == 11), ('loc', ['u'])),
         ('or', ('pc', lambda p: 12 <= p <= 254),
          ('or', ('and', ('pc', lambda p: p == 255), ('loc', ['old'])),
           ('pc', lambda p: p in (257, 258) or p == 263 or 272 <= p <= 557))))
RET_F = ('or', ('and', ('pc', lambda p: p == 588), ('loc', ['rg', 'rp'])),
         ('pc', lambda p: 589 <= p <= 595))

def f_may(f, q):
    if f[0] == 'pc': return bool(f[1](q))
    if f[0] == 'loc': return True
    if f[0] == 'and': return f_may(f[1], q) and f_may(f[2], q)
    return f_may(f[1], q) or f_may(f[2], q)

def f_must(f, p):
    if f[0] == 'pc': return bool(f[1](p))
    if f[0] == 'loc': return False
    if f[0] == 'and': return f_must(f[1], p) and f_must(f[2], p)
    return f_must(f[1], p) or f_must(f[2], p)

def f_core(f, p, q, x):
    if f[0] == 'pc': return False
    if f[0] == 'loc': return x not in f[1]
    part = lambda a: (not f_may(a, q)) or f_must(a, p) or f_core(a, p, q, x)
    return part(f[1]) and part(f[2])

def f_imp(f, p, q, x): return (not f_may(f, q)) or f_must(f, p) or f_core(f, p, q, x)

def life_ok(p, q, x):
    """The Python reading of `lifeOK`, below: the step leaves what its
    CPU holds a reference on, and gains it no retirement."""
    use = f_imp(USE_F, p, q, x) and f_imp(USE_F, q, p, x) and ((not f_may(USE_F, q)) or x != 'l')
    ret = f_imp(RET_F, p, q, x) and ((not f_may(RET_F, q)) or x != 'rl')
    return use and ret

# ---- the gate layer (concurrency/gatelock2_gate.lean's `GateCpu`) ----

def _gate(g, c, me): return g('gate', c('l')) == me and g('owner', c('l')) == 0

GATE = [
    ('goZ',   lambda p: p in (22, 23) or 26 <= p <= 51 or 54 <= p <= 252,
              lambda g, c, me: c('go') == 0),
    ('gateW', lambda p: p in (23, 49),
              lambda g, c, me: not (c('gt') == 0 or c('gt') == me) or _gate(g, c, me)),
    ('gateG', lambda p: p in (21, 253), lambda g, c, me: c('go') == 0 or _gate(g, c, me)),
    ('gateH', lambda p: p in (24, 25, 254, 309) or 50 <= p <= 53, _gate),
    ('oldZ',  lambda p: p == 255, lambda g, c, me: c('old') == 0),
    ('never', lambda p: p in (257, 258), lambda g, c, me: False),
    ('gateR', lambda p: 272 <= p <= 275, _gate),
    ('hgZ',   lambda p: 277 <= p <= 281 or 307 <= p <= 309, lambda g, c, me: c('hg') == 0),
    ('gateS', lambda p: 282 <= p <= 306 or 310 <= p <= 465 or 468 <= p <= 543 or p == 545,
              lambda g, c, me: c('hg') == 0 or _gate(g, c, me)),
    ('hgP',   lambda p: p == 465 or 541 <= p <= 543 or p == 545,
              lambda g, c, me: c('hg') != 0),
    ('gateT', lambda p: p == 308, lambda g, c, me: c('gt') != 0 or _gate(g, c, me)),
    ('hgK',   lambda p: 461 <= p <= 547, lambda g, c, me: c('hg') != 0),
]

def check_gate(s, n):
    gd = s['g']; g = lambda w, i: gd.get((w, i), 0)
    for y in range(0, NLOCKS + 2):
        if g('owner', y) != 0 and g('gate', y) != g('owner', y): return f'Gate.gz (lock {y})'
    for k in range(n):
        c = s['cpu'][k]; loc = c['l']; cl = lambda x: loc.get(x, 0)
        for name, R, F in GATE:
            if R(c['pc']) and not F(g, cl, k + 1): return f'Gate.{name} (cpu {k}, pc {c["pc"]})'
    return None

def wch(c): return c['l'].get('ch' if hopP(c['pc']) else 'b', 0)

def check_inv(s, n, CL, stats=None):
    """Every clause of the invariant, of a simulator's state; the name
    of the first that fails, or None."""
    gd = s['g']; g = lambda w, i: gd.get((w, i), 0)
    for k in range(n):
        c = s['cpu'][k]; loc = c['l']; cl = lambda x: loc.get(x, 0)
        if c['id'] != k: return 'ids'
        for d in CL:
            if d['R'](c['pc']) and not PY[d['name']](g, cl, k + 1):
                return f'{d["name"]} (cpu {k}, pc {c["pc"]})'
    H = [holds(c) for c in s['cpu'][:n]]
    for b in range(0, NLOCKS + 2):
        if g('lk_owner', b) > g('lk_next', b): return 'Chains.le'
        hs = [k for k in range(n) if b in H[k]]
        if len(hs) > 1: return f'Chains.one (chain {b}: {hs})'
        if hs and not g('lk_owner', b) < g('lk_next', b): return 'Chains.held'
    W = [k for k in range(n) if waitP(s['cpu'][k]['pc'])]
    for k in W:
        c = s['cpu'][k]; b = wch(c); tk = c['l'].get('tk', 0)
        if not (g('lk_owner', b) <= tk < g('lk_next', b)): return f'Chains.tk (cpu {k})'
        for k2 in W:
            c2 = s['cpu'][k2]
            if k2 != k and wch(c2) == b and c2['l'].get('tk', 0) == tk: return 'Chains.tkU'
        if any(b in H[j] for j in range(n)) and tk == g('lk_owner', b): return f'Chains.tkNot (cpu {k})'
    for k in range(n):
        c = s['cpu'][k]
        if freshP(c['pc']) and c['l'].get('sv', 0) > g('lk_owner', wch(c)): return 'Chains.sv'
    for y in range(0, NLOCKS + 2):
        if g('puts', y) % 2: return f'Life.putsE ({y})'
        refs = sum(1 for c in s['cpu'][:n] if in_use(c) and c['l'].get('l', 0) == y)
        own = 1 if g('owner', y) else 0
        if g('gets', y) % 2 == 0:
            if g('gets', y) != g('puts', y) + 2 * (refs + own):
                return f'Life.cnt (lock {y}: gets {g("gets", y)}, puts {g("puts", y)}, {refs} + {own})'
            if not g('cls', y) < NCLASS: return f'Life.clsB ({y})'
        elif refs or own or not g('puts', y) < g('gets', y): return f'Life.dead ({y})'
    rets = [c['l'].get('rl', 0) for c in s['cpu'][:n] if ret_p(c)]
    if len(set(rets)) != len(rets): return 'Life.one'
    return None

# ---- which clauses a step carries -----------------------------------

SIX = ('owner', 'below', 'current', 'waiters', 'lk_owner', 'lk_next', 'base', 'on',
       'cls', 'gets', 'puts', 'tchain', 'ep')

def excepted(CL, p, q, x, w):
    """Indices of the clauses `Cl.ok p q x w` refuses."""
    out = []
    for i, d in enumerate(CL):
        R = d['R']
        ok = (not R(q)) or (R(p) and x not in d['rd'] and w not in d['rw'])
        if not ok: out.append(i)
    return out

def roles_ok(p, q, x):
    """The Python reading of `rolesOK`, below."""
    def part(P, rd): return (not P(q)) or (P(p) and x not in rd)
    h = part(lambda r: outerP(r) or relP(r), ['oc']) and part(hopNewP, ['ch']) and \
        part(hopOldP, ['ch'])
    w = (not waitP(q)) or (waitP(p) and hopP(p) == hopP(q) and x not in ('tk', 'ch', 'b'))
    f = (not freshP(q)) or (freshP(p) and hopP(p) == hopP(q) and x not in ('sv', 'ch', 'b'))
    return h and w and f

def neutral(CL, p, ins):
    x, w = idef(ins), iwref(ins)
    if w in SIX: return False
    return all(not excepted(CL, p, q, x, None) and roles_ok(p, q, x) and life_ok(p, q, x)
               for q in succs(p, ins))

# ---- the Lean -------------------------------------------------------

def lean_range(r, v):
    return r.replace('c.pc', v)

def opt(x): return 'none' if x is None else f'(some "{x}")'

def emit():
    CL = load_clauses(); PROG = load_prog()
    assert [d['name'] for d in CL] == list(PY), 'PY and CpuOK differ'
    roles_text()
    o = []
    o.append('''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by concurrency/gatelock2_regen.py from
-- concurrency/gatelock2_inv.lean's text; edit the script, not this
-- file.
import concurrency.gatelock2_inv
import model.Clause

/-!
# concurrency/gatelock2_data.lean

concurrency/gatelock2_inv.lean's `CpuOK` as data (model/Clause.lean):
each clause a `Cl`, the list `cpuCl`, the structure tied to it both
ways (`CpuOK.all`, `CpuOK.of_all`), the carry lemma of this
invariant, `Holds`, `inUse` and `retP` as formulas, and the kernel's
check of every
step the table of concurrency/gatelock2_step.lean does not take:
`ck_p_q` says which clauses the step from `p` to `q` carries, the
others excepted by index, and the step's case proves those; `rk_p_q`,
where there is one, that the step gains its CPU no role (`rolesOK`).
-/

set_option warningAsError true
-- The frame proofs carry one simp set whatever the fact reads.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS)

/-! ## The clauses -/
''')
    for i, d in enumerate(CL):
        rng = f'fun p => {lean_range(d["range"], "p")}' if d['range'] else 'fun _ => True'
        rd = ', '.join(f'"{x}"' for x in d['rd']); rw = ', '.join(f'"{x}"' for x in d['rw'])
        simps = [f'hg "{w}" (by simp)' for w in d['rw']] + [f'hl "{x}" (by simp)' for x in d['rd']] + ['hid']
        prf = (f'by\n     simpa only [{", ".join(simps)}] using h'
               if d['rd'] or d['rw'] or 'c.id' in d['fact'] else 'h')
        o.append(f'def C_{d["name"]} : Cl :=\n'
                 f'  ⟨.pc ({rng}) (fun _ => inferInstance), [{rd}], [{rw}],\n'
                 f'   fun g c => {d["fact"]},\n'
                 f'   fun g g\' c c\' hg hl hid h => {prf}⟩\n')
    o.append('def cpuCl : List Cl :=\n  [' + ',\n   '.join(
        ', '.join('C_' + d['name'] for d in CL[j:j + 6]) for j in range(0, len(CL), 6)) + ']\n')
    for i, d in enumerate(CL):
        a = lean_range(d['range'], 'c.pc') if d['range'] else 'True'
        o.append(f'theorem ob_{d["name"]} (g : Store) (c : Cpu) :\n'
                 f'    OblAt g c cpuCl {i} = (({a}) → {d["fact"]}) := rfl\n')
    al = ', '.join((f'h.{d["name"]}' if d['range'] else f'fun _ => h.{d["name"]}') for d in CL)
    o.append('theorem CpuOK.all {g : Store} {c : Cpu} (h : CpuOK g c) : AllCl g c cpuCl :=\n'
             f'  ⟨{al}, trivial⟩\n'.replace(', ', ',\n   '))
    names = ', '.join(f'a{i}' for i in range(len(CL)))
    back = ', '.join((f'a{i}' if d['range'] else f'a{i} trivial') for i, d in enumerate(CL))
    o.append('theorem CpuOK.of_all {g : Store} {c : Cpu} (h : AllCl g c cpuCl) : CpuOK g c := by\n'
             f'  obtain ⟨{names}, _⟩ := h\n'.replace(', a', ',\n    a') +
             f'  exact ⟨{back}⟩\n'.replace(', a', ',\n    a'))
    o.append('''/-- The clauses a step cannot change are carried; the ones excepted
are what is left to prove. -/
theorem CpuOK.carry {g g' : Store} {c c' : Cpu} {p q : Nat} {x w : Option String}
    {ex : List Nat} (hk : carryOK p q x w ex 0 cpuCl = true) (h : CpuOK g c)
    (hp : c.pc = p) (hq : c'.pc = q) (hg : ∀ u, w ≠ some u → g' u = g u)
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (hex : Obls g' c' cpuCl ex) : CpuOK g' c' :=
  CpuOK.of_all (AllCl.carry ex cpuCl h.all hp hq hg hl hid hk hex)

/-! ## `Holds`, a formula (the parameter is the chain) -/

def HoldsF : Fm :=
  .or (.and (.or (.pc (fun p => outerP p) (fun _ => inferInstance))
                 (.pc (fun p => relP p) (fun _ => inferInstance)))
            (.loc ["oc"] (fun t c => t = c.l "oc")
              (fun _ c c' hl hid => by simp only [hl "oc" (by simp)])))
      (.or (.and (.pc (fun p => hopNewP p) (fun _ => inferInstance))
                 (.loc ["ch"] (fun t c => t = c.l "ch")
                   (fun _ c c' hl hid => by simp only [hl "ch" (by simp)])))
           (.and (.pc (fun p => hopOldP p) (fun _ => inferInstance))
                 (.loc ["ch"] (fun t c => c.l "ch" ≠ 0 ∧ t = c.l "ch")
                   (fun _ c c' hl hid => by
                     simp only [hl "ch" (by simp)]))))

theorem Holds_fm (c : Cpu) (b : Nat) : HoldsF.eval b c = Holds c b := rfl

/-- The step from `p` to `q`, assigning `x`, gains its CPU no chain,
no ticket and no fresh read: what it holds at `q` it held at `p`
with the locals that name it unassigned, and likewise what it waits
for and what it has read. -/
def rolesOK (p q : Nat) (x : Option String) : Bool :=
  HoldsF.imp p q x &&
  (!decide (waitP q) ||
    (decide (waitP p) && (decide (hopP p) == decide (hopP q)) && notIn x ["tk", "ch", "b"])) &&
  (!decide (freshP q) ||
    (decide (freshP p) && (decide (hopP p) == decide (hopP q)) && notIn x ["sv", "ch", "b"]))

/-! ## `inUse` and `retP`, formulas -/

def UseF : Fm :=
  .or (.and (.pc (fun p => p = 11) (fun _ => inferInstance))
            (.loc ["u"] (fun _ c => c.l "u" % 2 = 0)
              (fun _ c c' hl hid => by simp only [hl "u" (by simp)])))
      (.or (.pc (fun p => 12 ≤ p ∧ p ≤ 254) (fun _ => inferInstance))
           (.or (.and (.pc (fun p => p = 255) (fun _ => inferInstance))
                      (.loc ["old"] (fun _ c => c.l "old" ≠ 0)
                        (fun _ c c' hl hid => by simp only [hl "old" (by simp)])))
                (.pc (fun p => p = 257 ∨ p = 258 ∨ p = 263 ∨
                        (272 ≤ p ∧ p ≤ 557)) (fun _ => inferInstance))))

theorem UseF_fm (c : Cpu) : UseF.eval 0 c ↔ inUse c := by
  simp only [UseF, Fm.eval, inUse]

def RetF : Fm :=
  .or (.and (.pc (fun p => p = 588) (fun _ => inferInstance))
            (.loc ["rg", "rp"] (fun _ c => c.l "rg" = c.l "rp")
              (fun _ c c' hl hid => by simp only [hl "rg" (by simp), hl "rp" (by simp)])))
      (.pc (fun p => 589 ≤ p ∧ p ≤ 595) (fun _ => inferInstance))

theorem RetF_fm (c : Cpu) : RetF.eval 0 c = retP c := rfl

/-- The step from `p` to `q`, assigning `x`, leaves what its CPU
holds a reference on (`inUse` the same proposition, `l` unassigned
where it holds) and gains it no retirement. -/
def lifeOK (p q : Nat) (x : Option String) : Bool :=
  UseF.imp p q x && UseF.imp q p x && (!UseF.may q || notIn x ["l"]) &&
  RetF.imp p q x && (!RetF.may q || notIn x ["rl"])

/-! ## The steps the table does not take, checked -/
''')
    npc = 0
    for p, ins in enumerate(PROG):
        if neutral(CL, p, ins): continue
        npc += 1
        x, w = idef(ins), iwref(ins)
        for q in dict.fromkeys(succs(p, ins)):
            ex = excepted(CL, p, q, x, w)
            names = ', '.join(CL[i]['name'] for i in ex) or 'none'
            o.append(f'/-- {p} to {q}; excepted: {names}. -/\n'
                     f'theorem ck_{p}_{q} : carryOK {p} {q} {opt(x)} {opt(w)} {ex} 0 cpuCl = true := by\n'
                     f'  decide +kernel\n')
            if roles_ok(p, q, x):
                o.append(f'theorem rk_{p}_{q} : rolesOK {p} {q} {opt(x)} = true := by decide +kernel\n')
            if life_ok(p, q, x):
                o.append(f'theorem lk_{p}_{q} : lifeOK {p} {q} {opt(x)} = true := by decide +kernel\n')
    named = [p for p, ins in enumerate(PROG) if not neutral(CL, p, ins)]
    o.append('/-- The pcs the table does not take: a case each in\n'
             'concurrency/gatelock2_step.lean. -/\n'
             'def namedPcs : List Nat :=\n  [' + ',\n   '.join(
                 ', '.join(str(p) for p in named[j:j + 22]) for j in range(0, len(named), 22)) + ']\n')
    o.append('end Concurrency.GateLock2\n')
    return '\n'.join(o), named, CL, PROG

if __name__ == '__main__':
    text, named, CL, PROG = emit()
    if 'check' in sys.argv[1:]:
        if open(OUT).read() != text:
            print('concurrency/gatelock2_data.lean is not what gatelock2_regen.py writes'); sys.exit(1)
        print('concurrency/gatelock2_data.lean matches gatelock2_inv.lean')
    else:
        open(OUT, 'w').write(text)
        print(f'{len(CL)} clauses, {len(PROG)} instructions, {len(named)} by name: {named}')
        if 'show' in sys.argv[1:]:
            for p in named:
                ins = PROG[p]; x, w = idef(ins), iwref(ins)
                for q in dict.fromkeys(succs(p, ins)):
                    ex = [CL[i]['name'] for i in excepted(CL, p, q, x, w)]
                    print(f'  {p} -> {q}  {ins}\n      ex {ex} roles {roles_ok(p, q, x)} life {life_ok(p, q, x)}')
