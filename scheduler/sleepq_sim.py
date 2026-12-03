# Copyright 2026 Pebblebed Management Company, LLC.
# The sleep queues' invariant on executions (HACKING.md, traps: check an
# invariant on executions before proving it). The program is read from
# scheduler/sleepq.lean's progL literal and run by model/Sem.lean's
# semantics, transliterated; the clauses are scheduler/sleepq.lean's
# LocOK, GlobOK, HoldOK and Cross over each CPU's view, transliterated.
# Random interleavings of 2 to 4 CPUs, a CPU now and then stalled for
# hundreds of steps; every clause checked after every step. Keep it in
# step with the Lean when a clause changes. From the repository root:
#   python3 scheduler/sleepq_sim.py [runs]
import os, re, random, sys
from collections import Counter

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sleepq.lean')

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9«»]*|\d+', s)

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
    a = text.index('def progL : List Instr :=')
    b = text.index('theorem prog_eq')
    body = text[a:b]
    prog = []
    for line in body.splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1))
        head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog), (m.group(2), len(prog))
        prog.append((head,) + tuple(args))
    return prog

PROG = load_prog()

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    if h == '.mod':
        b = ev(c, e[2]); return ev(c, e[1]) % b if b else ev(c, e[1])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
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
    assert r[0] == 'Ref.at'
    return (r[1], ev(c, r[2]))

def gget(g, k): return g.get(k, 0)

def exec1(g, c, v):
    ins = PROG[c['pc']]
    h = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = gget(g, ref(c, ins[2]))
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        k = ref(c, ins[2]); old = gget(g, k); g[k] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        k = ref(c, ins[2]); old = gget(g, k)
        if old == ev(c, ins[3]): g[k] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        k = ref(c, ins[2]); old = gget(g, k); g[k] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label', '.fence'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def lists(g):
    L = {}
    for q in range(1, 3):
        out = []; h = gget(g, ('head', q)); seen = set()
        while h != 0:
            if h in seen or len(out) > 6:
                return None
            seen.add(h); out.append(h); h = gget(g, ('nxt', h))
        L[q] = out
    return L


NQ, NTH, BLOCKED, RUNNING, WAKING = 2, 4, 0, 1, 3
def g_(g, w, i): return g.get((w, i), 0)
def L_(c, x): return c['l'].get(x, 0)
def imp(a, b): return (not a) or b

def unlAt(c, k): return c['pc'] in (127 + k, 204 + k, 262 + k, 281 + k, 339 + k)
def enqAt(c, k): return c['pc'] in (71 + k, 295 + k)
def unlPre(c): return any(unlAt(c, k) for k in (0, 1, 2, 3, 5))
def unlMid(c): return any(unlAt(c, k) for k in (4, 6, 7, 9))
def unlDone(c): return any(unlAt(c, k) for k in (8, 10, 11))
def enqPre(c): return any(enqAt(c, k) for k in (0, 1, 2, 3, 4, 6))
def enqPost(c): return any(enqAt(c, k) for k in (5, 7))
def pending(c):
    p = c['pc']; return p == 131 or 133 <= p <= 141 or p == 208 or 210 <= p <= 218 or p == 266 or 268 <= p <= 276 or p == 343 or 345 <= p <= 352
def transit(c): p = c['pc']; return p == 285 or 287 <= p <= 299 or p == 301
def sqiLag(c): return c['pc'] in (300, 302, 303)
def scanning(c): p = c['pc']; return 110 <= p <= 126 or 187 <= p <= 203 or 242 <= p <= 261 or 278 <= p <= 280
def lk1(c): return L_(c, 'lo') if 163 <= c['pc'] <= 318 else L_(c, 'i')
def held1(c):
    p = c['pc']; return 20 <= p <= 62 or 69 <= p <= 81 or 98 <= p <= 147 or 165 <= p <= 316 or 328 <= p <= 354 or p == 358
def crit1(c):
    p = c['pc']; return 25 <= p <= 62 or 69 <= p <= 81 or 103 <= p <= 147 or 170 <= p <= 316 or 333 <= p <= 354 or p == 358
def fresh1(c): return c['pc'] in (21, 24, 99, 102, 166, 169, 329, 332)
def held2(c): return 173 <= c['pc'] <= 313 and L_(c, 'hi') != L_(c, 'lo')
def crit2(c): return 178 <= c['pc'] <= 313 and L_(c, 'hi') != L_(c, 'lo')
def fresh2(c): return c['pc'] in (174, 177)
def sqWin(c):
    p = c['pc']; return 48 <= p <= 54 or (p in (60, 61) and L_(c, 'r') == 0) or 69 <= p <= 75 or p == 77
def utWin(c): return unlMid(c) or unlDone(c) or pending(c) or transit(c) or sqiLag(c)
def ph1(c):
    p = c['pc']
    return (49 <= p <= 53 and L_(c, 'mark') == 0) or (p in (60, 61) and L_(c, 'r') == 0) or 69 <= p <= 75 or p == 77
def kicking(c):
    p = c['pc']
    return (324 <= p <= 352 or 358 <= p <= 361) and imp(p in (325, 361), L_(c, 'i') != 0) and imp(p == 336, L_(c, 'mk') != 0)

def view(c):
    p = c['pc']
    return dict(
        tl=L_(c, 'eq') if enqPost(c) else (L_(c, 'uq') if unlMid(c) and L_(c, 'nx') == 0 else 0),
        pv=L_(c, 'nx') if unlMid(c) else 0,
        off=L_(c, 'ut') if pending(c) or transit(c) else 0,
        trn=L_(c, 'ut') if transit(c) else 0,
        lag=L_(c, 'ut') if sqiLag(c) else 0,
        lagJ=L_(c, 'j') if sqiLag(c) else 0,
        wv=L_(c, 't') if sqWin(c) else (L_(c, 'ut') if utWin(c) else 0),
        wq=L_(c, 'i') if sqWin(c) else (L_(c, 'uq') if utWin(c) else 0),
        ph=1 if ph1(c) else (2 if p == 76 or 78 <= p <= 80 else (3 if p == 81 else (4 if 82 <= p <= 86 else 0))),
        phQ=L_(c, 'i') if ph1(c) or p == 76 or 78 <= p <= 81 else 0,
        kk=L_(c, 'kt') if kicking(c) else 0,
        h1q=lk1(c) if held1(c) else 0, h1t=L_(c, 'tk') if held1(c) else 0,
        h2q=L_(c, 'hi') if held2(c) else 0, h2t=L_(c, 'tk2') if held2(c) else 0)

F = Counter(); FIRST = {}
def chk(name, ok, info=None):
    if not ok:
        F[name] += 1
        FIRST.setdefault(name, info)

def locok(c):
    p = c['pc']; l = lambda x: L_(c, x); i = c['id']
    chk('pcMax', p <= 362); chk('dead', p != 68 and p != 357)
    chk('chan', imp(6 <= p, l('c.a') < 2 and l('c.b') < 2))
    chk('chanD', imp(153 <= p <= 318, l('d.a') < 2 and l('d.b') < 2))
    chk('wT', imp(13 <= p <= 92, l('t') == i + 1))
    chk('wI', imp(14 <= p <= 92, l('i') == l('c.a') % 2 + 1))
    chk('kI', imp(96 <= p <= 149, l('i') == l('c.a') % 2 + 1))
    chk('rI', imp(156 <= p <= 318, l('i') == l('c.a') % 2 + 1))
    chk('rJ', imp(157 <= p <= 318, l('j') == l('d.a') % 2 + 1))
    chk('rLoHi', imp(p == 160 or 163 <= p <= 318, (l('lo') == l('i') and l('hi') == l('j') and l('i') < l('j')) or
                     (l('lo') == l('j') and l('hi') == l('i') and not l('i') < l('j'))), p)
    chk('rLo1', imp(p == 159, l('lo') == l('i') and l('i') < l('j')))
    chk('rLo2', imp(p == 162, l('lo') == l('j') and not l('i') < l('j')))
    chk('rLt', imp(p == 158, l('i') < l('j'))); chk('rGe', imp(p == 161, not l('i') < l('j')))
    chk('hl2', imp(171 <= p <= 178 or p == 313, l('hi') != l('lo')))
    chk('eW1', imp(70 <= p <= 78, l('eq') == l('i'))); chk('eW2', imp(71 <= p <= 78, l('et') == l('t')))
    chk('eM1', imp(294 <= p <= 302, l('eq') == l('j'))); chk('eM2', imp(295 <= p <= 302, l('et') == l('nc')))
    chk('uD1a', imp(126 <= p <= 141, l('uq') == l('i'))); chk('uD1b', imp(127 <= p <= 141, l('ut') == l('nc')))
    chk('uD2a', imp(203 <= p <= 218, l('uq') == l('i'))); chk('uD2b', imp(204 <= p <= 218, l('ut') == l('nc')))
    chk('uMa', imp(280 <= p <= 303, l('uq') == l('i'))); chk('uMb', imp(281 <= p <= 303, l('ut') == l('nc')))
    chk('uD3a', imp(261 <= p <= 276, l('uq') == l('i'))); chk('uD3b', imp(262 <= p <= 276, l('ut') == l('nc')))
    chk('dD3a', imp(258 <= p <= 276, l('dq') == l('i'))); chk('dD3b', imp(259 <= p <= 276, l('dt') == l('nc')))
    chk('rs3', imp(260 <= p <= 274, l('reason') == l('mk')))
    chk('mkNZ', imp(257 <= p <= 274, l('mk') != 0)); chk('mk0', imp(278 <= p <= 306, l('mk') == 0))
    chk('uKa', imp(338 <= p <= 352, l('uq') == l('i'))); chk('uKb', imp(339 <= p <= 352, l('ut') == l('kt')))
    chk('dD1a', imp(123 <= p <= 141, l('dq') == l('i'))); chk('dD1b', imp(124 <= p <= 141, l('dt') == l('nc')))
    chk('rs1', imp(125 <= p <= 139, l('reason') == 1))
    chk('dD2a', imp(200 <= p <= 218, l('dq') == l('i'))); chk('dD2b', imp(201 <= p <= 218, l('dt') == l('nc')))
    chk('rs2', imp(202 <= p <= 216, l('reason') == 1))
    chk('nq', imp(110 <= p <= 120 or 187 <= p <= 197 or 242 <= p <= 252, l('nq') == l('i')))
    chk('ncZ', imp(p in (108, 109, 185, 186, 240, 241), l('nc') == 0))
    chk('scanNZ', imp(113 <= p <= 118 or 190 <= p <= 195 or 245 <= p <= 250, l('nc') != 0))
    chk('ncNZ', imp(122 <= p <= 141 or 199 <= p <= 218 or 254 <= p <= 306, l('nc') != 0))
    chk('rIJ', imp(279 <= p <= 303, l('i') != l('j')))
    chk('kT', imp(321 <= p <= 361, 1 <= l('kt') <= NTH)); chk('kTc', imp(p == 320, l('kt') < NTH))
    chk('kR', imp(323 <= p <= 361, l('kr') != 0))
    chk('kNZ', imp(326 <= p <= 354 or p == 358, l('i') != 0))
    chk('kQ', imp(325 <= p <= 354 or 358 <= p <= 361, l('i') <= NQ), (p, l('i')))
    chk('kI2', imp(335 <= p <= 353, l('i2') == l('i')))
    chk('rRet', imp(p in (57, 59) or 62 <= p <= 67 or p == 92, l('r') != 0))
    chk('mk56', imp(p == 56, l('mark') != 0))
    chk('r0', imp(45 <= p <= 55, l('r') == 0))
    chk('uP0', imp(unlAt(c, 3) or unlAt(c, 4), l('p') == 0)); chk('uP1', imp(unlAt(c, 5), l('p') != 0))
    chk('uN0', imp(unlAt(c, 7) or unlAt(c, 8), l('nx') == 0)); chk('uN1', imp(unlAt(c, 9), l('nx') != 0))
    chk('eT0', imp(enqAt(c, 4) or enqAt(c, 5), l('tl') == 0)); chk('eT1', imp(enqAt(c, 6), l('tl') != 0))

def globok(g, c):
    p = c['pc']; l = lambda x: L_(c, x); me = c['id'] + 1
    chk('cur', imp(1 <= p, g_(g, 'current', c['id']) == me))
    chk('wSqi', imp(sqWin(c) or p == 76 or 78 <= p <= 81, g_(g, 'sqi', l('t')) == l('i')), p)
    chk('sqiRun', imp(p <= 47 or 55 <= p <= 59 or (60 <= p <= 67 and l('r') != 0) or 87 <= p, g_(g, 'sqi', me) == 0), p)
    chk('running', imp(2 <= p and (p <= 80 or 88 <= p), g_(g, 'state', me) == RUNNING))
    chk('awake', imp(p == 87, g_(g, 'state', me) == WAKING))
    chk('st2', imp(p in (83, 86) and l('st2') != BLOCKED, g_(g, 'state', me) == WAKING))
    chk('markW', imp(87 <= p <= 91, g_(g, 'mark', me) != 0))
    chk('kChk', imp(p == 334 and l('i2') == l('i'), g_(g, 'sqi', l('kt')) == l('i')))
    chk('markD', imp(140 <= p <= 141 or 217 <= p <= 218 or 275 <= p <= 276, g_(g, 'mark', l('dt')) != 0))
    # not a clause of the Lean invariant: the mark the requeue read is the mark still
    chk('mkEq', imp(257 <= p <= 274, g_(g, 'mark', l('nc')) == l('mk')))
    chk('markK', imp((p == 336 and l('mk') != 0) or 337 <= p <= 352, g_(g, 'mark', l('kt')) != 0))
    chk('tk1', imp(held1(c), g_(g, 'lk_owner', lk1(c)) <= l('tk') < g_(g, 'lk_next', lk1(c))))
    chk('cr1', imp(crit1(c), l('tk') == g_(g, 'lk_owner', lk1(c))))
    chk('fr1', imp(fresh1(c), l('sv') <= g_(g, 'lk_owner', lk1(c))))
    chk('tk2', imp(held2(c), g_(g, 'lk_owner', l('hi')) <= l('tk2') < g_(g, 'lk_next', l('hi'))))
    chk('cr2', imp(crit2(c), l('tk2') == g_(g, 'lk_owner', l('hi'))))
    chk('fr2', imp(fresh2(c), l('sv2') <= g_(g, 'lk_owner', l('hi'))))
    chk('sqiZ', imp(p in (141, 218, 276), g_(g, 'sqi', l('dt')) == 0) and imp(p == 352, g_(g, 'sqi', l('kt')) == 0))
    chk('mvSqi', imp(p == 285 or 287 <= p <= 303, g_(g, 'sqi', l('nc')) == l('i')))

def holdok(g, L, c):
    p = c['pc']; l = lambda x: L_(c, x); Lq = lambda q: L.get(q, [])
    chk('enqB', imp(enqPre(c) and not enqAt(c, 0), g_(g, 'nxt', l('et')) == 0))
    chk('enqC', imp(any(enqAt(c, k) for k in (2, 3, 4, 6)), l('tl') == g_(g, 'tail', l('eq'))))
    chk('enqD', imp(any(enqAt(c, k) for k in (3, 4, 6)), g_(g, 'prv', l('et')) == l('tl')))
    if enqPost(c):
        lq = Lq(l('eq'))
        chk('enqE', bool(lq) and lq[-1] == l('et') and g_(g, 'tail', l('eq')) == l('tl') and g_(g, 'nxt', l('et')) == 0)
    chk('unlA', imp(unlPre(c), l('ut') in Lq(l('uq'))))
    chk('unlB', imp(unlPre(c) and not unlAt(c, 0), l('p') == g_(g, 'prv', l('ut'))))
    chk('unlC', imp(any(unlAt(c, k) for k in (2, 3, 5)), l('nx') == g_(g, 'nxt', l('ut'))))
    if unlMid(c):
        lq = Lq(l('uq'))
        if l('p') == 0: chk('unlE', (lq[0] if lq else None) == (None if l('nx') == 0 else l('nx')))
        if l('p') != 0: chk('unlF', l('p') in lq)
        if l('nx') == 0: chk('unlG', (lq[-1] if lq else 0) == l('p') and g_(g, 'tail', l('uq')) == l('ut'))
        if l('nx') != 0:
            adj = any(lq[k] == l('p') and lq[k + 1] == l('nx') for k in range(len(lq) - 1))
            chk('unlH', imp(l('p') != 0, adj) and g_(g, 'prv', l('nx')) == l('ut'))
    chk('scan', imp(scanning(c), l('nc') == 0 or l('nc') in Lq(l('i'))))
    chk('kOn', imp(335 <= p <= 338, l('kt') in Lq(l('i'))))
    chk('wLink', imp(p == 76 or 78 <= p <= 81, l('t') in Lq(l('i'))))
    chk('mvOn', imp(304 <= p <= 306, l('nc') in Lq(l('j'))))

def cross(g, L, V, n):
    Lq = lambda q: L.get(q, [])
    allm = [t for q in L for t in L[q]]
    chk('nodup/disj', len(allm) == len(set(allm)))
    for q in range(1, NQ + 1):
        if all(V[c]['tl'] != q for c in range(n)):
            chk('tail', g_(g, 'tail', q) == (Lq(q)[-1] if Lq(q) else 0))
        lq = Lq(q)
        for a, b in zip(lq, lq[1:]):
            if all(V[c]['pv'] != b for c in range(n)): chk('prv', g_(g, 'prv', b) == a)
        if lq and all(V[c]['pv'] != lq[0] for c in range(n)): chk('prvHead', g_(g, 'prv', lq[0]) == 0)
        for t in lq:
            ok = any(w + 1 == t and 2 <= V[w]['ph'] <= 4 and imp(V[w]['ph'] <= 3, V[w]['phQ'] == q) and
                     imp(3 <= V[w]['ph'], g_(g, 'state', t) == BLOCKED) for w in range(n))
            chk('member', ok)
            chk('sqiOn', g_(g, 'sqi', t) == q or any(V[c]['lag'] == t and V[c]['lagJ'] == q for c in range(n)))
    for c in range(n):
        o = V[c]['off']
        if o != 0:
            chk('offNot', o not in allm)
            chk('pendSt', any(w + 1 == o and V[w]['ph'] == 4 for w in range(n)) and g_(g, 'state', o) == BLOCKED)
            for c2 in range(n):
                if c2 != c: chk('pendU', o != V[c2]['off'])
    for c in range(n):
        if V[c]['trn'] != 0: chk('trnSqi', g_(g, 'sqi', V[c]['trn']) != 0)
        if V[c]['lag'] != 0:
            chk('lagSqi', g_(g, 'sqi', V[c]['lag']) != 0)
            chk('lagOn', V[c]['lag'] in Lq(V[c]['lagJ']))
        if V[c]['off'] != 0:
            sq = g_(g, 'sqi', V[c]['off'])
            chk('offSqi', sq == 0 or sq == V[c]['wq'])
    for t in range(0, NTH + 2):
        s = g_(g, 'sqi', t)
        chk('sqiLe', s <= NQ)
        if s != 0:
            chk('sqiOff', t in Lq(s) or any(V[c]['wv'] == t and V[c]['wq'] == s for c in range(n)), (t, s))
    for w in range(n):
        t = w + 1; st = g_(g, 'state', t)
        if V[w]['ph'] in (3, 4):
            ok = (st == BLOCKED and (t in allm or any(V[c]['off'] == t for c in range(n)))) or \
                 (V[w]['ph'] == 4 and st == WAKING and g_(g, 'mark', t) != 0 and g_(g, 'sqi', t) == 0)
            chk('asleep', ok)
    for t in range(1, NTH + 1):
        com = t in allm or any(V[c]['trn'] == t for c in range(n)) or any(w + 1 == t and V[w]['ph'] == 1 for w in range(n))
        if com and g_(g, 'mark', t) != 0:
            chk('kickOK', any(V[c]['kk'] == t for c in range(n)))
    for q in range(0, NQ + 2):
        chk('lkLe', g_(g, 'lk_owner', q) <= g_(g, 'lk_next', q))
    for c in range(n):
        for c2 in range(n):
            a, b = V[c], V[c2]
            if c != c2 and a['h1q'] != 0 and a['h1q'] == b['h1q']: chk('dist11', a['h1t'] != b['h1t'])
            if a['h1q'] != 0 and a['h1q'] == b['h2q']: chk('dist12', a['h1t'] != b['h2t'])
            if c != c2 and a['h2q'] != 0 and a['h2q'] == b['h2q']: chk('dist22', a['h2t'] != b['h2t'])

def check(g, cpus):
    n = len(cpus)
    L = lists(g)
    chk('chain', L is not None)
    if L is None: return
    V = [view(c) for c in cpus]
    for c in cpus:
        locok(c); globok(g, c); holdok(g, L, c)
    cross(g, L, V, n)

def run(n, steps, seed):
    rnd = random.Random(seed)
    g = {}; cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
    stall = [0] * n
    check(g, cpus)
    for s in range(steps):
        if rnd.random() < 0.01: stall[rnd.randrange(n)] = rnd.randrange(20, 400)
        live = [x for x in range(n) if stall[x] == 0] or list(range(n))
        k = rnd.choice(live); stall = [max(0, x - 1) for x in stall]
        exec1(g, cpus[k], rnd.randrange(5))
        check(g, cpus)

if __name__ == '__main__':
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for r in range(runs):
        run([2, 3, 4, 4][r % 4], 4000, 1000 + r)
    print('fails', dict(F))
    for k, v in FIRST.items(): print('FIRST', k, v)
