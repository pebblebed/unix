# Copyright 2026 Pebblebed Management Company, LLC.
# Callouts with no walk but the pass's, on executions (PLAN.md, X12c;
# time/callout.lean; HACKING.md: check a statement on executions
# before proving it). The program is read from callout.lean's progL
# literal and run by model/Sem.lean's semantics, transliterated, on
# random interleavings of 1 to 4 CPUs, a CPU now and then stalled for
# hundreds of steps, with CALLOUT_BATCH 1, 2, 3 and 16 in turn (the
# instance has four callouts, so the small batches are the ones that
# cut a pass). Checked after every step:
#   - each CPU's list, when its lock is not held: a chain from the head
#     with no callout twice, every member armed and naming this CPU,
#     every back link its predecessor (NULL at the head); the lists
#     disjoint; an armed callout on the list its cpu word names. The
#     list is in no order: callout_set links at the head;
#   - the cursor: when the lock is not held, cscan is NULL or a callout
#     on the list, and every callout before it (all of them when it is
#     NULL) has a deadline no earlier than the hint cmin, or at
#     CALLOUT_NEVER or later;
#   - a function runs (pc FN) only on a callout whose deadline has
#     passed on this CPU's ticks, already off every list and disarmed,
#     named by this CPU's crun, and outside every lock section;
#   - every arming ends once: sets = fires + cancels + (1 if armed);
#   - a cancel that finds its callout armed finds it on the list (its
#     back link is its predecessor there) and leaves it off; when
#     callout_cancel has returned the callout is disarmed, on no list,
#     and no CPU has it popped: a run with the cancel's wait taken out
#     (`nowait`) fails, and so does one with the cursor's fix taken out
#     (`nofix`: the pass resumes at a callout that left the list);
#   - a due callout is still run: where callout_run_due decides to
#     return (`more = 0`, under the lock) no callout on the list is due
#     at the ticks it read; and a callout on the list and due when a
#     pass starts has been run or cancelled when that pass ends, one
#     pass;
#   - no masked section walks more than CALLOUT_BATCH links: a CPU's
#     own steps from its ticket's service to past its unmask are at
#     most SET_MAX, CANCEL_MAX and RUN_MAX + TRIP * CALLOUT_BATCH
#     (callout_bound.lean's constants: 25, 25, 39 + 13 a callout), and a
#     pass over a list of L callouts with D of them due takes at most
#     L // CALLOUT_BATCH + D + 1 sections (counted from the list as it
#     stood at the pass's start: a set never links ahead of the
#     cursor);
#   - the wait for a lock: its ranking (callout_wait.lean) is raised
#     by no step and lowered by every step of the CPU whose ticket is
#     the owner's;
#   - callout_set never finds its callout armed.
# The events are counted, and a run of the whole with none of a kind
# fails. From the repository root:
#   python3 time/callout_sim.py [runs] [nowait|nofix]
import os, re, random, sys
sys.dont_write_bytecode = True

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'callout.lean')

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9«»]*|\d+', s)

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
    a = text.index('def progL : List Instr :='); b = text.index('theorem prog_eq')
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = tokenize(m.group(1)); head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((head,) + tuple(args))
    return prog

PROG = load_prog(); N = len(PROG)

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return SYM.get(e[1], e[2])
    raise ValueError(e)
def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    if h == '.lt': return ev(c, k[1]) < ev(c, k[2])
    if h == '.and': return evc(c, k[1]) and evc(c, k[2])
    raise ValueError(k)
def ref(c, r):
    assert r[0] == 'Ref.at'
    return (r[1], ev(c, r[2]))
def G(g, w, i): return g.get((w, i), 0)


SYM = {}
class Bad(Exception): pass

def find(pred): return [i for i, ins in enumerate(PROG) if pred(ins)]
def at(w): return lambda i: i[0] == '.store' and i[1][1] == w
FN = find(lambda i: i == ('.prim', 'callout_fn'))[0]
BAD = find(lambda i: i == ('.prim', 'callout_bad_set'))[0]
ACQ = find(lambda i: i[0] == '.fetchAdd' and i[1] == 'tk')
REL = find(lambda i: i[0] == '.fetchAdd' and i[2][1] == 'cl_owner')
SECS = list(zip(ACQ, REL)); assert len(SECS) == 3, SECS
RUN_S, SET_S, CAN_S = SECS
SET_DONE = find(lambda i: i[0] == '.xchg' and i[3] == ('.lit', 1))[0]
CANCEL_DONE = find(lambda i: i[0] == '.xchg' and i[3] == ('.lit', 0))[0]
WAIT = find(lambda i: i == ('.assign', 'again', ('.lit', 1)))[1]
# the pass: its start (the load of the head), the two stores of the
# cursor (the pop's and the batch's end), the decision to return
PASS_START = find(lambda i: i == ('.load', 'cu', ('Ref.at', 'chead', ('.var', 'me'))))[0]
SCAN_ST = find(at('cscan')); assert len(SCAN_ST) == 3, SCAN_ST
POP_SCAN, END_SCAN, FIX = SCAN_ST
RETURN = find(lambda i: i == ('.assign', 'more', ('.lit', 0)))[0]
ARM0 = find(lambda i: at('armed')(i) and i[2] == ('.lit', 0)); assert len(ARM0) == 2
POP_DISARM, CAN_DISARM = ARM0
ARM1 = find(lambda i: at('armed')(i) and i[2] == ('.lit', 1))[0]
CAN_PV = find(lambda i: i == ('.load', 'pv', ('Ref.at', 'cprev', ('.var', 'co'))))[0]
CRUN_SET = find(lambda i: i[0] == '.xchg' and i[2][1] == 'crun')
POP_FROM = find(lambda i: i == ('.assign', 'rc', ('.var', 'cu')))[0]
HEADS = find(at('chead')); NEXTS = find(lambda i: at('cnext')(i) and i[1][2] == ('.var', 'pv'))
assert len(HEADS) == 3 and len(NEXTS) == 2
# the unlinking stores: the pass's, then the cancel's
POP_UNLINK = (HEADS[0], NEXTS[0]); CAN_UNLINK = (HEADS[2], NEXTS[1]); SET_LINK = HEADS[1]
MODE = sys.argv[2] if len(sys.argv) > 2 else ''
NCO = 4
NEVER = 18446744073709551615
# a CPU's own steps from the service of its ticket to past the unmask
SET_MAX, CANCEL_MAX, RUN_MAX, TRIP = 25, 25, 39, 13
# the sections: from the spin's exit to the intr_restore
RUN_SEG, SET_SEG, CAN_SEG = (27, 77), (100, 124), (143, 167)
assert all(PROG[hi] == ('.prim', 'intr_restore') for _, hi in (RUN_SEG, SET_SEG, CAN_SEG))

def lockq(c):
    return c['l'].get('cc', 0) if CAN_S[0] <= c['pc'] <= CAN_S[1] + 2 else c['l'].get('me', 0)
def holds(g, c):
    return any(a < c['pc'] <= b and c['l'].get('tk', 0) == G(g, 'cl_owner', lockq(c)) for a, b in SECS)
def popped(c, x):
    """The timer thread has unlinked x and not yet cleared crun."""
    pc = c['pc']; l = c['l']
    if l.get('rc', 0) != x: return False
    return (pc == POP_UNLINK[0] + 1 or POP_UNLINK[1] < pc < END_SCAN or
            (RUN_S[1] <= pc < FN and l.get('due', 0) == 1) or pc in (FN, FN + 1))

def exec1(s, k, v, cnt):
    g, c = s['g'], s['cpu'][k]
    pc = c['pc']
    if pc >= N: return
    ins = PROG[pc]; h = ins[0]; l = c['l']; nxt = pc + 1
    if h == '.assign':
        l[ins[1]] = ev(c, ins[2])
        if MODE == 'nowait' and pc == WAIT: l['again'] = 0
    elif h == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif h == '.store':
        r = ref(c, ins[1]); val = ev(c, ins[2])
        if r[0] == 'armed' and val == 1: cnt['sets'][r[1]] += 1; s['serial'][r[1]] += 1
        if r[0] == 'armed' and val == 0:
            cnt['fires' if pc == POP_DISARM else 'cancels'][r[1]] += 1
        if not (MODE == 'nofix' and pc == FIX): g[r] = val
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v % b if b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h == '.prim':
        if pc == BAD: raise Bad(f'callout_set: cpu {k} finds {l.get("co")} armed')
        if pc == FN:
            co = l.get('rc', 0); me = c['id']
            if G(g, 'dl', co) > G(g, 'ticks', me):
                raise Bad(f'early: cpu {k} runs {co}, deadline {G(g, "dl", co)}, ticks {G(g, "ticks", me)}')
            if G(g, 'armed', co) != 0: raise Bad(f'runs {co} still armed')
            if any(co in lst for lst in lists(g, len(s['cpu'])).values()):
                raise Bad(f'runs {co} still on a list')
            if G(g, 'crun', me) != co: raise Bad(f'runs {co}, crun names {G(g, "crun", me)}')
            if any(a < pc <= b for a, b in SECS): raise Bad(f'runs {co} inside a lock section')
            cnt['ran'] += 1
    else: raise ValueError(ins)
    c['pc'] = nxt

def chain(g, c):
    out = []; x = G(g, 'chead', c)
    while x != 0:
        if x in out or len(out) > NCO: raise Bad(f'list {c} loops: {out} then {x}')
        out.append(x); x = G(g, 'cnext', x)
    return out
def lists(g, n):
    out = {}
    for c in range(n):
        try: out[c] = chain(g, c)
        except Bad: out[c] = []
    return out

def check(s, n, cnt):
    g = s['g']; cpus = s['cpu']
    held = {lockq(c) for c in cpus if holds(g, c)}
    where = {}
    for c in range(n):
        if c in held: continue
        L = chain(g, c)
        for i, x in enumerate(L):
            if x in where: raise Bad(f'{x} on lists {where[x]} and {c}')
            where[x] = c
            if G(g, 'armed', x) != 1: raise Bad(f'{x} on list {c}, not armed')
            if G(g, 'ccpu', x) != c: raise Bad(f'{x} on list {c}, cpu word {G(g, "ccpu", x)}')
            if G(g, 'cprev', x) != (L[i - 1] if i else 0):
                raise Bad(f'list {c}: back link of {x} is {G(g, "cprev", x)} in {L}')
        sc = G(g, 'cscan', c)
        if sc != 0 and sc not in L: raise Bad(f'cursor of {c} at {sc}, off its list {L}')
        A = L[:L.index(sc)] if sc else L
        mn = G(g, 'cmin', c)
        if mn > NEVER: raise Bad(f'hint of {c} above CALLOUT_NEVER')
        for a in A:
            if not (mn <= G(g, 'dl', a) or NEVER <= G(g, 'dl', a)):
                raise Bad(f'hint of {c} is {mn}, {a} behind the cursor is due at {G(g, "dl", a)}')
    for co in range(1, NCO + 1):
        q = G(g, 'ccpu', co)
        if G(g, 'armed', co) == 1 and q not in held and where.get(co) != q:
            raise Bad(f'{co} armed, not on list {q}')
        if not held and cnt['sets'][co] != cnt['fires'][co] + cnt['cancels'][co] + G(g, 'armed', co):
            raise Bad(f'{co}: {cnt["sets"][co]} sets, {cnt["fires"][co]} fires, '
                      f'{cnt["cancels"][co]} cancels, armed {G(g, "armed", co)}')
    for k in range(n):
        c = cpus[k]
        if c['pc'] == CANCEL_DONE:            # callout_cancel has returned
            co = c['l'].get('co', 0)
            if G(g, 'armed', co) != 0: raise Bad(f'cancel of {co} returned, armed')
            if any(co in chain(g, q) for q in range(n) if q not in held):
                raise Bad(f'cancel of {co} returned, on a list')
            for j in range(n):
                if popped(cpus[j], co):
                    raise Bad(f'cancel of {co} returned, cpu {j} is running it')

# The invariant time/callout_inv.lean states, clause by clause, at
# the pcs the listing has today (the asserts below pin them).
assert PASS_START == 28 and SCAN_ST == [52, 66, 149] and FN == 79 and RETURN == 71
assert POP_UNLINK == (54, 56) and CAN_UNLINK == (152, 154) and SET_LINK == 121
assert ARM1 == 117 and ARM0 == [60, 158] and SET_DONE == 125 and CANCEL_DONE == 169

def lq2(c): return c['l'].get('cc', 0) if 135 <= c['pc'] <= 167 else c['l'].get('me', 0)
def in_crit(c): return 27 <= c['pc'] <= 75 or 100 <= c['pc'] <= 122 or 143 <= c['pc'] <= 165
def pop_at(c):
    pc = c['pc']
    return pc == 55 or 57 <= pc <= 65 or (75 <= pc <= 78 and c['l'].get('due', 0) == 1) or pc in (79, 80)
def setting(c, x):
    return c['l'].get('co', 0) == x and ((c['pc'] == 89 and c['l'].get('o', 0) == 0) or 90 <= c['pc'] <= 125)
def cancelling(c, x):
    return c['l'].get('co', 0) == x and ((c['pc'] == 129 and c['l'].get('o', 0) == 1) or 130 <= c['pc'] <= 169)
def off_win(c, x):
    pc = c['pc']; l = c['l']
    return ((pc == 55 or 57 <= pc <= 60) and l.get('rc', 0) == x) or \
           ((pc == 153 or 155 <= pc <= 158) and l.get('co', 0) == x) or (118 <= pc <= 121 and l.get('co', 0) == x)
def scan_at(c): return 29 <= c['pc'] <= 31 or 33 <= c['pc'] <= 52 or c['pc'] == 66
def leaving(c, x):
    pc = c['pc']; l = c['l']
    return (pc in (53, 54, 56) and l.get('rc', 0) == x) or (pc in (150, 151, 152, 154) and l.get('co', 0) == x)
def prev_win(c): return c['pc'] in (55, 57, 58, 153, 155, 156, 120, 121)
def cancel_done(c):
    pc = c['pc']; l = c['l']
    return pc in (159, 160, 169) or ((165 <= pc <= 168 or pc == 133) and l.get('again', 0) == 0) or \
           (pc == 162 and l.get('rn', 0) != l.get('co', 0))
def last0(A): return A[-1] if A else 0
def head0(B): return B[0] if B else 0
def prev_ok(g, p, L):
    for x in L:
        if G(g, 'cprev', x) != p: return False
        p = x
    return True

def check_inv(s, n):
    g = s['g']; cpus = s['cpu']
    def need(cond, msg):
        if not cond: raise Bad('inv: ' + msg)
    def hint(q, a): return G(g, 'cmin', q) <= G(g, 'dl', a) or NEVER <= G(g, 'dl', a)
    Q = {c: chain(g, c) for c in range(n)}                 # a chain at every instant
    onl = {}
    for c in range(n):
        for i, x in enumerate(Q[c]):
            need(x not in onl, f'{x} on two lists'); onl[x] = c
            need(1 <= x <= NCO, f'list {c} holds {x}')
            need(G(g, 'armed', x) == 1 and G(g, 'ccpu', x) == c, f'{x} on list {c}: armed/cpu')
        need(G(g, 'cmin', c) <= NEVER, 'minLe')
        need(prev_ok(g, 0, Q[c]) or any(prev_win(k) and lq2(k) == c for k in cpus), f'prev of list {c}')
        if not any(scan_at(k) and k['id'] == c for k in cpus):
            sc = G(g, 'cscan', c); L = Q[c]
            need(sc == 0 or sc in L, f'scanG: cursor of {c} at {sc}, list {L}')
            A = L[:L.index(sc)] if sc else L
            for a in A:
                need(hint(c, a) or any(leaving(k, a) for k in cpus), f'scanG: hint of {c} above {a}')
    for i in range(n):
        for j in range(i + 1, n):
            need(not (in_crit(cpus[i]) and in_crit(cpus[j]) and lq2(cpus[i]) == lq2(cpus[j])), 'mutex')
    for x in range(1, NCO + 1):
        own = G(g, 'cown', x); need(own in (0, 1, 2), 'cown')
        act = [k for k in range(n) if setting(cpus[k], x) or cancelling(cpus[k], x)]
        need((own == 2) == (len(act) == 1) and len(act) <= 1, f'claim of {x}: cown {own}, actors {act}')
        pop = [k for k in range(n) if pop_at(cpus[k]) and cpus[k]['l'].get('rc', 0) == x]
        need(len(pop) <= 1, f'{x} popped twice')
        if own == 0: need(G(g, 'armed', x) == 0 and not pop, f'{x} free and unarmed, but armed or popped')
        need(G(g, 'armed', x) in (0, 1), 'armed01')
        if G(g, 'armed', x) == 1 and onl.get(x) != G(g, 'ccpu', x):
            need(any(off_win(k, x) for k in cpus), f'{x} armed, off its list, no window')
    for k in range(n):
        c = cpus[k]; pc = c['pc']; l = lambda v: c['l'].get(v, 0); me = c['id']
        nobody = lambda x: not any(pop_at(cj) and cj['l'].get('rc', 0) == x for cj in cpus)
        if 16 <= pc <= 83 or 93 <= pc <= 124: need(l('me') == me, 'me')
        if 87 <= pc <= 170: need(1 <= l('co') <= NCO, 'co in range')
        if pc == 86: need(l('co') < NCO, 'the choice of a callout')
        need(pc not in (102, 103), 'callout_set found its callout armed')
        # the pass
        if 34 <= pc <= 78: need(l('due') in (0, 1), 'due01')
        if scan_at(c):
            L = Q[me]; cu = l('cu')
            need(cu == 0 or cu in L, f'scan: cu {cu} off list {L} at {pc}')
            for a in (L[:L.index(cu)] if cu else L): need(hint(me, a), f'scan: hint above {a} at {pc}')
        if pc == 29: need(l('cu') == G(g, 'chead', me), 'cuHead')
        if 36 <= pc <= 43 or pc in (46, 49) or (pc in (47, 35, 48) and l('due') == 1): need(l('cu') != 0, 'cuNZ')
        if pc == 34 or 36 <= pc <= 45: need(l('due') == 0, 'due0')
        if 37 <= pc <= 41: need(l('rd') == G(g, 'dl', l('cu')), 'rd')
        if pc == 38: need(l('now') == G(g, 'ticks', me), 'now')
        if pc in (46, 49) or (pc in (47, 35, 48) and l('due') == 1):
            need(G(g, 'dl', l('cu')) <= G(g, 'ticks', me), 'isDue')
        if 50 <= pc <= 65 or pop_at(c): need(G(g, 'dl', l('rc')) <= G(g, 'ticks', me), 'isDueR')
        if pc in (40, 41): need(l('mn') == G(g, 'cmin', me), 'mn40')
        if pc == 41: need(l('rd') < l('mn'), 'lower41')
        if pc in (42, 43): need(hint(me, l('cu')), 'hintCu')
        if 50 <= pc <= 52: need(l('rc') == l('cu'), 'rcCu')
        if 50 <= pc <= 54 or pc == 56: need(l('rc') in Q[me] and G(g, 'ccpu', l('rc')) == me, 'rcOn')
        if 51 <= pc <= 54 or pc == 56: need(l('pv') == G(g, 'cprev', l('rc')), 'pPv')
        if 52 <= pc <= 54 or pc == 56: need(l('nx') == G(g, 'cnext', l('rc')), 'pNx')
        if pc in (53, 54, 56): need(G(g, 'cscan', me) != l('rc'), 'pScNe')
        if pc == 54: need(l('pv') == 0, 'pHead')
        if pc == 56: need(l('pv') != 0, 'pMid')
        def window(L, co):
            pv = l('pv'); nx = l('nx')
            need(nx == 0 or nx in L, 'window: nx'); i = L.index(nx) if nx else len(L)
            A, B = L[:i], L[i:]
            need(pv == last0(A) and prev_ok(g, 0, A) and (not B or prev_ok(g, B[0], B[1:])), 'window: prev')
        if pc in (55, 57, 58): window(Q[me], l('rc'))
        if pc == 58: need(l('nx') != 0, 'pNxNZ')
        if 49 <= pc <= 65: need(l('due') == 1, 'dueP')
        if 66 <= pc <= 74: need(l('due') == 0, 'dueN')
        if pop_at(c):
            x = l('rc')
            need(x not in onl and G(g, 'ccpu', x) == me, 'popped: off list, cpu')
            need(G(g, 'armed', x) == (1 if pc <= 60 else 0), 'popped: armed')
            if pc > 61: need(G(g, 'crun', me) == x, 'popped: crun names it')
        if (pc == 67 and l('cu') == 0) or 68 <= pc <= 74:
            need(all(hint(me, a) for a in Q[me]), 'sAll')
        if pc in (69, 70): need(l('mn') == G(g, 'cmin', me), 'eMn')
        if pc in (71, 72): need(all(l('now') < G(g, 'dl', a) for a in Q[me]), 'clean')
        # callout_set
        if setting(c, l('co')) and pc >= 89:
            x = l('co')
            if pc <= 117:
                need(G(g, 'armed', x) == 0 and x not in onl, 'set: unarmed before the store')
                need(nobody(x), 'set: popped')
            if pc == 101: need(l('a') == G(g, 'armed', x), 'sA')
            if pc == 105: need(l('now') == G(g, 'ticks', me), 'sNow')
            if 107 <= pc <= 121: need(G(g, 'dl', x) == l('d'), 'sDl')
            if 110 <= pc <= 117: need(G(g, 'ccpu', x) == me, 'sCc')
            if pc in (111, 112): need(l('mn') == G(g, 'cmin', me), 'sMn')
            if pc == 112: need(l('d') < l('mn'), 'sLow')
            if 113 <= pc <= 121: need(G(g, 'cmin', me) <= l('d'), 'sHint')
            if 115 <= pc <= 121: need(l('cu') == G(g, 'chead', me), 'sCu')
            if 116 <= pc <= 121: need(G(g, 'cnext', x) == l('cu'), 'sLink')
            if 117 <= pc <= 121: need(G(g, 'cprev', x) == 0, 'sPrev0')
            if 118 <= pc <= 121:
                need(G(g, 'armed', x) == 1 and G(g, 'ccpu', x) == me and x not in onl, 'sOff')
            if pc == 119: need(l('cu') != 0, 'sCuNZ')
            if pc in (120, 121): need(prev_ok(g, x, Q[me]), 'sP')
            if pc == 122: need(x in Q[me], 'sOn')
        # callout_cancel
        if cancelling(c, l('co')) and pc >= 130:
            x = l('co'); cc = l('cc')
            if pc >= 132: need(cc == G(g, 'ccpu', x), 'cCc')
            if pc == 144: need(l('a') == G(g, 'armed', x), 'cA')
            if 145 <= pc <= 158: need(G(g, 'armed', x) == 1, 'cArmed')
            if 145 <= pc <= 152 or pc == 154: need(x in Q[cc], 'cOn')
            if 146 <= pc <= 152 or pc == 154: need(l('pv') == G(g, 'cprev', x), 'cPv')
            if 147 <= pc <= 152 or pc == 154: need(l('nx') == G(g, 'cnext', x), 'cNx')
            if pc == 148: need(l('sc') == G(g, 'cscan', cc), 'cSc')
            if pc == 149: need(G(g, 'cscan', cc) == x, 'cScEq')
            if 150 <= pc <= 152 or pc == 154: need(G(g, 'cscan', cc) != x, 'cScNe')
            if pc == 152: need(l('pv') == 0, 'cPvH')
            if pc == 154: need(l('pv') != 0, 'cPvM')
            if pc in (153, 155, 156): window(Q[cc], x)
            if pc == 156: need(l('nx') != 0, 'cNxNZ')
            if pc == 153 or 155 <= pc <= 158: need(x not in onl, 'cOff')
            if 135 <= pc <= 162: need(l('again') == 0, 'cAg')
            if 133 <= pc <= 168: need(l('again') in (0, 1), 'cAg01')
            if pc == 164: need(l('again') == 1, 'cAg1')
            if 161 <= pc <= 164: need(G(g, 'armed', x) == 0, 'cA0')
            if cancel_done(c):
                need(G(g, 'armed', x) == 0 and x not in onl, 'cancDone: disarmed')
                need(nobody(x), 'cancDone: nobody runs it')

# The wait's ranking (time/callout_wait.lean, `MeasW`), checked on the
# run: for a CPU in a lock's spin, its own spin's count plus, over the
# CPUs with tickets for the same lock ahead of its own, the section's
# rank (callout_bound.lean's `rk`) or a spin and a section. No step
# raises it; a step of the CPU whose ticket is the owner's lowers it.
SECTION_MAX = 39 + 13 * 16
def holding(c): return 22 <= c['pc'] <= 75 or 95 <= c['pc'] <= 122 or 138 <= c['pc'] <= 165
def rk(c):
    pc = c['pc']; l = lambda v: c['l'].get(v, 0)
    lp = lambda m: 31 + 13 * max(16 - m, 0)
    if pc <= 34: return 1 + lp(0) + (34 - pc)
    if pc == 35: return 31 if l('due') == 1 else lp(l('n'))
    if pc <= 44: return lp(l('n') + 1) + (48 - pc)
    if pc == 45: return lp(l('n')) + 3
    if pc == 46: return 33
    if pc == 47: return 32 if l('due') == 1 else lp(l('n')) + 1
    if pc <= 77: return 78 - pc
    if pc <= 124: return 125 - pc
    return 168 - pc
def spin(o, c):
    pc = c['pc']; l = lambda v: c['l'].get(v, 0)
    if l('tk') != o: return 6
    if pc in (22, 95, 138): return 2
    if pc in (23, 96, 139): return 1 if l('sv') == l('tk') else 5
    if pc in (24, 97, 140): return 4
    if pc in (25, 98, 141): return 3
    return 2 if l('sv') == l('tk') else 6
def meas_wait(s, k):
    g = s['g']; cpus = s['cpu']; ck = cpus[k]
    if not (holding(ck) and not in_crit(ck)): return None
    q = lq2(ck); t = ck['l'].get('tk', 0); o = G(g, 'cl_owner', q)
    m = spin(o, ck)
    for c in cpus:
        if holding(c) and lq2(c) == q and c['l'].get('tk', 0) < t:
            m += rk(c) if in_crit(c) else spin(o, c) + SECTION_MAX
    return m
def awaited(s, k, i):
    g = s['g']; cpus = s['cpu']
    return holding(cpus[i]) and lq2(cpus[i]) == lq2(cpus[k]) and \
        cpus[i]['l'].get('tk', 0) == G(g, 'cl_owner', lq2(cpus[k]))

def before(s, k, cnt, n):
    """What is checked of a step from the state it is taken in."""
    g = s['g']; c = s['cpu'][k]; pc = c['pc']; l = c['l']; me = c['id']
    gh = s['ghost'][k]
    if pc == CAN_PV:                           # the cancel found its callout armed
        co = l.get('co', 0); L = chain(g, l.get('cc', 0))
        if co not in L: raise Bad(f'cancel: {co} armed, not on list {l.get("cc")}: {L}')
        i = L.index(co)
        if G(g, 'cprev', co) != (L[i - 1] if i else 0): raise Bad(f'cancel: back link of {co}')
        cnt['found'] += 1
    if pc == PASS_START:
        L = chain(g, me); now = G(g, 'ticks', me)
        gh['pass'] = {x: s['serial'][x] for x in L if G(g, 'dl', x) <= now}
        gh['len'] = len(L); gh['secs'] = 0; gh['pops'] = 0
        cnt['passes'] += 1
    if pc == POP_SCAN: gh['pops'] = gh.get('pops', 0) + 1
    if pc == REL[0]: gh['secs'] = gh.get('secs', 0) + 1
    if pc == END_SCAN and l.get('cu', 0) == 0 and 'pass' in gh:   # the pass is whole
        for x, ser in gh['pass'].items():
            if s['serial'][x] == ser and G(g, 'armed', x) == 1:
                raise Bad(f'pass of cpu {k} ended, {x} was listed and due at its start and is still armed')
        B = SYM['CALLOUT_BATCH']
        if gh['secs'] + 1 > gh['len'] // B + gh['pops'] + 1:
            raise Bad(f'pass of cpu {k}: {gh["secs"] + 1} sections, list of {gh["len"]}, '
                      f'{gh["pops"]} due, batch {B}')
        cnt['maxsecs'] = max(cnt['maxsecs'], gh['secs'] + 1)
        if gh['secs'] + 1 > gh['pops'] + 1: cnt['cut'] += 1
        del gh['pass']
    if pc == RETURN:
        now = l.get('now', 0)
        for x in chain(g, me):
            if G(g, 'dl', x) <= now:
                raise Bad(f'callout_run_due returns on cpu {k}: {x} is listed and due ({G(g, "dl", x)} <= {now})')
        cnt['returns'] += 1
    # the masked section's length, in the CPU's own steps: from its
    # first instruction under the lock (callout_bound.lean's `inSeg`)
    # to past the unmask
    for (lo, hi), mx, trip in ((RUN_SEG, RUN_MAX, TRIP), (SET_SEG, SET_MAX, 0), (CAN_SEG, CANCEL_MAX, 0)):
        if lo <= pc <= hi:
            gh['sec'] = 1 if pc == lo else gh.get('sec', 0) + 1
            lim = mx + trip * SYM['CALLOUT_BATCH']
            if gh['sec'] > lim: raise Bad(f'cpu {k}: a section of {gh["sec"]} steps at pc {pc}, limit {lim}')
            key = 'len%d' % lo
            cnt[key] = max(cnt.get(key, 0), gh['sec'])

def one_run(seed, n, steps, cnt):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)],
         'serial': [0] * (NCO + 1), 'ghost': [dict() for _ in range(n)]}
    cnt.update(sets=[0] * (NCO + 1), fires=[0] * (NCO + 1), cancels=[0] * (NCO + 1))
    stall = [0] * n
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        if rnd.random() < 0.004:
            stall[k] = rnd.randrange(30, 400); continue
        try:
            pc = s['cpu'][k]['pc']
            if pc == CANCEL_DONE:
                cnt['removed' if s['cpu'][k]['l'].get('removed') else 'missed'] += 1
            if pc == WAIT: cnt['waited'] += 1
            if pc == FIX: cnt['fixed'] += 1
            before(s, k, cnt, n)
            m0 = [meas_wait(s, j) for j in range(n)]
            aw = [m0[j] is not None and awaited(s, j, k) for j in range(n)]
            exec1(s, k, rnd.randrange(1 << 20), cnt)
            for j in range(n):
                m1 = meas_wait(s, j)
                if m0[j] is None or m1 is None: continue
                if m1 > m0[j] or (aw[j] and m1 >= m0[j]):
                    raise Bad(f'the wait of cpu {j}: rank {m0[j]} to {m1} at a step of cpu {k}, awaited {aw[j]}')
                cnt['waits'] += 1
                cnt['maxwait'] = max(cnt['maxwait'], m0[j])
            check(s, n, cnt)
            if not MODE: check_inv(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} batch {SYM["CALLOUT_BATCH"]} step {step}: {e}')
    cnt['tot_sets'] += sum(cnt['sets']); cnt['tot_fires'] += sum(cnt['fires'])

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    cnt = dict(ran=0, removed=0, missed=0, waited=0, tot_sets=0, tot_fires=0, found=0, passes=0,
               returns=0, fixed=0, cut=0, maxsecs=0, waits=0, maxwait=0)
    for r in range(runs):
        SYM['CALLOUT_BATCH'] = (1, 2, 3, 16)[(r // 4) % 4]
        one_run(4000 + r, 1 + r % 4, 60000, cnt)
    for key in ('ran', 'removed', 'missed', 'waited', 'tot_sets', 'found', 'passes', 'returns', 'fixed', 'cut', 'waits'):
        if cnt[key] == 0: raise Bad(f'no event of kind {key}: the checks are about nothing')
    print(f'{runs} runs, {N} instructions: {cnt["tot_sets"]} callouts armed, {cnt["ran"]} functions run, '
          f'{cnt["removed"]} cancelled, {cnt["missed"]} cancels that found theirs fired, '
          f'{cnt["waited"]} rounds a cancel waited for a function, {cnt["passes"]} passes '
          f'({cnt["cut"]} cut by the batch, {cnt["maxsecs"]} sections at most), '
          f'{cnt["fixed"]} cursors moved on by a cancel, {cnt["returns"]} returns with nothing due; '
          f'longest sections, own steps: run {cnt.get("len27")}, set {cnt.get("len100")}, '
          f'cancel {cnt.get("len143")}; {cnt["waits"]} steps under a lock\'s wait, its rank {cnt["maxwait"]} '
          f'at most: every check held')

if __name__ == '__main__':
    main()
