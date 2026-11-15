# Copyright 2026 Pebblebed Management Company, LLC.
# Callouts on executions (time/callout.lean; HACKING.md: check a
# statement on executions before proving it). The program is read from
# time/callout.lean's progL literal and run by model/Sem.lean's
# semantics, transliterated, on random interleavings of 1 to 4 CPUs,
# a CPU now and then stalled for hundreds of steps. Checked after
# every step, what the proofs are to say:
#   - each CPU's list, when its lock is not held: a chain from the head
#     with no callout twice, sorted by deadline, every member armed and
#     naming this CPU; the lists disjoint; an armed callout on the list
#     its cpu word names;
#   - a function runs (pc FN) only on a callout whose deadline has
#     passed on this CPU's ticks, already off every list and disarmed,
#     named by this CPU's crun, and outside every lock section (it is
#     called after the release and the unmask; PLAN.md, X12a (i));
#   - every arming ends once: sets = fires + cancels + (1 if armed),
#     counted beside the run;
#   - when callout_cancel has returned (the owner's claim still held)
#     the callout is disarmed, on no list, and no CPU has it popped
#     (from the unlink to the clearing of crun, the function's call
#     between): the cancel goes round while crun names its callout,
#     and a run with that wait taken out (`nowait`) fails;
#   - callout_set never finds its callout armed (the panic is dead for
#     an owner that arms only what it knows unarmed).
# The events are counted, and a run of the whole with none of a kind
# fails. From the repository root:  python3 time/callout_sim.py [runs]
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
    if h == '.sym': return e[2]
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

class Bad(Exception): pass

def find(pred): return [i for i, ins in enumerate(PROG) if pred(ins)]
FN = find(lambda i: i == ('.prim', 'callout_fn'))[0]
BAD = find(lambda i: i == ('.prim', 'callout_bad_set'))[0]
# the sections: from each ticket's fetch-add to the release's
ACQ = find(lambda i: i[0] == '.fetchAdd' and i[1] == 'tk')
REL = find(lambda i: i[0] == '.fetchAdd' and i[2][1] == 'cl_owner')
SECS = list(zip(ACQ, REL)); assert len(SECS) == 3, SECS
SET_DONE = find(lambda i: i[0] == '.xchg' and i[3] == ('.lit', 1))[0]
CANCEL_DONE = find(lambda i: i[0] == '.xchg' and i[3] == ('.lit', 0))[0]
# the cancel found its callout at its function and goes round again
WAIT = find(lambda i: i == ('.assign', 'again', ('.lit', 1)))[1]
# `python3 time/callout_sim.py 40 nowait` runs the cancel without the
# wait (it never goes round): the run must fail, or the checks of the
# cancel's synchrony are about nothing.
NOWAIT = len(sys.argv) > 2 and sys.argv[2] == 'nowait'
NCO = 4

def lockq(c):
    """The lock a CPU is at: `cc` in the cancel, `me` elsewhere."""
    return c['l'].get('cc', 0) if SECS[2][0] <= c['pc'] <= SECS[2][1] else c['l'].get('me', 0)
def holds(g, c):
    """Past a ticket's fetch-add with the ticket being served: from the
    spin's exit (or before it, about to pass) to the release."""
    return any(a < c['pc'] <= b and c['l'].get('tk', 0) == G(g, 'cl_owner', lockq(c)) for a, b in SECS)

def exec1(s, k, v, cnt):
    g, c = s['g'], s['cpu'][k]
    pc = c['pc']
    if pc >= N: return
    ins = PROG[pc]; h = ins[0]; l = c['l']; nxt = pc + 1
    if h == '.assign':
        l[ins[1]] = ev(c, ins[2])
        if NOWAIT and pc == WAIT: l['again'] = 0
    elif h == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif h == '.store':
        r = ref(c, ins[1]); val = ev(c, ins[2])
        if r[0] == 'armed' and val == 1: cnt['sets'][r[1]] += 1
        if r[0] == 'armed' and val == 0:
            cnt['fires' if pc < FN else 'cancels'][r[1]] += 1
        g[r] = val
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
            if i and G(g, 'dl', L[i - 1]) > G(g, 'dl', x): raise Bad(f'list {c} not sorted at {x}')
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
                cj = cpus[j]
                if popped(cj, co):
                    raise Bad(f'cancel of {co} returned, cpu {j} is running it')

# The invariant time/callout_inv.lean states, clause by clause, at the
# pcs the listing has today (the asserts below pin them).
assert PROG[40] == ('.store', ('Ref.at', 'chead', ('.var', 'me')), ('.var', 'nx')) and FN == 52
assert PROG[83][1][1] == 'armed' and PROG[97][1][1] == 'chead' and PROG[99][1][1] == 'cnext'
assert PROG[133][1][1] == 'armed' and PROG[103][0] == '.xchg' and PROG[149][0] == '.xchg'

def lq2(c): return c['l'].get('cc', 0) if 113 <= c['pc'] <= 147 else c['l'].get('me', 0)
def in_crit(c): return 29 <= c['pc'] <= 48 or 73 <= c['pc'] <= 100 or 121 <= c['pc'] <= 145
def popped(c, x):
    """The timer thread has unlinked x and not yet cleared crun: under
    the lock to the release (41..45), past it with `due` still 1
    (48..50), at the function (52) and at the clearing exchange (53)."""
    pc = c['pc']
    return c['l'].get('rc', 0) == x and (41 <= pc <= 46 or (48 <= pc <= 51 and c['l'].get('due', 0) == 1)
                                         or pc in (52, 53))
def setting(c, x):
    return c['l'].get('co', 0) == x and ((c['pc'] == 62 and c['l'].get('o', 0) == 0) or 63 <= c['pc'] <= 103)
def cancelling(c, x):
    return c['l'].get('co', 0) == x and ((c['pc'] == 107 and c['l'].get('o', 0) == 1) or 108 <= c['pc'] <= 149)
def last0(A): return A[-1] if A else 0
def head0(B): return B[0] if B else 0

def check_inv(s, n):
    g = s['g']; cpus = s['cpu']
    def need(cond, msg):
        if not cond: raise Bad('inv: ' + msg)
    Q = {c: chain(g, c) for c in range(n)}                 # a chain at every instant
    onl = {}
    for c in range(n):
        for i, x in enumerate(Q[c]):
            need(x not in onl, f'{x} on two lists'); onl[x] = c
            need(1 <= x <= NCO, f'list {c} holds {x}')
            need(G(g, 'armed', x) == 1 and G(g, 'ccpu', x) == c, f'{x} on list {c}: armed/cpu')
            need(i == 0 or G(g, 'dl', Q[c][i - 1]) <= G(g, 'dl', x), f'list {c} unsorted')
    # two CPUs in one lock's section are one
    for i in range(n):
        for j in range(i + 1, n):
            need(not (in_crit(cpus[i]) and in_crit(cpus[j]) and lq2(cpus[i]) == lq2(cpus[j])), 'mutex')
    for x in range(1, NCO + 1):
        own = G(g, 'cown', x); need(own in (0, 1, 2), 'cown')
        act = [k for k in range(n) if setting(cpus[k], x) or cancelling(cpus[k], x)]
        need((own == 2) == (len(act) == 1) and len(act) <= 1, f'claim of {x}: cown {own}, actors {act}')
        pop = [k for k in range(n) if popped(cpus[k], x)]
        need(len(pop) <= 1, f'{x} popped twice')
        if own == 0: need(G(g, 'armed', x) == 0 and not pop, f'{x} free and unarmed, but armed or popped')
        if G(g, 'armed', x) == 1 and x not in onl:
            off = [k for k in range(n) if (cpus[k]['pc'] == 41 and cpus[k]['l'].get('rc') == x) or
                   (cpus[k]['pc'] in (131, 133) and cpus[k]['l'].get('co') == x) or
                   (84 <= cpus[k]['pc'] <= 99 and cpus[k]['pc'] != 98 and cpus[k]['l'].get('co') == x)]
            need(len(off) == 1, f'{x} armed, off its list, windows {off}')
    for k in range(n):
        c = cpus[k]; pc = c['pc']; l = lambda v: c['l'].get(v, 0); me = c['id']
        if 19 <= pc <= 56 or 66 <= pc <= 102: need(l('me') == me, 'me')
        if 60 <= pc <= 150: need(1 <= l('co') <= NCO, 'co in range')
        if pc == 59: need(l('co') < NCO, 'the choice of a callout')
        need(pc not in (75, 76), 'callout_set found its callout armed')
        # the timer thread's pass
        if 30 <= pc <= 40: need(l('rc') == G(g, 'chead', me), 'rc is the head')
        if pc in (32, 33, 34, 36, 39, 40) or (pc in (37, 38) and l('due') == 1): need(l('rc') != 0, 'rc')
        if pc in (33, 34): need(l('rd') == G(g, 'dl', l('rc')), 'rd')
        if pc == 34: need(l('now') == G(g, 'ticks', me), 'now')
        if pc in (36, 39, 40) or popped(c, l('rc')) or (pc in (37, 38) and l('due') == 1):
            need(G(g, 'dl', l('rc')) <= G(g, 'ticks', me), 'due')
        if pc == 40: need(l('nx') == G(g, 'cnext', l('rc')), 'nx')
        if 39 <= pc <= 46: need(l('due') == 1, 'due in the pop')
        if pc == 47: need(l('due') != 1, 'not due at the else arm')
        if 31 <= pc <= 51: need(l('due') in (0, 1), 'due is a flag')
        if popped(c, l('rc')):
            x = l('rc')
            need(x not in onl and G(g, 'ccpu', x) == me, 'popped: off list, cpu')
            need(G(g, 'armed', x) == (1 if pc == 41 else 0), 'popped: armed')
            if pc not in (41, 42): need(G(g, 'crun', me) == x, 'popped: crun names it')
        # callout_set
        if setting(c, l('co')) and pc >= 62:
            x = l('co')
            if pc <= 83:
                need(G(g, 'armed', x) == 0 and x not in onl, 'set: unarmed before the store')
                need(not any(popped(cj, x) for cj in cpus), 'set: popped')
            if 80 <= pc <= 99: need(G(g, 'dl', x) == l('d'), 'set: deadline')
            if pc == 83: need(G(g, 'ccpu', x) == me, 'set: cpu word before the arming store')
            if pc in (88, 89, 92, 93): need(l('go') == 1, 'set walk: go')
            if 87 <= pc <= 94: need(l('go') in (0, 1), 'set walk: go is a flag')
            if 84 <= pc <= 99 and pc != 98:
                need(G(g, 'armed', x) == 1 and G(g, 'ccpu', x) == me and x not in onl, 'set: off window')
            if pc == 78: need(l('now') == G(g, 'ticks', me), 'set: now')
            if 86 <= pc <= 99 and pc != 98:
                L = Q[me]; d = l('d')
                if pc == 93:
                    need(l('cu') == l('pv') and l('pv') in L, 'walk 93')
                    i = L.index(l('pv')) + 1
                else:
                    cu = l('cu'); need(cu == 0 or cu in L, 'walk: cu on the list')
                    i = L.index(cu) if cu else len(L)
                    need(l('pv') == last0(L[:i]), 'walk: pv')
                need(all(G(g, 'dl', a) <= d for a in L[:i]), 'walk: before are due no later')
                if pc in (90, 91) or (pc in (87, 94) and l('go') == 0) or (pc >= 95 and i < len(L)):
                    need(i < len(L) and d < G(g, 'dl', L[i]), 'walk: stopped before a later one')
            if pc in (96, 97, 99): need(G(g, 'cnext', x) == l('cu'), 'set: link')
            if pc == 97: need(l('pv') == 0, 'set: head'); 
            if pc == 99: need(l('pv') != 0, 'set: mid')
            if 100 <= pc <= 100: need(x in Q[me], 'set: on the list at the release')
        # callout_cancel
        if cancelling(c, l('co')) and pc >= 108:
            x = l('co')
            if pc >= 113: need(l('cc') == G(g, 'ccpu', x), 'cancel: cc')
            if pc == 122: need(l('a') == G(g, 'armed', x), 'cancel: a')
            found = pc in (126, 139, 140) and l('go') == 0
            if (123 <= pc <= 133 or pc in (137, 138, 139)) and not found:
                need(G(g, 'armed', x) == 1, 'cancel: armed in the walk')
            if (124 <= pc <= 132 or pc in (137, 138, 139)) and pc != 131 and not found:
                L = Q[l('cc')]; need(x in L, 'cancel: on its list')
                if pc >= 125 and pc != 138:
                    cu = l('cu'); need(cu in L or cu == 0, 'cancel walk: cu')
                    i = L.index(cu) if cu else len(L)
                    need(l('pv') == last0(L[:i]) and x not in L[:i], 'cancel walk: pv, not passed')
                if pc in (128, 129, 130, 132): need(l('cu') == x, 'cancel: found')
                if pc in (129, 130, 132): need(l('nx') == G(g, 'cnext', x), 'cancel: nx')
            if pc in (131, 133): need(x not in onl, 'cancel: unlinked')
            if 111 <= pc <= 148: need(l('again') in (0, 1), 'cancel: again is a flag')
            if 113 <= pc <= 142: need(l('again') == 0, 'cancel: again cleared for the round')
            if pc in (141, 142, 143, 144): need(G(g, 'armed', x) == 0, 'cancel: found disarmed')
            if 134 <= pc <= 136 or pc == 149 or (pc in (139, 126, 140) and l('go') == 0) or \
                    (pc in (145, 146, 147, 148, 111) and l('again') == 0) or (pc == 142 and l('rn') != x):
                need(G(g, 'armed', x) == 0 and x not in onl, 'cancel: disarmed')
                need(not any(popped(cj, x) for cj in cpus), 'cancel: nobody runs it')
            if pc == 140: need(l('go') == 0, 'cancel: walk ends having found it')
            if pc == 136: need(l('go') == 0, 'cancel: found, go cleared')
            if pc == 138: need(l('go') == 1, 'cancel: walking on')

def one_run(seed, n, steps, cnt):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)]}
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
            exec1(s, k, rnd.randrange(1 << 20), cnt)
            check(s, n, cnt)
            check_inv(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step}: {e}')
    cnt['tot_sets'] += sum(cnt['sets']); cnt['tot_fires'] += sum(cnt['fires'])

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    cnt = dict(ran=0, removed=0, missed=0, waited=0, tot_sets=0, tot_fires=0)
    for r in range(runs):
        one_run(4000 + r, 1 + r % 4, 60000, cnt)
    for key in ('ran', 'removed', 'missed', 'waited', 'tot_sets'):
        if cnt[key] == 0: raise Bad(f'no event of kind {key}: the checks are about nothing')
    print(f'{runs} runs, {N} instructions: {cnt["tot_sets"]} callouts armed, {cnt["ran"]} functions run, '
          f'{cnt["removed"]} cancelled, {cnt["missed"]} cancels that found theirs fired, '
          f'{cnt["waited"]} rounds a cancel waited for a function: every check held')

if __name__ == '__main__':
    main()
