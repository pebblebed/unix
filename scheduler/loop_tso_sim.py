# Copyright 2026 Pebblebed Management Company, LLC.
# The scheduler loop under x86-TSO on executions (scheduler/loop_tso2.lean;
# HACKING.md: check a statement on executions before proving it). The
# program is scheduler/whole2.lean's, the loop with the real run queue and
# wake list in its calls, read by scheduler/whole2_sim.py's parser. It is
# run on model/Switch.lean's machine, transliterated: a store buffer per
# CPU whose entries are stores and context saves, a switch that leaves
# the buffer where it is and resumes what its own CPU sees.
#
# Beside the machine runs the lagging SC state of the proof: a CPU with
# entries pending has not, there, executed the oldest of them, and makes
# each at its flush. What is checked:
#   - the construction itself: SC memory and contexts are the machine's
#     after every step, and a CPU that catches up (at a drain, or when its
#     buffer empties) is the machine's CPU, every load of its run having
#     read what the machine read;
#   - the hypotheses loop_tso2.lean proves of the SC states (`Stab`,
#     `CStab`, `resume`, `Excl`), on the lagging state after every step;
#   - no_stale_load on the machine: no switch resumes a thread whose save
#     is in another CPU's buffer; and pending_running: a thread whose
#     save is in a buffer is RUNNING (or WAKING) in memory itself;
#   - scheduler/whole2_sim.py's checks (the loop's, the queue's and the
#     list's theorems) on the drained view.
# The events the theorem is about are counted, and a run of the whole
# that saw none of some kind fails. From the repository root:
#   python3 scheduler/loop_tso_sim.py [2] [runs]
import os, random, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# The program: whole2.lean's (the doubly linked level lists). A first
# argument `2` is accepted and means the same: it once chose this
# program over whole.lean's, the first family's, which is gone.
if len(sys.argv) > 1 and sys.argv[1] == '2':
    del sys.argv[1]
import whole2_sim as ws
PROG, N, ev, evc, ref, gget, Bad, SWITCH, ENTRY, L_ = (ws.PROG, ws.N, ws.ev, ws.evc, ws.ref, ws.gget,
                                                       ws.Bad, ws.SWITCH, ws.ENTRY, ws.L_)

PERCPU = ('current', 'pcount', 'prev', 'prevst', 'next', 'idle', 'blk', 'need_resched', 'slice')
DRAINS = ('.fetchAdd', '.cas', '.xchg', '.fence')
ENTERS = ('.store', '.switch', '.ctxinit')

def next_pcs(pc):
    ins = PROG[pc]
    if ins[0] == '.br': return [pc + 1, ins[2]]
    if ins[0] == '.jmp': return [ins[1]]
    if ins[0] == '.switch': return [ENTRY]        # every resumed context is at ENTRY (`resume`)
    return [pc + 1]

def windows():
    """The least set of pcs holding every entering instruction and closed
    under the successors of its non-draining ones."""
    W = {pc for pc in range(N) if PROG[pc][0] in ENTERS}
    work = list(W)
    while work:
        pc = work.pop()
        if pc >= N or PROG[pc][0] in DRAINS:
            continue
        for q in next_pcs(pc):
            if q not in W:
                W.add(q); work.append(q)
    return W
W = windows()

def ranges(S):
    out = []; S = sorted(S)
    for x in S:
        if out and out[-1][1] == x - 1: out[-1][1] = x
        else: out.append([x, x])
    return out

# The insert's stores of each enqueue: from its first store to its release.
INS = set()
for a, b in ws.ENQ:
    first = next(j for j in range(a, b) if PROG[j][0] == '.store')
    INS |= set(range(first, b + 1))
# The pcs of a window from which the switch is reached before a drain.
def before_switch():
    S = {SWITCH}; changed = True
    while changed:
        changed = False
        for pc in W:
            if pc < N and pc not in S and PROG[pc][0] not in DRAINS and PROG[pc][0] != '.switch' \
                    and any(q in S for q in next_pcs(pc)):
                S.add(pc); changed = True
    return S
CS = before_switch()

def stab(s, j, w, x):
    c = s['cpu'][j]
    return (w in PERCPU and x == c['id']) or \
           (c['pc'] in INS and w in ('qhead', 'qtail') and x == L_(c, 'ei'))
def cstab(s, j, t):
    c = s['cpu'][j]
    return c['pc'] in CS and t == L_(c, 'next')

def wref(c):
    ins = PROG[c['pc']] if c['pc'] < N else None
    if ins is None: return None
    if ins[0] == '.store': return ref(c, ins[1])
    if ins[0] in ('.fetchAdd', '.cas', '.xchg'): return ref(c, ins[2])
    return None
def saves(c):
    ins = PROG[c['pc']] if c['pc'] < N else None
    if ins is not None and ins[0] in ('.switch', '.ctxinit'): return ev(c, ins[1])
    return None

def check_hyps(s, n):
    """model/Switch.lean's hypotheses, of an SC state."""
    for i in range(n):
        c = s['cpu'][i]; pc = c['pc']
        if pc >= N: continue
        ins = PROG[pc]
        if ins[0] == '.load' and pc in W and not stab(s, i, *ref(c, ins[2])):
            raise Bad(f'load: cpu {i} pc {pc} loads {ref(c, ins[2])}, not stable')
        if ins[0] == '.switch':
            if not cstab(s, i, ev(c, ins[2])):
                raise Bad(f'cload: cpu {i} resumes {ev(c, ins[2])}, not stable')
            tgt = s['ctx'].get(ev(c, ins[2]))
            if ev(c, ins[2]) != ev(c, ins[1]) and (tgt is None or tgt['pc'] != ENTRY):
                raise Bad(f'resume: cpu {i} resumes {ev(c, ins[2])} at {tgt and tgt["pc"]}')
        r = wref(c); t = saves(c)
        for j in range(n):
            if j == i: continue
            if r is not None and stab(s, j, *r):
                raise Bad(f'apart: cpu {i} pc {pc} writes {r}, stable for cpu {j} at {s["cpu"][j]["pc"]}')
            if t is not None and cstab(s, j, t):
                raise Bad(f'capart: cpu {i} pc {pc} saves {t}, cpu {j} at {s["cpu"][j]["pc"]} resumes it')
            cj = s['cpu'][j]
            if t is not None and cj['pc'] == SWITCH and ev(cj, PROG[SWITCH][2]) == t:
                raise Bad(f'Excl: cpu {i} pc {pc} saves {t}, cpu {j} is about to resume it')

def check_own(s, k, before):
    """`own` and `cown`: across a non-draining step of a window the stable
    sets do not grow."""
    pc0, ei0, nx0 = before
    c = s['cpu'][k]
    if c['pc'] in INS and not (pc0 in INS and ei0 == L_(c, 'ei')):
        raise Bad(f'own: cpu {k} steps {pc0} -> {c["pc"]} into the insert')
    if c['pc'] in CS and not (pc0 in CS and nx0 == L_(c, 'next')):
        raise Bad(f'cown: cpu {k} steps {pc0} -> {c["pc"]} toward the switch')

def sc_step(s, k, v):
    """One SC step of the lagging state, its hypotheses checked."""
    c = s['cpu'][k]; pc = c['pc']
    before = (pc, L_(c, 'ei'), L_(c, 'next'))
    ws.exec1(s, k, v)
    if pc < N and pc in W and PROG[pc][0] not in DRAINS:
        check_own(s, k, before)

def app(g, ctx, e):
    if e[0] == 'st': g[e[1]] = e[2]
    else: ctx[e[1]] = e[2]

def seen_by(F, k):
    """Memory and contexts as CPU k sees them: its buffer over them."""
    g = dict(F['g']); ctx = dict(F['ctx'])
    for e in F['buf'][k]: app(g, ctx, e)
    return g, ctx

def view(F, n):
    g = dict(F['g']); ctx = dict(F['ctx'])
    for k in range(n):
        for e in F['buf'][k]: app(g, ctx, e)
    return {'g': g, 'cpu': F['cpu'], 'ctx': ctx}

def same_cpu(a, b):
    return a['pc'] == b['pc'] and {x: v for x, v in a['l'].items() if v} == \
                                  {x: v for x, v in b['l'].items() if v}
def same_map(a, b):
    return {k: v for k, v in a.items() if v} == {k: v for k, v in b.items() if v}
def same_ctx(a, b):
    return a.keys() == b.keys() and all(same_cpu(a[t], b[t]) for t in a)

class Sim:
    def __init__(self, n, rnd):
        self.n = n; self.rnd = rnd
        mk = lambda: {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
        self.F = mk(); self.F['buf'] = [[] for _ in range(n)]
        self.s = mk()
        self.log = [[] for _ in range(n)]      # the run of each lagging CPU: its choices
        self.ev = dict(switch_pending=0, save_flushed_late=0, forwarded=0, drained=0,
                       replayed=0, flushes=0, maxbuf=0, blocked_pending=0, late=[False] * n)

    def catch_up(self, k, why):
        """Replay CPU k's run in the SC state; it must end at the machine's CPU."""
        s = self.s
        for v in self.log[k]:
            sc_step(s, k, v); self.ev['replayed'] += 1
        self.log[k] = []
        if not same_cpu(s['cpu'][k], self.F['cpu'][k]):
            raise Bad(f'{why}: cpu {k} replays to pc {s["cpu"][k]["pc"]} {s["cpu"][k]["l"]}, '
                      f'the machine is at {self.F["cpu"][k]["pc"]} {self.F["cpu"][k]["l"]}')

    def exec(self, k, v):
        F = self.F; s = self.s; c = F['cpu'][k]; pc = c['pc']; buf = F['buf'][k]
        if pc >= N: return
        ins = PROG[pc]; h = ins[0]
        if h == '.switch':
            a = ev(c, ins[1]); b = ev(c, ins[2])
            for i in range(self.n):
                if i != k and any(e[0] == 'sv' and e[1] == b for e in F['buf'][i]):
                    raise Bad(f'no_stale_load: cpu {k} resumes {b}, its save is in cpu {i}\'s buffer')
            if buf: self.ev['switch_pending'] += 1
            buf.append(('sv', a, {'pc': pc + 1, 'l': dict(c['l'])}))
            _, ctx = seen_by(F, k)
            tgt = ctx.get(b, {'pc': 0, 'l': {}})
            c['pc'] = tgt['pc']; c['l'] = dict(tgt['l'])
            self.log[k].append(v); self.ev['late'][k] = True
        elif h == '.ctxinit':
            buf.append(('sv', ev(c, ins[1]), {'pc': ins[2], 'l': dict(c['l'])}))
            c['pc'] = pc + 1; self.log[k].append(v)
        elif h == '.store':
            buf.append(('st', ref(c, ins[1]), ev(c, ins[2])))
            c['pc'] = pc + 1; self.log[k].append(v)
        elif h in DRAINS:
            if buf: self.ev['drained'] += 1
            self.catch_up(k, 'drain')
            for e in buf: app(F['g'], F['ctx'], e)
            buf.clear(); self.ev['late'][k] = False
            tmp = {'g': F['g'], 'cpu': F['cpu'], 'ctx': F['ctx']}
            ws.exec1(tmp, k, v)
            sc_step(s, k, v)
        else:
            if buf:
                g, _ = seen_by(F, k)
                if h == '.load' and any(e[0] == 'st' and e[1] == ref(c, ins[2]) for e in buf):
                    self.ev['forwarded'] += 1
                tmp = {'g': g, 'cpu': F['cpu'], 'ctx': {}}
                ws.exec1(tmp, k, v)
                self.log[k].append(v)
            else:
                tmp = {'g': F['g'], 'cpu': F['cpu'], 'ctx': F['ctx']}
                ws.exec1(tmp, k, v)
                sc_step(s, k, v)
        self.ev['maxbuf'] = max(self.ev['maxbuf'], len(buf))

    def flush(self, k):
        F = self.F; s = self.s; buf = F['buf'][k]
        if not buf: return
        e = buf.pop(0); app(F['g'], F['ctx'], e); self.ev['flushes'] += 1
        if e[0] == 'sv' and self.ev['late'][k] and e[2]['pc'] == ENTRY:
            self.ev['save_flushed_late'] += 1
        # the SC step of the oldest entry, then the advance to the next
        if PROG[s['cpu'][k]['pc']][0] not in ENTERS:
            raise Bad(f'flush: cpu {k} lags at pc {s["cpu"][k]["pc"]}, which makes no entry')
        sc_step(s, k, self.log[k].pop(0)); self.ev['replayed'] += 1
        while self.log[k] and PROG[s['cpu'][k]['pc']][0] not in ENTERS:
            sc_step(s, k, self.log[k].pop(0)); self.ev['replayed'] += 1
        if not buf:
            self.catch_up(k, 'flush')

    def check(self):
        F = self.F; s = self.s; n = self.n
        if not same_map(s['g'], F['g']):
            d = {k: (s['g'].get(k, 0), F['g'].get(k, 0)) for k in set(s['g']) | set(F['g'])
                 if s['g'].get(k, 0) != F['g'].get(k, 0)}
            raise Bad(f'memory: SC and machine differ at {d}')
        if not same_ctx(s['ctx'], F['ctx']):
            raise Bad('contexts: SC and machine differ')
        for k in range(n):
            if not F['buf'][k] and not same_cpu(s['cpu'][k], F['cpu'][k]):
                raise Bad(f'cpu {k}: nothing pending, SC pc {s["cpu"][k]["pc"]}, machine {F["cpu"][k]["pc"]}')
            if F['buf'][k] and F['cpu'][k]['pc'] not in W:
                raise Bad(f'window: cpu {k} has entries pending at pc {F["cpu"][k]["pc"]}')
        check_hyps(s, n)
        # pending_running: a thread whose save is in a buffer is RUNNING in
        # memory itself (WAKING if its context is being prepared)
        for k in range(n):
            for e in F['buf'][k]:
                if e[0] == 'sv' and gget(F['g'], ('state', e[1])) not in (ws.RUNNING, ws.WAKING):
                    raise Bad(f'pending_running: {e[1]} saved in cpu {k}\'s buffer, '
                              f'state {gget(F["g"], ("state", e[1]))} in memory')
                if e[0] == 'st' and e[1][0] == 'state' and e[2] == ws.BLOCKED:
                    self.ev['blocked_pending'] += 1
        v = view(F, n)
        ws.check(v, n); ws.check_owners(v, n)

def one_run(seed, n, steps):
    rnd = random.Random(seed)
    sim = Sim(n, rnd)
    stall = [0] * n
    slow = [rnd.choice((0.02, 0.2, 0.6)) for _ in range(n)]     # how readily a buffer flushes
    for step in range(steps):
        try:
            k = rnd.randrange(n)
            if rnd.random() < slow[k]:
                sim.flush(k)
            else:
                if stall[k] > 0:
                    stall[k] -= 1; continue
                if rnd.random() < 0.002:
                    stall[k] = rnd.randrange(50, 600); continue
                c = sim.F['cpu'][k]; pc = c['pc']
                v = rnd.randrange(0, 1 << 20)
                if pc < N and PROG[pc][0] == '.choose':
                    v = v % ev(c, PROG[pc][2])
                sim.exec(k, v)
            sim.check()
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step}: {e}')
    return sim.ev

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    tot = {}
    for r in range(runs):
        n = 1 + r % ws.NCPU
        e = one_run(7000 + r, n, 40000)
        for key, val in e.items():
            if key == 'late': continue
            tot[key] = max(tot.get(key, 0), val) if key == 'maxbuf' else tot.get(key, 0) + val
    for key in ('switch_pending', 'save_flushed_late', 'forwarded', 'drained', 'replayed', 'flushes',
                'blocked_pending'):
        if tot[key] == 0:
            raise Bad(f'no event of kind {key} in {runs} runs: the checks are about nothing')
    print(f'windows: {ranges(W)}')
    print(f'insert: {ranges(INS)}  before the switch: {ranges(CS)}')
    print(f'{runs} runs, {N} instructions: {tot["switch_pending"]} switches with entries pending, '
          f'{tot["save_flushed_late"]} saves flushed after the resumed thread ran, '
          f'{tot["forwarded"]} loads from the buffer, {tot["drained"]} drains of a buffer, '
          f'{tot["flushes"]} flushes, a BLOCKED store pending in {tot["blocked_pending"]} states, '
          f'longest buffer {tot["maxbuf"]}: every check held')

if __name__ == '__main__':
    main()
