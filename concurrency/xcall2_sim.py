# Copyright 2026 Pebblebed Management Company, LLC.
# The cross-call's second family on executions (PLAN.md, row C2, grain
# C2.1; the decision is "Cross-calls, realised", DECIDED 2026-11-12: the
# wait's poll is masked). The program is xcall.lean's with two
# instructions added, both primitives that write nothing:
#
#   33  .prim "intr_off"   after the assignment of `m` (pc 32), before
#                          the drain's exchange (xcall.lean's 33, now 34)
#   48  .prim "intr_on"    where the drain's loop leaves with `cur` empty
#                          (xcall.lean's branch 34 -> 47, now 35 -> 48),
#                          before the pause (xcall.lean's 47, now 49)
#
# so xcall.lean's pcs to 32 are the same, 33 to 46 are one more and 47 on
# two more (70 instructions). The program is built here from xcall.lean's
# prog_eq literal; once concurrency/xcall2.lean is in (grain C2.2), its
# prog_eq literal is read too and must be this program.
#
#   plain   every agent steps at will: every clause of xcall_sim.py's
#           `check` (xcall.lean's Inv) after every step, each agent read
#           at the xcall.lean pc it stands for (the two new pcs stand for
#           the old pc they precede: 33 for 33, 48 for 47).
#   irq     xcall_irq.lean's discipline with the masked set the push
#           window (21..24) and the masked poll (34..48): no drainer
#           waits on a frozen linker; and C2.3's `held_moves`: a request
#           off a mailbox and not yet acknowledged is held by a stub or by
#           a thread level at a masked pc. With the poll open (the first
#           family's masked set) held_moves fails; with the push window
#           open the deadlock of xcall_sim.py is reached.
#   bound   the same discipline with the two clauses of grain C2.4. The
#           arrival: a clock per CPU, running while its mailbox is not
#           empty and its stub idle, ticked by its thread level's steps
#           (masked or not), reset when the stub starts; once it reads IPI
#           and the CPU is unmasked the thread level may not step, so the
#           stub is the CPU's only move. The online count: at most the
#           CPUs that exist. A call (pc 3 to pc 52) is measured in awaited
#           steps (HACKING.md, recipe 11): the issuer while it issues and
#           once everything is acknowledged; else, for the least target
#           still owed, whoever holds the request (a stub, or a masked
#           thread level), or with it still on the mailbox the running
#           stub, the stub once the clock has run out, else the thread
#           level; and the linker for a holder spinning on a pending link.
#           Every call is asserted within CALL(n) (`expr`), and the longest
#           seen is printed for 2, 3 and 4 CPUs with the seed of the run.
#
# CALL(n) is a ranking's sum, each wait budgeted at its worst: n - 1
# pushes; per target a stub that took a chain without the request (n - 2
# requests), the arrival (IPI and the push window, the one masked stretch
# that can hold a stub off without taking the mailbox: the poll's
# exchange takes it), the stub's chain to the request (n - 2 ahead of
# it); the issuer's own last poll (n - 1). Every request is costed with a
# pending link. It is not attained: a pusher parked on its link is parked
# on one chain at a time, so not every chain can have every link pending.
# `directed2` builds the longest two-CPU call by hand, CALL(2) - 5: with
# two CPUs the push window that holds stub 1 off is thread level 1's push
# to CPU 0, so its request on the issuer's mailbox has its link stored by
# the last poll. Random runs come nowhere near for 3 and 4 CPUs.
#
# Keep it in step with xcall_sim.py and the Lean. From the root:
#   python3 -B concurrency/xcall2_sim.py [runs]
import os, random, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import xcall_sim as X

STRIDE, PENDING = X.STRIDE, X.PENDING
L = X.L

# ---- the program

def pos(o):   return o + (o >= 33) + (o >= 47)      # where xcall.lean's instruction o lands
def label(o): return o + (o > 33) + (o > 47)        # where a jump to o lands: 47 -> the intr_on

def build():
    out = []
    for o, ins in enumerate(X.PROG):
        if o == 33: out.append(('.prim', 'intr_off'))
        if o == 47: out.append(('.prim', 'intr_on'))
        h = ins[0]
        if h == '.br': ins = (h, ins[1], label(ins[2]))
        elif h == '.jmp': ins = (h, label(ins[1]))
        assert len(out) == pos(o)
        out.append(ins)
    return out

PROG = build()
N = len(PROG)
assert N == 70
assert PROG[32] == ('.assign', 'm', ('.cpu',)) and PROG[34][0] == '.xchg'
assert PROG[35] == ('.br', ('.ne', ('.var', 'cur'), ('.sym', 'XCALL_NONE', 0)), 48)
assert PROG[49] == ('.prim', 'pause')

LEAN2 = os.path.join(HERE, 'xcall2.lean')
if os.path.exists(LEAN2):
    _src = X.SRC
    X.SRC = LEAN2
    assert X.load_prog() == PROG, 'xcall2.lean: prog_eq is not the program built here'
    X.SRC = _src

def old(p):
    "the xcall.lean pc that pc p of the new program stands for"
    if p <= 33: return p
    if p <= 47: return p - 1
    if p == 48: return 47
    return p - 2

PUSH_WIN = (21, 22, 23, 24)                   # after intr_off (20), to the intr_on (24)
POLL = tuple(range(34, 49))                   # after intr_off (33), to the intr_on (48)
MASKED = PUSH_WIN + POLL
DRAIN_T = range(35, 48)                       # a thread level with a chain: xcall.lean's 34..46
DRAIN_S = range(56, 69)                       # a stub with a chain: xcall.lean's 54..66
SPIN = (37, 38, 39, 40, 58, 59, 60, 61)       # on a pending link
HOLD = (45, 66)                               # between the store of owe and the fetch-and-add
END = 52                                      # the call has returned (preempt_enable)
assert all(PROG[p] == ('.prim', 'preempt_enable') for p in (END,))
assert all(PROG[p][0] == '.fetchAdd' for p in HOLD)

def step(g, c, val):
    "model/Sem.lean's step, as xcall_sim.py's, on this program"
    ins = PROG[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    ev = X.ev
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = g.get(X.ref(c, ins[2]), 0)
    elif h == '.store': g[X.ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        k = X.ref(c, ins[2]); o = g.get(k, 0); g[k] = o + ev(c, ins[3])
        if ins[1] != '_': l[ins[1]] = o
    elif h == '.xchg':
        k = X.ref(c, ins[2]); o = g.get(k, 0); g[k] = ev(c, ins[3]); l[ins[1]] = o
    elif h == '.choose': l[ins[1]] = val if val < ev(c, ins[2]) else 0
    elif h == '.br': nxt = c['pc'] + 1 if X.evc(c, ins[1]) else ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h == '.prim': pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def check(g, cpus, nmail):
    "every clause of xcall_sim.py, each agent at the old pc it stands for"
    X.check(g, [{'pc': old(c['pc']), 'id': c['id'], 'l': c['l']} for c in cpus], nmail)

def held(g, cpus, c):
    "the requests agent c has taken off its mailbox and not acknowledged"
    v = {'pc': old(c['pc']), 'id': c['id'], 'l': c['l']}
    vs = [{'pc': old(d['pc']), 'id': d['id'], 'l': d['l']} for d in cpus]
    out = X.chain(g, vs, L(c, 'm'), X.droot(v), 'held') if X.droot(v) else []
    if c['pc'] in HOLD: out = [L(c, 'cur')] + out
    return out

def held_moves(g, cpus, n):
    "C2.3's statement: a held request's holder is a stub, or a masked thread level"
    for k, c in enumerate(cpus):
        if held(g, cpus, c):
            assert k >= n or c['pc'] in MASKED, ('held_moves', k, c['pc'], held(g, cpus, c))

def fresh(n):
    return {}, [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]

def run_plain(rng, n, steps):
    g, cpus = fresh(n)
    stall = {}
    for _ in range(steps):
        k = rng.randrange(n)
        if stall.get(k, 0) > 0:
            stall[k] -= 1; continue
        if rng.random() < 0.002: stall[k] = rng.randrange(300)
        step(g, cpus[k], rng.randrange(n + 1))
        check(g, cpus, n + 1)

def frozen_linker(g, cpus, n):
    for d in cpus:
        if d['pc'] in SPIN:
            cur, m = L(d, 'cur'), L(d, 'm')
            if g.get(('next', X.slot(cur, m)), 0) == PENDING:
                lk = cur - 2
                assert cpus[lk]['pc'] == 23, 'pending without a linker'
                if cpus[n + lk]['pc'] != 0: return True
    return False

def held_bad(g, cpus, n, masked):
    "the states where held_moves fails, with `masked` the masked set"
    return sum(1 for k, c in enumerate(cpus)
               if k < n and c['pc'] not in masked and held(g, cpus, c))

def run_irq(rng, n, steps, masked):
    """xcall_sim.py's run_irq on this program. Returns the step at which a
    stub waits on a frozen linker or None, the agent-states holding a
    request, and those where the holder is a thread level at an unmasked
    pc (held_moves failing; asserted none when everything is masked)."""
    g, cpus = fresh(2 * n)
    held_seen = bad = 0
    for s in range(steps):
        allowed = []
        for c in range(n):
            thr, stub = cpus[c], cpus[n + c]
            if stub['pc'] == 0:
                allowed.append(c)
                if thr['pc'] not in masked: allowed.append(n + c)
            else:
                allowed.append(n + c)
        k = rng.choice(allowed)
        c = cpus[k]
        val = rng.randrange(n + 1)
        if k < n:
            if c['pc'] == 1: val = 0
        else:
            if c['pc'] == 1: val = 1
            if c['pc'] == 54: val = k - n
            if c['pc'] == 0 and rng.random() < 0.9: continue
        step(g, c, val)
        if frozen_linker(g, cpus, n): return s, held_seen, bad
        held_seen += sum(1 for k in range(n) if held(g, cpus, cpus[k]))
        bad += held_bad(g, cpus, n, masked)
        if masked == MASKED: assert bad == 0, 'held_moves'
    return None, held_seen, bad

# ---- the bound

IPI = 12      # the interrupt's arrival, in steps of the CPU's thread level (a symbol in the Lean)

# CALL(n), in awaited steps; each term is a stretch of the program, counted by
# hand from PROG and printed beside its pcs by `terms` below.
def ISSUE(n):  return 19 + 14 * (n - 1)       # pcs 3..29: the stores, n - 1 pushes, one skip, run_self
H = 15                                        # a request on a chain, its link pending: 10 + 4 + the linker's 1
H_LAST = 7                                    # the request waited for, to its fetch-and-add (its link is stored)
STUB_REST = lambda n: 2 + H * (n - 2)         # a stub that took a chain without it: n - 2 requests, the exit
ARRIVE = 5                                    # a stub's start to its exchange: pcs 0, 1, 2, 54, 55
def WAIT(n):  return STUB_REST(n) + IPI + len(PUSH_WIN) + ARRIVE + 1 + H * (n - 2) + H_LAST
def FINAL(n): return 10 + H * (n - 1)         # all acknowledged: the issuer's own masked poll, n - 1 requests
def CALL(n):  return ISSUE(n) + (n - 1) * WAIT(n) + FINAL(n)

def expr():
    return ('CALL(n) = ISSUE(n) + (n-1) * WAIT(n) + FINAL(n), where\n'
            '  ISSUE(n) = 19 + 14 (n-1)                      (pcs 3..29: n-1 pushes, one window each)\n'
            '  WAIT(n)  = STUB_REST(n) + IPI + PUSH_WIN + ARRIVE + 1 + H (n-2) + H_LAST\n'
            '           = IPI + 30 (n-2) + 19                (per target: a stub without it ends,\n'
            '                                                 the arrival, the target\'s masked stretch,\n'
            '                                                 its chain of one request per initiator)\n'
            '  FINAL(n) = 10 + 15 (n-1)                      (the issuer\'s own masked poll)\n'
            '  H = 15 (a request whose link is pending), H_LAST = 7, PUSH_WIN = 4, ARRIVE = 5')

def masked_thread(cpus, t): return cpus[t]['pc'] in MASKED

def holder(g, cpus, r, t):
    for a, c in enumerate(cpus):
        if L(c, 'm') == t and r in held(g, cpus, c): return a
    return None

def resolve(g, cpus, a):
    "an agent spinning on a pending link waits on the linker"
    c = cpus[a]
    if c['pc'] in SPIN and L(c, 'nxt') == PENDING:
        cur, m = L(c, 'cur'), L(c, 'm')
        if g.get(('next', X.slot(cur, m)), 0) == PENDING:
            return cur - 2
    return a

def awaited(g, cpus, n, clock, i):
    """Whom issuer i waits on: itself while it issues and once all is
    acknowledged; otherwise, for the least target t still owed, the agent
    that holds its request, or (still on the mailbox) the stub if it runs,
    the stub if the clock has run out on an unmasked CPU, else the thread
    level of t."""
    c = cpus[i]; p = c['pc']; r = i + 2
    if p < 30: return i
    owed = [t for t in range(n) if g.get(('owe', X.slot(r, t)), 0) == 1
            or holder(g, cpus, r, t) is not None]
    if not owed: return resolve(g, cpus, i)
    t = min(owed)
    a = holder(g, cpus, r, t)
    if a is None:
        if cpus[n + t]['pc'] != 0: a = n + t
        elif clock[t] is not None and clock[t] >= IPI and not masked_thread(cpus, t): a = n + t
        else: a = t
    return resolve(g, cpus, a)

def allowed_agents(cpus, n, clock):
    out = []
    for c in range(n):
        thr, stub = cpus[c], cpus[n + c]
        if stub['pc'] != 0: out.append(n + c); continue
        forced = clock[c] is not None and clock[c] >= IPI and thr['pc'] not in MASKED
        if not forced: out.append(c)
        if thr['pc'] not in MASKED: out.append(n + c)
    return out

class Bound:
    def __init__(self, n):
        self.n = n
        self.g, self.cpus = fresh(2 * n)
        self.clock = [None] * n
        self.cnt = [None] * n
        self.calls = []                     # (awaited steps, targets)

    def val_for(self, k, rng, online=None, inset=None):
        c = self.cpus[k]; n = self.n; p = c['pc']
        if k >= n:
            return {1: 1, 54: k - n}.get(p, 0)
        if p == 1: return 0
        if p == 13: return online if online is not None else rng.randrange(1, n + 1)
        if p == 16: return inset if inset is not None else rng.randrange(2)
        return rng.randrange(n + 1)

    def do(self, k, v):
        n, g, cpus = self.n, self.g, self.cpus
        assert k in allowed_agents(cpus, n, self.clock), ('refused by the discipline', k, cpus[k]['pc'])
        aw = [awaited(g, cpus, n, self.clock, i) if self.cnt[i] is not None else None
              for i in range(n)]
        p = cpus[k]['pc']
        if k < n and p == 3: self.cnt[k] = 0; aw[k] = k
        ticks = [t for t in range(n) if self.clock[t] is not None and k == t]
        step(g, cpus[k], v)
        for t in ticks: self.clock[t] += 1
        for i in range(n):
            if self.cnt[i] is not None and aw[i] == k: self.cnt[i] += 1
            if self.cnt[i] is not None and cpus[i]['pc'] == END:
                self.calls.append(self.cnt[i])
                assert self.cnt[i] <= CALL(n), ('bound', n, self.cnt[i], CALL(n))
                self.cnt[i] = None
        for t in range(n):
            busy = g.get(('head', t), 0) != 0 and cpus[n + t]['pc'] == 0
            if not busy: self.clock[t] = None
            elif self.clock[t] is None: self.clock[t] = 0
        held_moves(g, cpus, n)

def run_bound(rng, n, steps):
    b = Bound(n)
    stall = [0] * (2 * n)
    for _ in range(steps):
        al = allowed_agents(b.cpus, n, b.clock)
        live = [k for k in al if stall[k] == 0] or al
        for k in range(2 * n):
            if stall[k]: stall[k] -= 1
        k = rng.choice(live)
        c = b.cpus[k]
        if k >= n and c['pc'] == 0 and rng.random() < 0.95: continue
        if rng.random() < 0.01: stall[k] = rng.randrange(20, 200); continue
        if c['pc'] in (23,) and rng.random() < 0.3: stall[k] = rng.randrange(5, 60); continue
        b.do(k, b.val_for(k, rng))
    return b.calls

# ---- the longest call built by hand, two CPUs

def directed2():
    """CALL(2) less one pending link, built step by step. Stub 1 has taken
    its empty mailbox when issuer 0 pushes; issuer 0 waits with a stale
    `done` at its branch (31); stub 1 ends; thread level 1 runs IPI steps,
    the last its intr_off, then its push window (to 0); stub 1 arrives,
    takes r and acknowledges it; issuer 0's last poll drains thread level
    1's request. With two CPUs that request's link is stored by then: the
    one masked stretch that can delay stub 1 is thread level 1's push to
    0, so CALL(2)'s last H is 5 more than any run can take."""
    n = 2; b = Bound(n); cpus = b.cpus
    def run(k, until, val):
        cnt = 0
        while not until(cpus[k]):
            b.do(k, val(cpus[k])); cnt += 1
            assert cnt < 1000, ('stuck', k, cpus[k]['pc'])
    issue = lambda c: {1: 0, 13: n, 16: 1}.get(c['pc'], 0)
    stub = lambda k: (lambda c: {1: 1, 54: k - n}.get(c['pc'], 0))
    run(1, lambda c: c['pc'] == 20 - (IPI - 1), issue)       # thread level 1, IPI - 1 steps before its intr_off
    run(3, lambda c: c['pc'] == 56, stub(3))                 # stub 1 takes an empty mailbox
    run(0, lambda c: c['pc'] == 30, issue)                   # issuer 0: ISSUE(2)
    assert b.cnt[0] == ISSUE(n)
    run(0, lambda c: c['pc'] == 31, issue)                   # its load of done, stale (not awaited)
    run(3, lambda c: c['pc'] == 0, stub(3))                  # stub 1 ends
    assert b.clock[1] == 0
    run(1, lambda c: c['pc'] == 25, issue)                   # IPI steps, then the push window
    assert b.clock[1] == IPI + len(PUSH_WIN) and 1 not in allowed_agents(cpus, n, b.clock)
    run(3, lambda c: c['pc'] == 67, stub(3))                 # stub 1 arrives, acknowledges r
    assert b.g[('done', 2)] == 1
    run(0, lambda c: c['pc'] == END, issue)                  # issuer 0's last poll, and return
    return b.calls[-1]

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(20261112)
    for i in range(runs):
        run_plain(rng, rng.randrange(2, 6), 6000)
    print(f'plain: {runs} runs, every clause of xcall_sim.py held after every step')
    seen = 0
    for i in range(runs):
        n = rng.randrange(2, 5)
        f, h, _ = run_irq(rng, n, 40000, masked=MASKED)
        assert f is None, 'masked: a frozen linker'
        seen += h
    assert seen, 'held_moves was of nothing'
    print(f'irq, push window and poll masked: {runs} runs, no drainer waited on a frozen linker; '
          f'held_moves held in every state ({seen} thread-level states holding a request)')
    bad = 0
    for i in range(runs):
        n = rng.randrange(2, 5)
        _, _, b = run_irq(rng, n, 40000, masked=PUSH_WIN)
        bad += b
    assert bad, 'poll open: expected held_moves to fail'
    print(f'irq, poll open (the first family): held_moves failed in {bad} states')
    found = []
    for i in range(runs * 5):
        n = rng.randrange(2, 5)
        f, _, _ = run_irq(rng, n, 40000, masked=POLL)
        if f is not None: found.append(f)
    assert found, 'window open: expected the deadlock'
    print(f'irq, push window open: {len(found)} of {runs * 5} runs reached a stub waiting on a '
          f'frozen linker, the first after {min(found)} steps')
    print(expr())
    for n in (2, 3, 4):
        best, at = 0, None
        for r in range(runs):
            seed = 7000 + 100 * n + r
            calls = run_bound(random.Random(seed), n, 60000)
            assert calls, 'no call returned'
            m = max(calls)
            if m > best: best, at = m, seed
        print(f'n = {n}: CALL = {CALL(n)} (IPI = {IPI}); longest seen {best} awaited steps, '
              f'run seed {at} (run_bound(random.Random({at}), {n}, 60000))')
    d = directed2()
    assert d <= CALL(2)
    print(f'n = 2, built by hand (directed2): {d} awaited steps, CALL(2) - {CALL(2) - d}')

if __name__ == '__main__':
    main()
