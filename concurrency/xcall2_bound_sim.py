# Copyright 2026 Pebblebed Management Company, LLC.
# The ranking of grain C2.4 (PLAN.md, row C2) on executions, step by step,
# before it is proved (HACKING.md, recipe 11: "check the ranking on
# executions first"). The machine, the discipline and the two clauses are
# concurrency/xcall2_sim.py's `Bound`: the arrival a clock per CPU,
# ticked by its thread level's steps while its mailbox is not empty and
# its stub idle, the thread level refused once it reads IPI at an
# unmasked pc; the online count at most n.
#
# `mu(i)` is issuer i's ranking while it is in its call (pcs 3 to 51),
# with r = i + 2 its request:
#
#   issuing (pcs 3..29)   issue_rem + (n-1) * WAIT + FIN
#   waiting (pcs 30..51)  sum over the targets t still owed of W(t) + fin
#
# W(t) is what target t has left of r. Held (r on a drain's chain, or at
# its acknowledgement): the holder's walk to r's fetch-and-add. On the
# mailbox: the front (whoever must take the mailbox, and what holds it
# off: a stub's chain taken before r, a masked stretch of the thread
# level, the arrival's clock), the requests ahead of r, a budget H for
# each other initiator j (not i, not t) whose request is not ahead (it may
# yet be pushed ahead: the request is on t's mailbox once, but j may be
# answered, return, and push again), and r's own walk. `fin` is FIN, a
# constant, while anything is owed, and the issuer's own remainder once
# nothing is. The awaited agent is xcall2_sim.py's (`awaited`), the
# least owed target's.
#
# The check, after every step of every run: no step raises mu, a step of
# the awaited agent lowers it, W(t) <= WAIT while waiting, and mu <= CALL
# at the call's first pc. The constants differ from xcall2_sim.py's
# CALL(n), which is a sum budgeted by hand and is not a ranking: there a
# request with a pending link costs 15, here H = 16 (a drainer that read
# PENDING at the spin's jump, pc 40, takes six steps to the run once the
# link is stored, and the linker's store is one more); and the issuer
# that read `done` stale at pc 51 has one step more than its poll from pc
# 31 (FIN = 11 + H (n-1), not 10 + 15 (n-1)); and a drain that took a
# chain before r was pushed may hold the issuer's own earlier request,
# answered, with its two steps to the loop's top still to go (the
# issuer returned and called again meanwhile), so WAIT has 2 more. So
#
#   CALL(n) = ISSUE(n) + (n-1) WAIT(n) + FIN(n)
#   ISSUE(n) = 19 + 14 (n-1)   WAIT(n) = IPI + 2 H (n-2) + 21   FIN(n) = 11 + H (n-1)
#
# In the issue the targets are budgeted at WAIT each and their state is
# not read: what is owed is read only from pc 30, where every link of r
# is stored. The bound is in awaited steps: a step of the issuer's own
# stub, on a request that is not r, is interrupt load on the issuer's
# CPU and is not counted, as for any code.
#
# From the root: python3 -B concurrency/xcall2_bound_sim.py [runs]
import os, random, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import xcall2_sim as S
import xcall_sim as X

L, PENDING, IPI = S.L, S.PENDING, S.IPI
H, PW, ARRIVE, OWN = 16, 4, 5, 8

def ISSUE(n): return 19 + 14 * (n - 1)
def WAIT(n):  return IPI + 2 * H * (n - 2) + 21
def FIN(n):   return 11 + H * (n - 1)
def CALL(n):  return ISSUE(n) + (n - 1) * WAIT(n) + FIN(n)

# ---- a drain's walk

def wq(a, c, n):
    "the walk's pc of agent a, the stub's 55..68 read as the thread level's 34..47; None outside"
    p = c['pc']
    if a < n: return p if 34 <= p <= 47 else None
    return p - 21 if 55 <= p <= 68 else None

def link_pending(g, x, m): return g.get(('next', X.slot(x, m)), 0) == PENDING

def succ(g, cpus, x, m):
    nx = g.get(('next', X.slot(x, m)), 0)
    if nx == PENDING:
        ls = [c for c in cpus if c['pc'] == 23 and L(c, 'r') == x and L(c, 't') == m]
        assert len(ls) == 1
        nx = L(ls[0], 'old')
    return nx

def chain(g, cpus, m, root):
    out = []
    while root != 0:
        assert root not in out
        out.append(root); root = succ(g, cpus, root, m)
    return out

def full(g, x, m): return H if link_pending(g, x, m) else 10

def part(g, c, q, m):
    "what the element in hand costs from walk pc q to the loop's top (35)"
    x = L(c, 'cur'); pend = link_pending(g, x, m); nx1 = L(c, 'nxt') == PENDING
    if q == 35: return full(g, x, m)
    if q == 36: return H - 1 if pend else 9
    if 37 <= q <= 40 and nx1 and pend: return H - 2
    if q == 37: return 12 if nx1 else 8
    if q == 38: return 11
    if q == 39: return 10
    if q == 40: return 13 if nx1 else 9
    return 48 - q                                        # 41..47

def walk(g, cpus, a, n):
    """agent a's walk: the elements it has yet to acknowledge, in order, each
    with what it costs to the loop's top once it is reached, the first one
    from where a stands; and a's position past the last ack (None if it has
    an element in hand)."""
    c = cpus[a]; q = wq(a, c, n); m = L(c, 'm')
    if q is None or q == 34: return None
    cur, nxt = L(c, 'cur'), L(c, 'nxt')
    if q == 35 and cur == 0: return []
    if q in (46, 47):
        root = nxt if q == 46 else cur
        rest = chain(g, cpus, m, root)
        return [(None, 48 - q)] + [(x, full(g, x, m)) for x in rest]
    root = nxt if q == 45 else cur
    rest = chain(g, cpus, m, root)
    if q == 45: rest = [cur] + rest
    assert rest[0] == cur
    return [(cur, part(g, c, q, m))] + [(x, full(g, x, m)) for x in rest[1:]]

def walk_all(g, cpus, a, n):
    "a's walk to its loop's exit: the thread level to pc 49, a stub to pc 0"
    c = cpus[a]
    if a < n and c['pc'] == 48: return 1
    if a >= n and c['pc'] == 69: return 1
    w = walk(g, cpus, a, n)
    return sum(k for _, k in w) + 2

def walk_to(g, cpus, a, n, r):
    "a's walk to and including r's fetch-and-add: r's own part ends two short of the loop's top"
    tot = 0
    for x, k in walk(g, cpus, a, n):
        if x == r: return tot + k - 2
        tot += k
    raise AssertionError('r not in the walk')

def holds(g, cpus, a, n, r):
    w = walk(g, cpus, a, n)
    return w is not None and any(x == r for x, _ in w)

def Uc(c): return (IPI - c + PW if c < IPI else 0) + ARRIVE

# ---- W(t)

def front(b, t):
    "what holds off the taking of t's mailbox, and the taking"
    n, g, cpus = b.n, b.g, b.cpus
    st, th = cpus[n + t], cpus[t]
    sp, tp = st['pc'], th['pc']
    if sp in (1, 2, 54, 55): return {1: 4, 2: 3, 54: 2, 55: 1}[sp]
    if sp != 0: return walk_all(g, cpus, n + t, n) + Uc(0)  # a chain taken before r, then the clock from 0
    c = b.clock[t]
    assert c is not None, 'a mailbox owed with its stub idle and no clock'
    if tp == 34: return 1
    if 35 <= tp <= 48: return walk_all(g, cpus, t, n) + Uc(c)
    if 21 <= tp <= 24: return max(IPI + PW - c, 25 - tp) + ARRIVE
    return Uc(c)

def W(b, i, t):
    n, g, cpus = b.n, b.g, b.cpus
    r = i + 2
    for a in range(2 * n):
        if a % n == t and holds(g, cpus, a, n, r): return walk_to(g, cpus, a, n, r)
    lh = chain(g, cpus, t, g.get(('head', t), 0))
    assert r in lh, ('owed, neither held nor on the mailbox', i, t)
    ahead = lh[:lh.index(r)]
    budget = sum(H for j in range(n) if j not in (i, t) and j + 2 not in ahead)
    return front(b, t) + sum(full(g, x, t) for x in ahead) + budget + OWN

def owed(b, i):
    n, g, cpus = b.n, b.g, b.cpus
    r = i + 2
    out = []
    for t in range(n):
        if g.get(('owe', X.slot(r, t)), 0) == 1 or any(
                cpus[a]['pc'] in (45, 66) and L(cpus[a], 'cur') == r and L(cpus[a], 'm') == t
                for a in range(2 * n)):
            out.append(t)
    return out

# ---- the issuer's own part

def body(i, t): return 4 if t == i else 13

def loop15(i, t, online):
    tot = 0
    while t < online:
        tot += 1 + body(i, t); t += 1
    return tot + 2

def issue_rem(b, i):
    n, c = b.n, b.cpus[i]
    p, t, on = c['pc'], L(c, 't'), L(c, 'online')
    if p <= 13: return (14 - p) + 1 + loop15(i, 0, n)
    if p == 14: return 1 + loop15(i, 0, on)
    if p == 15: return loop15(i, t, on)
    if p == 29: return 1
    if p in (16, 17): return body(i, t) - (p - 16) + loop15(i, t + 1, on)
    if p == 28: return 1 + loop15(i, t, on)              # t is already the next
    return 29 - p + loop15(i, t + 1, on)                 # 18..27, to the next test

def fin_own(b, i):
    "the issuer's remainder with nothing owed"
    n, g, cpus = b.n, b.g, b.cpus
    c = cpus[i]; p = c['pc']
    k, d = L(c, 'k'), L(c, 'd')
    poll = 7 + H * (n - 1)                               # pc 34 on, the chain budgeted
    if p == 30: return 2
    if p == 31: return 1 if d == k else 3 + poll
    if 32 <= p <= 34: return (34 - p) + poll
    if 35 <= p <= 48: return walk_all(g, cpus, i, n) + 4
    if p == 49: return 4
    if p == 50: return 3
    if p == 51: return 2 if d == k else 1 + 3 + poll
    raise AssertionError(p)

def mu(b, i):
    n, c = b.n, b.cpus[i]; p = c['pc']
    if p < 30: return issue_rem(b, i) + (n - 1) * WAIT(n) + FIN(n)
    O = owed(b, i)
    if not O: return fin_own(b, i)
    for t in O:
        assert W(b, i, t) <= WAIT(n), ('W above WAIT', i, t, W(b, i, t), WAIT(n))
    return sum(W(b, i, t) for t in O) + FIN(n)

def awaited(b, i):
    n, g, cpus = b.n, b.g, b.cpus
    p = cpus[i]['pc']
    if p < 30: return i
    O = owed(b, i)
    if not O: return resolve(b, i)
    t = min(O); r = i + 2
    for a in range(2 * n):
        if a % n == t and holds(g, cpus, a, n, r): return resolve(b, a)
    st, th = cpus[n + t], cpus[t]
    if st['pc'] != 0: return resolve(b, n + t)
    if th['pc'] in S.MASKED: return resolve(b, t)
    if b.clock[t] >= IPI: return n + t
    return t

def resolve(b, a):
    n, g, cpus = b.n, b.g, b.cpus
    c = cpus[a]; q = wq(a, c, n)
    if q is not None and 37 <= q <= 40 and L(c, 'nxt') == PENDING and link_pending(g, L(c, 'cur'), L(c, 'm')):
        return L(c, 'cur') - 2
    return a

# ---- the check

class Checked(S.Bound):
    def __init__(self, n):
        super().__init__(n)
        self.drops = 0
        self.top = 0

    def do(self, k, v):
        n = self.n
        before = {i: (mu(self, i), awaited(self, i)) for i in range(n) if 3 <= self.cpus[i]['pc'] <= 51}
        start = self.cpus[k]['pc'] == 3 and k < n
        super().do(k, v)
        for i, (m0, aw) in before.items():
            p = self.cpus[i]['pc']
            if not (3 <= p <= 51): continue
            m1 = mu(self, i)
            assert m1 <= m0, ('raised', i, k, m0, m1, self.cpus[k]['pc'])
            if aw == k:
                assert m1 < m0, ('awaited step did not lower', i, k, m0, m1)
                self.drops += 1
        if start:
            m = mu(self, k)
            assert m <= CALL(n), ('start', m, CALL(n))
            self.top = max(self.top, m)

def run(rng, n, steps):
    b = Checked(n)
    stall = [0] * (2 * n)
    for _ in range(steps):
        al = S.allowed_agents(b.cpus, n, b.clock)
        live = [k for k in al if stall[k] == 0] or al
        for k in range(2 * n):
            if stall[k]: stall[k] -= 1
        k = rng.choice(live)
        c = b.cpus[k]
        if k >= n and c['pc'] == 0 and rng.random() < 0.95: continue
        if rng.random() < 0.01: stall[k] = rng.randrange(20, 200); continue
        if c['pc'] in (23,) and rng.random() < 0.3: stall[k] = rng.randrange(5, 60); continue
        b.do(k, b.val_for(k, rng))
    return b

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    for n in (2, 3, 4):
        drops = calls = longest = 0
        for r in range(runs):
            b = run(random.Random(9000 + 100 * n + r), n, 20000)
            drops += b.drops; calls += len(b.calls)
            longest = max([longest] + b.calls)
            for x in b.calls: assert x <= CALL(n)
        assert calls and drops
        print(f'n = {n}: CALL = {CALL(n)} (IPI = {IPI}); {calls} calls, the ranking held at every '
              f'step ({drops} awaited steps lowered it); longest call {longest} awaited steps')
    print('directed (xcall2_sim.directed2) under the ranking:', directed())

def directed():
    "xcall2_sim.py's hand-built two-CPU call, run with the ranking checked"
    saved = S.Bound
    S.Bound = Checked
    try:
        d = S.directed2()
    finally:
        S.Bound = saved
    assert d <= CALL(2)
    return f'{d} awaited steps, CALL(2) = {CALL(2)}'

if __name__ == '__main__':
    main()
