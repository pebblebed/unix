# Copyright 2026 Pebblebed Management Company, LLC.
# The kick's rounds (PLAN.md, X12a (ii); X11c's (3)(a);
# scheduler/INVARIANTS.md, "The kick's rounds"): schedules of
# scheduler/sleepq.lean's program on which a requeue races one
# sleepq_kick, and a count of the kick's rounds on random runs.
#
# Before 2026-11-15 a requeue moved a marked thread like any other,
# and one kick went round its loop once for every requeue that moved
# its thread between the kick's read of the index and its lock: as
# many rounds as asked (this file as it was, two thousand of them).
# A requeue now ends the wait of a thread whose mark is set
# (dequeue_wake with the mark it found) where it moved it. So while
# the kicked thread's mark stays set, which is until its next wait
# begins, the thread's index changes at most three times: its own
# publication, one move by a requeue that read the mark before the
# kick set it, and one dequeue. The kick's loop goes round (takes a
# lock and finds the index changed) at most KICK_ROUNDS_MAX = 2
# times.
#
# The schedules, each with every clause of the invariant checked
# after every step (sleepq_sim.py's):
#   A  the old attack: the kick reads the index; a requeue runs whole,
#      again and again. The first finds the mark and wakes the
#      thread; the rest find nobody. One round.
#   B  a requeue reads the mark clear, the kick then sets it and reads
#      the index, the requeue moves the thread, the kick goes round
#      once and finds it. One round.
#   C  as B, and a waker takes the thread off between the kick's
#      second read and its lock. Two rounds: the most there are.
#   D  what the count is not: as A's start, but a waker ends the wait
#      and the thread waits again before the kick looks; the new wait
#      clears the mark, requeues move the thread freely, and the kick
#      goes round once a requeue (five of five). So the count is from
#      the kick's compare-and-swap to the first clearing of its
#      thread's mark after it, not between two clearings.
# And on random runs: no kick goes round more than twice from its
# compare-and-swap to the first clearing of its thread's mark (the
# store at a wait's start). A timeout's kick never meets a clearing:
# its wait cancels the callout, and callout_cancel returns only when
# the function has (time/callout_thm.lean, cancel_sync).
# The ranking (sleepq_kick.lean, `mu`; scheduler/INVARIANTS.md, "The
# kick's rounds") is checked after every step of every run above,
# for every CPU as the kick and every thread: while the thread's mark
# is set no step raises it but the thread's own clearing, a round
# lowers it, and its changes term is at most KICK_ROUNDS_MAX. B's and
# C's values are printed from the kick's CAS on (--trace: each step).
# From the repository root:
#   python3 scheduler/sleepq_kick_sim.py [requeues] [--trace]
import os, random, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sleepq_sim as S

KICK_ROUNDS_MAX = 2
P = S.PROG
def find(pred): return [i for i, ins in enumerate(P) if pred(ins)]
# the kick: its compare-and-swap of the mark, its first read of the
# index, the read under the lock, and the read that begins a new round
CAS = find(lambda i: i[0] == '.cas' and i[1] == 'old')[0]
READ0 = CAS + 1
assert P[READ0] == ('.load', 'i', ('Ref.at', 'sqi', ('.var', 'kt')))
RETRY = find(lambda i: i == ('.load', 'i', ('Ref.at', 'sqi', ('.var', 'kt'))))[1]
# the requeue: its read of the mark, and the two arms after it
RQ_MARK = find(lambda i: i == ('.load', 'mk', ('Ref.at', 'mark', ('.var', 'nc'))))[0]
# a wait's clearing of its own mark
CLEAR = find(lambda i: i == ('.store', ('Ref.at', 'mark', ('.var', 't')), ('.lit', 0)))[0]
TOP = 2          # the test loop's head, between operations

# The ranking (scheduler/sleepq_kick.lean, `mu`), of a kick on CPU K
# for thread t: the changes left to t's lock index, `chg`, plus 1
# while K holds a stale read of it, `stale`. No step raises it while
# t's mark is set but t's own clearing of its mark; K's round lowers
# it; and `chg` is at most KICK_ROUNDS_MAX in every state.
RQ_IN = 256      # a requeue's test of the mark it read
RQ_MV = 303      # its exchange of the moved thread's index
def chg(g, cpus, t):
    m = 1 if S.g_(g, 'sqi', t) != 0 else 0
    for c in cpus:
        p = c['pc']; L = c['l'].get
        if c['id'] + 1 == t and CLEAR + 1 <= p <= 47: m += 2
        if ((p == RQ_IN and L('mk', 0) == 0) or 278 <= p <= RQ_MV) and L('nc', 0) == t \
           and L('i', 0) != L('j', 0): m += 1
    return m
def stale(g, c, t):
    p = c['pc']; L = c['l'].get
    if L('kt', 0) != t: return 0
    if (325 <= p <= 333 or p == 361) and L('i', 0) != S.g_(g, 'sqi', t): return 1
    if p == 334 and L('i2', 0) != L('i', 0): return 1
    return 1 if 358 <= p <= 360 else 0
def mu(g, cpus, K, t): return chg(g, cpus, t) + stale(g, cpus[K], t)
MU = {'checked': 0, 'rounds': 0, 'clearings': 0}

class World:
    def __init__(self, n, trace=None):
        self.g = {}; self.cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]; self.steps = 0
        self.trace = trace
    def step(self, k, pick):
        c = self.cpus[k]; ins = P[c['pc']]; pc = c['pc']
        v = pick(c, ins[1]) if ins[0] == '.choose' else 0
        n = len(self.cpus); ts = range(1, S.NTH + 1)
        before = {(K, t): mu(self.g, self.cpus, K, t) for K in range(n) for t in ts}
        marked = {t: S.g_(self.g, 'mark', t) != 0 for t in ts}
        rnd = {t: pc == RETRY and S.L_(c, 'kt') == t for t in ts}
        S.exec1(self.g, c, v); S.check(self.g, self.cpus); self.steps += 1
        for t in ts:
            assert chg(self.g, self.cpus, t) <= KICK_ROUNDS_MAX, 'chg above the bound'
            clearing = pc == CLEAR and c['id'] + 1 == t
            if clearing: MU['clearings'] += 1
            if not marked[t] or clearing: continue
            assert S.g_(self.g, 'mark', t) != 0, 'a mark cleared but by its wait'
            for K in range(n):
                a = mu(self.g, self.cpus, K, t); MU['checked'] += 1
                assert a <= before[(K, t)], f'mu rose: cpu {k} pc {pc}, kick {K} thread {t}'
                if K == k and rnd[t]:
                    assert a < before[(K, t)], f'a round at pc {pc} did not lower mu'
                    MU['rounds'] += 1
        if self.trace is not None:
            self.trace.append((k, pc, mu(self.g, self.cpus, 1, 1)))
    def until(self, k, pick, cond, limit=3000):
        n = 0
        while not cond():
            self.step(k, pick); n += 1
            assert n < limit, 'a CPU did not get where the schedule needs it'
    def sqi(self): return S.g_(self.g, 'sqi', 1)
    def top(self, k, pick):
        """To the test loop's head (past the CPU's prologue)."""
        self.until(k, pick, lambda: self.cpus[k]['pc'] == TOP)
    def one_op(self, k, pick):
        """One whole operation of CPU k."""
        self.top(k, pick); self.step(k, pick); self.top(k, pick)

def sleeper(c, x):
    return {'op': 0, 'c.a': 0, 'c.b': 0, 'word': 0, 'uaddr': 0, 'expected': 0, 'ticks': 0, 'flags': 1}.get(x, 0)
def kicker(c, x): return {'op': 3, 'kt': 0, 'kr': 0}.get(x, 0)
def waker(c, x): return {'op': 1, 'c.a': 1, 'c.b': 0, 'n': 1}.get(x, 0)

def asleep(w):
    """CPU 0's thread waits on channel (0, 0) and is blocked."""
    w.until(0, sleeper, lambda: w.sqi() != 0 and S.g_(w.g, 'state', 1) == S.BLOCKED and w.cpus[0]['pc'] == 82)

def requeuer(w):
    def pick(c, x):
        a = S.g_(w.g, 'wca', 1); b = S.g_(w.g, 'wcb', 1)
        return {'op': 2, 'c.a': a, 'c.b': b, 'd.a': 1 - a, 'd.b': b, 'nwake': 0, 'nmove': 1}.get(x, 0)
    return pick

def kick_to_end(w):
    """Run the kick to its end; its rounds."""
    rounds = 0; n = 0
    while w.cpus[1]['pc'] != TOP:
        pc = w.cpus[1]['pc']
        w.step(1, kicker); n += 1
        if pc == RETRY: rounds += 1
        assert n < 400, 'the kick did not end'
    return rounds

def schedule_a(tries):
    w = World(3); asleep(w)
    w.until(1, kicker, lambda: w.cpus[1]['pc'] == READ0 + 1)        # mark set, index read
    assert S.g_(w.g, 'mark', 1) != 0 and w.cpus[1]['l']['i'] == w.sqi()
    moved = 0
    for t in range(tries):
        was = w.sqi()
        w.one_op(2, requeuer(w))                                    # one whole requeue
        if w.sqi() not in (0, was): moved += 1
        if t == 0:
            assert w.sqi() == 0 and S.g_(w.g, 'state', 1) == S.WAKING, 'the requeue did not end the wait'
            assert w.cpus[2]['l']['done'] == 1, 'the requeue did not count the thread'
    assert moved == 0, 'a requeue moved a marked thread'
    r = kick_to_end(w)
    w.until(0, sleeper, lambda: w.cpus[0]['pc'] == TOP)
    assert w.cpus[0]['l']['r'] == S.g_(w.g, 'mark', 1) == 2, 'the wait did not return the timeout'
    return r, w.steps

def schedule_bc(with_waker):
    w = World(4); asleep(w)
    w.until(2, requeuer(w), lambda: w.cpus[2]['pc'] == RQ_MARK + 1)  # the mark read, clear
    assert w.cpus[2]['l']['mk'] == 0
    w.until(1, kicker, lambda: w.cpus[1]['pc'] == CAS)
    w.trace = [(None, None, mu(w.g, w.cpus, 1, 1))]                 # mu from the kick's CAS on
    w.until(1, kicker, lambda: w.cpus[1]['pc'] == READ0 + 1)
    was = w.sqi()
    w.until(2, requeuer(w), lambda: w.cpus[2]['pc'] == TOP)
    assert w.sqi() not in (0, was), 'the requeue that read the mark clear did not move the thread'
    w.until(1, kicker, lambda: w.cpus[1]['pc'] == RETRY + 1)         # round one: the index changed
    rounds = 1
    if with_waker:
        w.one_op(3, waker)
        assert w.sqi() == 0, 'the waker did not take the thread'
    rounds += kick_to_end(w)
    tr = w.trace; w.trace = None
    w.until(0, sleeper, lambda: w.cpus[0]['pc'] == TOP)
    assert w.cpus[0]['l']['r'] == (1 if with_waker else 2)
    return rounds, w.steps, tr

def waker0(c, x): return {'op': 1, 'c.a': 0, 'c.b': 0, 'n': 1}.get(x, 0)

def schedule_d(moves):
    """What the count is not: a kick with a stale read whose thread is
    woken, returns and waits again goes round once a requeue between
    two clearings. The new wait cleared the mark, so the requeues move
    the thread, and the kick is for a wait that has ended."""
    w = World(4); asleep(w)
    w.until(1, kicker, lambda: w.cpus[1]['pc'] == READ0 + 1)        # mark set, index read
    w.one_op(3, waker0)                                             # the wait ends
    assert w.sqi() == 0
    w.until(0, sleeper, lambda: w.cpus[0]['pc'] == TOP)
    w.until(0, sleeper, lambda: w.cpus[0]['pc'] == CLEAR + 1)        # a new wait: the clearing
    w.until(0, sleeper, lambda: w.sqi() != 0 and S.g_(w.g, 'state', 1) == S.BLOCKED and w.cpus[0]['pc'] == 82)
    assert S.g_(w.g, 'mark', 1) == 0
    rounds = 0
    for m in range(moves):
        was = w.sqi()
        w.one_op(2, requeuer(w))
        assert w.sqi() not in (0, was), 'the requeue did not move the thread'
        w.until(1, kicker, lambda: w.cpus[1]['pc'] == RETRY + 1)
        rounds += 1
    rounds_end = kick_to_end(w)
    assert rounds_end == 0 and S.g_(w.g, 'state', 1) == S.BLOCKED, 'the kick took a later wait'
    return rounds

def rle(tr):
    out = []
    for _, _, m in tr:
        if out and out[-1][0] == m: out[-1][1] += 1
        else: out.append([m, 1])
    return ' '.join('%d*%d' % (m, k) for m, k in out)

def random_runs(runs):
    """No kick goes round more than KICK_ROUNDS_MAX times from its
    compare-and-swap to the first clearing of its thread's mark after
    it (schedule D: after it, any number of times)."""
    worst = 0; kicks = 0; retries = 0; ended = 0
    for r in range(runs):
        n = [3, 4, 4][r % 3]; rnd = random.Random(7000 + r)
        w = World(n); cnt = [0] * n; stall = [0] * n
        for s in range(6000):
            if rnd.random() < 0.02: stall[rnd.randrange(n)] = rnd.randrange(5, 120)
            live = [x for x in range(n) if stall[x] == 0] or list(range(n))
            k = rnd.choice(live); stall = [max(0, x - 1) for x in stall]
            c = w.cpus[k]; pc = c['pc']
            def pick(c, x):
                # many requeues and kicks, two channels, one thread kicked
                if x == 'op': return rnd.choice([0, 1, 2, 2, 3, 3])
                if x == 'kt': return 0
                if x == 'ticks': return 0
                return rnd.randrange(5)
            w.step(k, pick)
            if pc == CAS: cnt[k] = 0; kicks += 1
            if pc == RQ_MARK + 1 and c['l'].get('mk', 0) != 0: ended += 1
            if pc == RETRY and cnt[k] is not None:
                cnt[k] += 1; retries += 1; worst = max(worst, cnt[k])
                assert cnt[k] <= KICK_ROUNDS_MAX, f'run {r}: a kick went round {cnt[k]} times'
            if pc == CLEAR:
                t = c['l'].get('t', 0)
                for j in range(n):
                    if w.cpus[j]['l'].get('kt', 0) == t: cnt[j] = None   # counted no further
    return worst, kicks, retries, ended

args = [a for a in sys.argv[1:] if not a.startswith('--')]
tries = int(args[0]) if args else 100
ra, na = schedule_a(tries)
rb, nb, tb = schedule_bc(False)
rc, nc, tc = schedule_bc(True)
assert (ra, rb, rc) == (1, 1, 2), (ra, rb, rc)
for name, tr in (('B', tb), ('C', tc)):
    ms = [m for _, _, m in tr]
    assert all(b <= a for a, b in zip(ms, ms[1:])), name + ': mu rose'
    assert ms[0] <= KICK_ROUNDS_MAX
    if '--trace' in sys.argv:
        for i, (k, pc, m) in enumerate(tr):
            print('%s %4d  cpu %s pc %s  mu %d' % (name, i, k, pc, m))
    print('%s: mu at every step from the kick\'s CAS, value*steps: %s' % (name, rle(tr)))
rd = schedule_d(5)
assert rd == 5
# 240 runs: about half the requeues are to the same channel now and
# count, moving nothing (PEB-1145), and 60 runs no longer met a wait
# that a requeue ended on a set mark.
worst, kicks, retries, ended = random_runs(240)
assert not S.F, dict(S.F)
assert retries > 0 and ended > 0 and worst <= KICK_ROUNDS_MAX
print('A: one kick against %d requeues, %d round(s), %d steps; B: %d round(s); C: %d rounds' % (tries, ra, na, rb, rc))
print('random: %d kicks, %d rounds in all, at most %d a kick from its CAS to a clearing of the mark;' % (kicks, retries, worst))
print('        %d waits ended by a requeue that found the mark set' % ended)
print('D: after its thread\'s clearing a kick went round %d times with 5 requeues: no bound between two clearings' % rd)
print('mu: %d checks, %d rounds each lowered it, %d clearings; never rose but at a clearing' % (MU['checked'], MU['rounds'], MU['clearings']))
print('every clause held')
print('ok')
