# Copyright 2026 Pebblebed Management Company, LLC.
# The eventfd's program on executions (HACKING.md, traps: check on
# executions before proving). The program is files/eventfd.lean's
# prog_eq literal, run by model/Sem.lean's semantics on random
# interleavings in which a CPU now and then stalls. EFD_MAX is 5 here
# and a write's value below 8, so that a write finds no room in a few
# steps; the program's text is otherwise as the Lean has it.
#
# Checked after every step, of what files/eventfd_inv.lean proves:
#   max        a count is at most EFD_MAX.
#   exact      a count changes only by an exchange that succeeded: a
#              read's, from the count it returns to zero, or a write's,
#              by its value; so the values written are the values read
#              plus the count (a ledger beside the run).
#   wakeup     a reader in sleepq_wait whose sequence word is still
#              what it read, while the count is not zero, has a wake on
#              its way: some CPU has exchanged the count and not yet
#              counted the sequence word up. The same for a writer with
#              room for its value.
#   by pc      the invariant as the proof states it (`CpuOK`): the
#              loaded count's facts, sq <= seq, and the sleeper's
#              clause from its second load of the count on.
#   counted    the runs did the things: reads and writes, sleeps and
#              wakes of both kinds, EAGAIN, interrupts.
#
# `norecheck` is the program without the second load of the count
# (the sleep decided on the count loaded before the sequence word):
# `wakeup` fails, a writer's exchange and wake falling between the
# two loads.
#
# From the root:  python3 files/eventfd_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T

EMAX = 5
NE = 2


def resize(t):
    if isinstance(t, tuple):
        if t[0] == '.sym' and t[1] == 'EFD_MAX': return ('.sym', t[1], EMAX)
        if t[0] == '.sym' and t[1] == 'UINT64_MAX': return ('.sym', t[1], 7)
        return tuple(resize(x) for x in t)
    return t


PROG0 = [resize(i) for i in T.load_prog(os.path.join(HERE, 'eventfd.lean'))]


def norecheck(prog):
    """The second load of the count made a load of nothing."""
    out = list(prog)
    for pc, ins in enumerate(prog):
        if ins[0] == '.load' and ins[1] == 'c' and prog[pc - 1][0] == '.load' \
                and prog[pc - 1][1] == 'sq':
            out[pc] = ('.assign', 'c', ('.var', 'c'))
    return out


def L(c, x): return c['l'].get(x, 0)


def step_sc(prog, g, c, val):
    buf = []
    T.exec_tso(prog, g, buf, c, val)
    for e in buf:
        g[e[0]] = e[1]


def owes(c):
    return c['pc'] in (11, 73) or (c['pc'] in (10, 72) and L(c, 'old') == L(c, 'c'))


class Model:
    def __init__(self, prog, n, rng):
        self.prog, self.n, self.rng = prog, n, rng
        self.g = {}
        self.cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
        self.added = [0] * (NE + 1); self.taken = [0] * (NE + 1)
        self.count = dict(steps=0, read=0, written=0, rsleep=0, wsleep=0, rwoken=0, wwoken=0,
                          eagain_r=0, eagain_w=0, intr=0, retry=0, einval=0)

    def gw(self, name, i): return self.g.get((name, i), 0)

    def step(self, k):
        c = self.cpus[k]; pc = c['pc']; ins = self.prog[pc]; h = ins[0]; cnt = self.count
        cnt['steps'] += 1
        val = 0
        if h == '.choose':
            x = ins[1]
            if x == 'e': val = self.rng.randrange(NE + 1)
            elif x == 'op': val = self.rng.choice((0, 0, 0, 1, 1, 1, 2))
            elif x == 'nb': val = 1 if self.rng.random() < 0.2 else 0
            elif x == 'sg': val = 1 if self.rng.random() < 0.01 else 0
            elif x == 'v': val = self.rng.choice((0, 1, 1, 2, 3, 5, 7))
        e = L(c, 'e')
        before = {i: self.gw('count', i) for i in range(NE + 1)}
        step_sc(self.prog, self.g, c, val)
        for i in range(NE + 1):
            now = self.gw('count', i)
            if now != before[i]:
                assert h == '.cas' and i == e and before[i] == L(c, 'c'), ('exact', pc)
                if pc == 9:
                    assert now == 0 and before[i] != 0, ('exact: read', pc)
                    self.taken[i] += before[i]; cnt['read'] += 1
                else:
                    assert pc == 71 and now == before[i] + L(c, 'v'), ('exact: write', pc)
                    self.added[i] += L(c, 'v'); cnt['written'] += 1
        if h == '.cas' and L(c, 'old') != L(c, 'c'): cnt['retry'] += 1
        if pc == 22 and c['pc'] == 23: cnt['rsleep'] += 1
        if pc == 55 and c['pc'] == 56: cnt['wsleep'] += 1
        if pc == 25 and c['pc'] == 32 and L(c, 'ws') != 3: cnt['rwoken'] += 1
        if pc == 58 and c['pc'] == 65 and L(c, 'ws') != 3: cnt['wwoken'] += 1
        if pc == 17: cnt['eagain_r'] += 1
        if pc == 50: cnt['eagain_w'] += 1
        if pc in (33, 66): cnt['intr'] += 1
        if pc == 43: cnt['einval'] += 1
        if pc == 12: assert L(c, 'c') != 0, 'a read returns zero as a count'

    def check(self):
        g = self.gw
        for i in range(1, NE + 1):
            assert g('count', i) <= EMAX, 'max'
            assert self.added[i] == self.taken[i] + g('count', i), 'exact: ledger'
        for c in self.cpus:
            pc = c['pc']; e = L(c, 'e'); cl = L(c, 'c'); sq = L(c, 'sq')
            debt = any(owes(d) and L(d, 'e') == e for d in self.cpus)
            SL = g('seq', e) != sq or g('count', e) == cl or debt
            # wakeup, as a property of the run
            if 23 <= pc <= 31 and L(c, 'ws') != 3 and g('seq', e) == sq and g('count', e) != 0:
                assert debt, ('wakeup: a reader sleeps on a count with no wake owed', pc)
            if 56 <= pc <= 64 and L(c, 'ws') != 3 and g('seq', e) == sq \
                    and L(c, 'v') <= EMAX - g('count', e):
                assert debt, ('wakeup: a writer sleeps on room with no wake owed', pc)
            # by pc: CpuOK
            if 9 <= pc <= 13: assert cl != 0, ('cnz', pc)
            if pc == 13: assert L(c, 'r') == cl, ('rret', pc)
            if 71 <= pc <= 72: assert L(c, 'v') <= EMAX - cl, ('wroom', pc)
            if 21 <= pc <= 31 or 54 <= pc <= 64: assert sq <= g('seq', e), ('sqle', pc)
            if 22 <= pc <= 31 or 55 <= pc <= 64: assert SL, ('sl', pc)
            if 23 <= pc <= 31: assert cl == 0, ('czr', pc)
            if 56 <= pc <= 64: assert EMAX - cl < L(c, 'v'), ('czw', pc)


def run(prog, rng, n, steps):
    m = Model(prog, n, rng)
    stall = {}
    for _ in range(steps):
        k = rng.randrange(n)
        if stall.get(k, 0) > 0:
            stall[k] -= 1; continue
        if rng.random() < 0.01: stall[k] = rng.randrange(100)
        m.step(k)
        m.check()
    return m.count


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    tot = {}
    for seed in range(runs):
        rng = random.Random(seed)
        cnt = run(PROG0, rng, rng.choice((1, 2, 3, 4)), 4000)
        for a, b in cnt.items(): tot[a] = tot.get(a, 0) + b
    for a in ('read', 'written', 'rsleep', 'wsleep', 'rwoken', 'wwoken', 'eagain_r', 'eagain_w',
              'intr', 'retry', 'einval'):
        assert tot[a] > 0, ('counted', a, tot)
    print('eventfd_sim: %d runs agree' % runs, tot)
    bad = norecheck(PROG0); caught = 0
    for seed in range(runs):
        rng = random.Random(seed)
        try:
            run(bad, rng, rng.choice((2, 3, 4)), 4000)
        except AssertionError as ex:
            if ex.args[0][0] in ('sl',) or str(ex.args[0][0]).startswith('wakeup'): caught += 1
            else: raise
    assert caught > 0, 'norecheck: the lost wakeup was not found'
    print('eventfd_sim: norecheck fails wakeup in %d of %d runs' % (caught, runs))


if __name__ == '__main__':
    main()
