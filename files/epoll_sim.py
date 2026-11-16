# Copyright 2026 Pebblebed Management Company, LLC.
# The epoll's program on executions (HACKING.md, traps: check on
# executions before proving). The program is files/epoll.lean's
# prog_eq literal, run by model/Sem.lean's semantics on random
# interleavings in which a CPU now and then stalls. EPOLL_WATCH_MAX
# is 2 here, so that a list fills; the text is otherwise the Lean's.
#
# Checked after every step:
#   mutex      two CPUs inside sections of one epoll's lock are one.
#   list       with an epoll's lock free, no two of its slots in use
#              are for one descriptor.
#   wakeup     no lost wakeup: a waiter in epoll_block whose sequence
#              is still what it read, while a slot of its epoll is in
#              use for a descriptor that still names the file it was
#              registered with, that file ready, and the slot
#              level-triggered, armed, or behind the file's
#              generation, has a notify on its way: some CPU has
#              made that true and not yet counted the poll sequence.
#   report     an event is taken only for a slot whose descriptor the
#              taker's probe found naming the registered file, ready;
#              an edge-triggered one only armed or at a generation
#              other than the one recorded.
#   edge       on one CPU, an edge-triggered registration is reported
#              at most once between two events of its file or armings.
#   stale      a slot is cleared by a scan only when its descriptor
#              no longer named its file at the probe.
#   copy       a copy is made at p + 12 * cnt with cnt < max.
#   counted    the runs did the things.
#
# Two mutants must fail `wakeup`: `level` reports an edge-triggered
# slot by its arming alone, never by the generation, and `quiet`
# leaves epoll_ctl's notify out.
#
# From the root:  python3 files/epoll_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T

WM = 2
NEP = 2


def resize(t):
    if isinstance(t, tuple):
        if t[0] == '.sym' and t[1] == 'EPOLL_WATCH_MAX': return ('.sym', t[1], WM)
        return tuple(resize(x) for x in t)
    return t


PROG0 = [resize(i) for i in T.load_prog(os.path.join(HERE, 'epoll.lean'))]
SLOTW = ('used', 'sfd', 'sid', 'sev', 'set', 'sarm', 'sdata', 'sgen')


def L(c, x): return c['l'].get(x, 0)


def find(prog, pred): return [pc for pc, ins in enumerate(prog) if pred(ins)]


def step_sc(prog, g, c, val):
    buf = []
    T.exec_tso(prog, g, buf, c, val)
    for e in buf:
        g[e[0]] = e[1]


def is_ref(ins, k, name):
    return len(ins) > k and isinstance(ins[k], tuple) and ins[k][0].startswith('Ref') and ins[k][1] == name


class Sites:
    def __init__(self, prog):
        self.sq = find(prog, lambda i: i[0] == '.load' and i[1] == 'sq')[0]
        self.st = find(prog, lambda i: i[0] == '.load' and i[1] == 'st')[0]
        self.block_lo = find(prog, lambda i: i[0] == '.assign' and i[1] == 'ws' and i[2][0] == '.sym'
                             and i[2][1] == 'SLEEPQ_WOKEN')[0]
        assert prog[self.block_lo + 2][0] == '.br'
        self.block_hi = prog[self.block_lo + 2][2]
        self.got = find(prog, lambda i: i == ('.assign', 'got', ('.lit', 1)))[0]
        self.copy = find(prog, lambda i: i[0] == '.choose' and i[1] == 'left')[0]
        self.cas = find(prog, lambda i: i[0] == '.cas' and is_ref(i, 2, 'owner'))
        self.rel = find(prog, lambda i: i[0] == '.xchg' and is_ref(i, 2, 'owner'))
        self.top = find(prog, lambda i: i[0] == '.choose' and i[1] == 'ep')[0]
        # the scan's clear of a stale slot: the xchg of `used` after the load of `id`
        idl = find(prog, lambda i: i[0] == '.load' and i[1] == 'id' and is_ref(i, 2, 'sid'))[0]
        self.stale = [pc for pc in find(prog, lambda i: i[0] == '.xchg' and is_ref(i, 2, 'used')) if pc > idl][0]


def level(prog, S):
    """Edge-triggering with no generation: a disarmed slot is never
    reported again."""
    def f(t):
        if isinstance(t, tuple):
            if t == ('.ne', ('.var', 'g'), ('.var', 'pgen')): return ('.ne', ('.lit', 0), ('.lit', 0))
            return tuple(f(x) for x in t)
        return t
    return [f(i) for i in prog]


def quiet(prog, S):
    """epoll_ctl without its notify."""
    out = list(prog)
    relc = [pc for pc in S.rel if pc < S.sq][-1]
    for pc in range(relc, S.sq):
        if prog[pc][0] == '.fetchAdd' and is_ref(prog[pc], 2, 'pseq'):
            out[pc] = ('.assign', '_', ('.lit', 0))
    return out


class Model:
    def __init__(self, prog, n, rng, sites, mutant=None):
        self.prog, self.n, self.rng, self.S, self.mutant = prog, n, rng, sites, mutant
        self.g = {}
        self.cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
        self.owe = [False] * n
        self.holds = [None] * n
        self.edge = {}                      # (ep, j) -> reported since the last event or arming
        self.count = dict(steps=0, lt=0, et=0, stale=0, eexist=0, enospc=0, enoent=0, add=0, mod=0,
                          dele=0, sleep=0, woken=0, timeout=0, intr=0, fault=0, peek=0, passed=0)

    def gw(self, name, i=0): return self.g.get((name, i), 0)

    def slot(self, ep, j, name): return self.gw(name, ep * WM + j)

    def reportable(self, ep, j):
        if not self.slot(ep, j, 'used'): return False
        f = self.slot(ep, j, 'sid')
        if f == 0 or self.gw('ftab', self.slot(ep, j, 'sfd')) != f: return False
        if self.gw('frdy', f) == 0: return False
        return self.slot(ep, j, 'set') == 0 or self.slot(ep, j, 'sarm') != 0 or \
            self.gw('fgen', f) != self.slot(ep, j, 'sgen')

    def step(self, k):
        c = self.cpus[k]; pc = c['pc']; ins = self.prog[pc]; h = ins[0]; cnt = self.count; S = self.S
        cnt['steps'] += 1
        val = 0
        if h == '.choose':
            x = ins[1]; b = T.ev(c, ins[2])
            if x == 'sg': val = self.rng.choices((0, 1, 2), weights=(96, 1, 3))[0]
            elif x == 'left': val = 1 if self.rng.random() < 0.05 else 0
            elif x == 'op' and b == 6: val = self.rng.choice((0, 0, 0, 1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5))
            elif x == 'op': val = self.rng.choice((0, 1, 1, 1, 2, 3))
            elif x == 'zero': val = 1 if self.rng.random() < 0.3 else 0
            elif x == 'peek': val = 1 if self.rng.random() < 0.15 else 0
            else: val = self.rng.randrange(b)
        ep = L(c, 'ep'); j = L(c, 'j')
        if h == '.xchg' and ins[2][0] == 'Ref.at':
            name = ins[2][1]; new = T.ev(c, ins[3])
            if name in SLOTW:
                assert self.holds[k] == ep, ('mutex: a slot written outside the lock', pc)
                if pc == S.stale:
                    assert L(c, 'pid') != L(c, 'id'), ('stale', pc)
                    cnt['stale'] += 1
                if not (name == 'used' and new == 0) and not (name == 'sarm' and new == 0) and name != 'sgen':
                    self.owe[k] = True
                if name == 'sarm' and new == 1: self.edge[(ep, j)] = False
                if name == 'used' and new == 1: self.edge[(ep, j)] = False
            if name == 'frdy' and new != 0:
                self.owe[k] = True
                f = T.ev(c, ins[2][2])
                for e in range(1, NEP + 1):
                    for jj in range(WM):
                        if self.slot(e, jj, 'sid') == f: self.edge[(e, jj)] = False
        if h == '.fetchAdd' and ins[2][1] == 'pseq': self.owe[k] = False
        if self.mutant == 'quiet' and h == '.assign' and ins[1] == '_': self.owe[k] = False
        if pc == S.got:
            assert L(c, 'm') != 0 and L(c, 'pid') == L(c, 'id') != 0, ('report', pc)
            assert L(c, 'et') == 0 or L(c, 'a') != 0 or L(c, 'g') != L(c, 'pgen'), ('report: no edge', pc)
            assert self.holds[k] == ep
            if L(c, 'peek'): cnt['peek'] += 1
            elif L(c, 'et'):
                cnt['et'] += 1
                if self.n == 1:
                    assert not self.edge.get((ep, j), False), ('edge: reported twice for one event', pc)
                self.edge[(ep, j)] = True
            else: cnt['lt'] += 1
        if pc == S.copy:
            assert L(c, 'cnt') < L(c, 'max') and L(c, 'q') == L(c, 'p') + 12 * L(c, 'cnt'), ('copy', pc)
        if h == '.assign' and ins[1] == 'r' and ins[2][0] == '.sym':
            cnt[{'ERR(EEXIST)': 'eexist', 'ERR(ENOSPC)': 'enospc', 'ERR(ENOENT)': 'enoent'}[ins[2][1]]] += 1
        if h == '.assign' and ins[1] == 'ret' and ins[2][0] == '.sym':
            cnt['fault' if ins[2][1] == 'ERR(EFAULT)' else 'intr'] += 1
        if h == '.xchg' and is_ref(ins, 2, 'used') and T.ev(c, ins[3]) == 1: cnt['add'] += 1
        was_owner = pc in S.cas and self.gw('owner', L(c, 'l')) == 0
        step_sc(self.prog, self.g, c, val)
        if was_owner:
            assert all(hh != L(c, 'l') for hh in self.holds), ('mutex', pc)
            self.holds[k] = L(c, 'l')
        if pc in S.rel: self.holds[k] = None
        if c['pc'] == S.top: assert not self.owe[k] or self.mutant, ('a debt left unpaid', pc)
        if pc == S.block_lo + 2 and c['pc'] == S.block_lo + 3 and L(c, 'sg') == 0: cnt['sleep'] += 1
        if pc == S.block_lo + 2 and c['pc'] == S.block_hi:
            w = L(c, 'ws'); cnt['woken' if w == 1 else 'timeout' if w == 2 else 'intr'] += 1

    def check(self):
        S = self.S
        for ep in range(1, NEP + 1):
            if ep not in self.holds:
                fds = [self.slot(ep, j, 'sfd') for j in range(WM) if self.slot(ep, j, 'used')]
                assert len(fds) == len(set(fds)), 'list: a descriptor registered twice'
        for k, c in enumerate(self.cpus):
            if S.block_lo < c['pc'] < S.block_hi and L(c, 'ws') == 1 and self.gw('pseq') == L(c, 'sq'):
                ep = L(c, 'ep')
                for j in range(WM):
                    if self.reportable(ep, j):
                        assert any(self.owe), ('wakeup: a waiter sleeps on a slot to report', c['pc'], j)


def run(prog, rng, n, steps, sites, mutant=None):
    m = Model(prog, n, rng, sites, mutant)
    stall = {}
    for _ in range(steps):
        k = rng.randrange(n)
        if stall.get(k, 0) > 0:
            stall[k] -= 1; continue
        if rng.random() < 0.004: stall[k] = rng.randrange(200)
        m.step(k)
        m.check()
    return m.count


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    S = Sites(PROG0)
    tot = {}
    for seed in range(runs):
        rng = random.Random(seed)
        cnt = run(PROG0, rng, rng.choice((1, 2, 3, 4)), 6000, S)
        for a, b in cnt.items(): tot[a] = tot.get(a, 0) + b
    for a, b in tot.items():
        if a not in ('mod', 'dele', 'passed'): assert b > 0, ('counted', a, tot)
    print('epoll_sim: %d runs agree' % runs, tot)
    for name, mk in (('level', level), ('quiet', quiet)):
        bad = mk(PROG0, S); caught = 0
        for seed in range(runs):
            rng = random.Random(seed)
            try:
                run(bad, rng, rng.choice((2, 3, 4)), 6000, S, name)
            except AssertionError as ex:
                if str(ex.args[0][0]).startswith('wakeup'): caught += 1
                else: raise
        assert caught > 0, name + ': the lost wakeup was not found'
        print('epoll_sim: %s fails wakeup in %d of %d runs' % (name, caught, runs))


if __name__ == '__main__':
    main()
