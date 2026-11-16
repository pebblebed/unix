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
#              are for one descriptor and serial (e4; before, one
#              descriptor). `two` counts the states with one
#              descriptor in two slots, a stale one beside another.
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
#   mono       a slot's recorded generation never exceeds its file's
#              while the slot is in use, and no step that finds a
#              slot in use and leaves it in use lowers it (e2).
#   kept       a registration's descriptor and serial do not change
#              while its slot is in use, and its slot leaves use only
#              by a DEL of its descriptor and serial or a scan's clear
#              (e3: files/epoll_keep.lean's clear_only; e4: the DEL's
#              serial the caller's too).
#   fresh      a scan clears no registration whose descriptor names
#              its file (e3's mend; e2's finding).
#   live       no epoll_ctl clears a registration whose descriptor
#              names its file, but a DEL by a caller whose descriptor
#              and serial are its own (e4's mend; e3's finding).
#              Counted as `ctlfresh` where not asserted (e3's
#              program).
#   counted    the runs did the things.
#
# Two mutants must fail `wakeup`: `level` reports an edge-triggered
# slot by its arming alone, never by the generation, and `quiet`
# leaves epoll_ctl's notify out.
#
# Before e2 the program itself failed `wakeup` on the directed
# schedule `stale_gen` (PLAN.md, e1): a report from a probe made
# before another CPU's report recorded the older generation. The
# mend (e2): a report records its probe's generation only if it is
# newer than the one recorded, and an ADD records 0. `stale_gen` and
# its siblings (`mod_race`, `lt_to_et`, `del_add`) now pass, and the
# runs `waiters` put two and three waiters on one epoll with
# edge-triggered slots. A mutant `older` (the record unconditional,
# e1's program) fails `stale_gen` and `mono`.
#
# e2 found `fresh_clear`, not a fault of generations: a scan whose
# probe came before a close, an open of the same number and an ADD
# took the ADD's registration for stale and cleared it. The mend
# (e3): the first look reads the slot's serial too and the second
# look's test compares it, so a scan clears only the registration its
# first look saw. `fresh_clear` and `full_readd` pass; the mutant
# `unmended` (the comparison dropped, e2's program) fails both, and
# `fresh` in the random runs with a re-adder (role 'r'). The other
# looks that may be old: `del_scan`, `del_add_ev`, `mod_scan` and
# `full_reclaim` pass.
#
# e3 found `ctl_stale`: an epoll_ctl that read its descriptor's serial
# before a close, an open and an ADD on another CPU cleared that ADD's
# registration. The mend (e4, PLAN.md's design (a)): a registration is
# keyed by its descriptor and serial, and an epoll_ctl acts on its
# own only, clearing none of another's. `ctl_stale` and
# `ctl_stale_del` (the same with a DEL) pass, ENOENT and the ADD's
# registration kept; e3's program (`e3prog`, read from git at
# e31f517) fails `live` on both, and in the random runs with a
# re-adder. What (a) newly allows: `two_regs` (a stale slot and a new
# one of one descriptor at once; the second ADD 0, not EEXIST; a MOD
# and a DEL act on the caller's; a scan reports the one and clears the
# other), `full_stale` (a list full of stale slots answers an ADD
# ENOSPC; sys_epoll_ctl's reclaim, a peek of the whole list with zero,
# takes them out and the ADD again is 0; `full_readd` likewise while
# a waiter holds a probe). The re-adder runs that reclaim before each
# ADD. `fresh_clear` has a scan before its ADD, which reuses the slot
# no more by itself.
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
        self.probed = [pc for pc in find(prog, lambda i: i[0] == '.assign' and i[1] == 'l')
                       if pc > find(prog, lambda i: i[0] == '.load' and i[1] == 'pid')[0]][0]
        self.look = find(prog, lambda i: i[0] == '.br' and i[1] == ('.ne', ('.var', 'got'), ('.lit', 0)))[0]
        self.recorded = find(prog, lambda i: i[0] == '.xchg' and is_ref(i, 2, 'sgen')
                             and i[3] == ('.var', 'pgen'))[0] + 2
        self.stale = [pc for pc in find(prog, lambda i: i[0] == '.xchg' and is_ref(i, 2, 'used')) if pc > idl][0]
        # epoll_ctl's clears: a DEL's, and in e3's program (`e3prog`) a
        # stale slot's before it (its serial not the caller's)
        clr = [pc for pc in find(prog, lambda i: i[0] == '.xchg' and is_ref(i, 2, 'used')
                                 and i[3] == ('.lit', 0)) if pc < self.sq]
        self.ctlstale, self.dele = (None, clr[0]) if len(clr) == 1 else clr
        self.idld = find(prog, lambda i: i[0] == '.load' and i[1] == 'id' and is_ref(i, 2, 'ftab'))[0]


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
        self.forced = None                  # per CPU, the values of its chooses (`stale_gen`)
        self.role = None                    # per CPU, 'w' (a waiter) or 'k' (the kernel), `waiters`
        self.mono = True                    # `mono` asserted
        self.fresh = True                   # `fresh` asserted; off for the unmended program
        self.live = True                    # `live` asserted; off for e3's program
        self.rs = [[] for _ in range(n)]    # per CPU, epoll_ctl's answers in order
        self.cyc = {}                       # per CPU of role 'r', where it is in its cycle
        self.count = dict(steps=0, lt=0, et=0, stale=0, eexist=0, enospc=0, enoent=0, add=0, mod=0,
                          dele=0, mono=0, fresh=0, ctlfresh=0, two=0, kept=0, readd=0, sleep=0, woken=0, timeout=0, intr=0, fault=0, peek=0, passed=0)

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
        role = self.role[k] if self.role else None
        if h == '.choose' and self.forced is not None:
            val = self.forced[k].pop(0)
        elif h == '.choose' and role and ins[1] in ('ep', 'tfd') and T.ev(c, ins[2]) in (NEP + 1, 4):
            val = 1 if ins[1] == 'ep' else self.rng.choice((1, 1, 2))
        elif h == '.choose' and role == 'r' and ins[1] == 'op':
            if T.ev(c, ins[2]) == 6:
                i = self.cyc.get(k, 0); self.cyc[k] = (i + 1) % 5
                val = (2, 3, 5, 4, 0)[i]
            else:
                val = 1; cnt['readd'] += 1
        elif h == '.choose' and role == 'r' and ins[1] in ('max', 'zero', 'peek'):
            val = T.ev(c, ins[2]) - 1 if ins[1] == 'max' else 1
        elif h == '.choose' and role and ins[1] == 'op' and T.ev(c, ins[2]) == 6:
            val = self.rng.choice((5,) * 9 + (4,)) if role == 'w' else \
                self.rng.choice((0, 0, 0, 0, 1, 1, 2, 3, 3, 4, 4))
        elif h == '.choose' and role and ins[1] == 'et':
            val = 1 if self.rng.random() < 0.85 else 0
        elif h == '.choose' and role and ins[1] == 'zero':
            val = 0
        elif h == '.choose':
            x = ins[1]; b = T.ev(c, ins[2])
            if x == 'sg': val = self.rng.choices((0, 1, 2), weights=(96, 1, 3))[0]
            elif x == 'left': val = 1 if self.rng.random() < 0.05 else 0
            elif x == 'op' and b == 6: val = self.rng.choice((0, 0, 0, 1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5))
            elif x == 'op': val = self.rng.choice((0, 1, 1, 1, 2, 3))
            elif x == 'zero': val = 1 if self.rng.random() < 0.3 else 0
            elif x == 'max' and b > 3: val = self.rng.choice((0, 1, 1, 1, 2, 2, 2, b - 1))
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
            if name in ('sfd', 'sid'):
                assert not self.slot(ep, j, 'used'), ('kept: a registration\'s descriptor or serial changed', pc)
            if name == 'used' and new == 0 and self.slot(ep, j, 'used'):
                sfd = self.slot(ep, j, 'sfd'); sid = self.slot(ep, j, 'sid')
                named = self.gw('ftab', sfd) == sid
                assert pc in (S.stale, S.ctlstale, S.dele), ('kept: a registration cleared elsewhere', pc)
                assert L(c, 'ep') == ep
                cnt['kept'] += 1
                if pc == S.stale and named:
                    assert not self.fresh, ('fresh: a scan clears a registration whose descriptor names its file', pc)
                    cnt['fresh'] += 1
                if pc == S.ctlstale:
                    assert L(c, 'fd') == sfd and L(c, 'id') != sid, ('kept: epoll_ctl\'s clear', pc)
                own = pc == S.dele and L(c, 'fd') == sfd and L(c, 'id') == sid
                if pc < S.sq and named and not own:
                    assert not self.live, ('live: epoll_ctl clears a registration whose descriptor names its file', pc)
                    cnt['ctlfresh'] += 1
                if pc == S.dele:
                    assert L(c, 'fd') == sfd, ('kept: a DEL of another descriptor', pc)
                    if S.ctlstale is None:
                        assert L(c, 'id') == sid, ('kept: a DEL of another serial', pc)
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
        if h == '.assign' and ins[1] == 'r': self.rs[k].append(T.ev(c, ins[2]))
        if h == '.assign' and ins[1] == 'r' and ins[2][0] == '.sym':
            cnt[{'ERR(EEXIST)': 'eexist', 'ERR(ENOSPC)': 'enospc', 'ERR(ENOENT)': 'enoent'}[ins[2][1]]] += 1
        if h == '.assign' and ins[1] == 'ret' and ins[2][0] == '.sym':
            cnt['fault' if ins[2][1] == 'ERR(EFAULT)' else 'intr'] += 1
        if h == '.xchg' and is_ref(ins, 2, 'used') and T.ev(c, ins[3]) == 1: cnt['add'] += 1
        was_owner = pc in S.cas and self.gw('owner', L(c, 'l')) == 0
        before = {}
        if h == '.xchg' and is_ref(ins, 2, 'sgen'):
            a = ep * WM + j
            before[a] = (self.gw('used', a), self.gw('sgen', a))
        step_sc(self.prog, self.g, c, val)
        for a, (u0, g0) in before.items():
            if u0 and self.gw('used', a) and self.mono:
                assert self.gw('sgen', a) >= g0, ('mono: the recorded generation went back', pc)
                cnt['mono'] += 1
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
            for j in range(WM):
                if self.slot(ep, j, 'used') and self.mono:
                    assert self.slot(ep, j, 'sgen') <= self.gw('fgen', self.slot(ep, j, 'sid')), \
                        ('mono: the recorded generation past its file\'s', ep, j)
        for ep in range(1, NEP + 1):
            if ep not in self.holds:
                fds = [(self.slot(ep, j, 'sfd'), self.slot(ep, j, 'sid')) for j in range(WM)
                       if self.slot(ep, j, 'used')]
                assert len(fds) == len(set(fds)), 'list: a descriptor and serial registered twice'
                if len(set(f for f, _ in fds)) < len(fds): self.count['two'] += 1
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




def older(prog, S):
    """e1's program: a report records its probe's generation whether
    or not it is newer (the record's test always true)."""
    t = ('.lt', ('.var', 'g'), ('.var', 'pgen'))
    return [('.br', ('.tt',), i[2]) if i[0] == '.br' and i[1] == t else i for i in prog]


# The test's operations as the values of their chooses: epoll 1,
# descriptor 1 unless said (descriptors 2 and 3 for a full list).
OPEN = [1, 1, 3]
OPEN2 = [1, 2, 3]
OPEN3 = [1, 3, 3]
CLOSE = [1, 1, 2]
EVENT = [1, 1, 0, 1]
def ADD(et, fd=1, ev=1): return [1, fd, 4, 1, ev, et, 0]
def MOD(et, ev=1): return [1, 1, 4, 3, ev, et, 0]
DEL = [1, 1, 4, 2, 1, 0, 0]
CLOSE2 = [1, 2, 2]
ENOSPC, ENOENT = 2 ** 64 - 28, 2 ** 64 - 2
PEEK2 = [1, 1, 5, 2, 1, 0]             # a scan of both slots, max 2, zero, that reports nothing
WAIT1 = [1, 1, 5, 1, 0, 0, 0]          # a wait, max 1, that reports (the copy's choose)
SLEEP = [1, 1, 5, 1, 0, 0] + [0] * 8   # a wait that blocks
PROBE = [1, 1, 5, 1, 1, 0, 0]          # CPU 0's wait, max 1, zero
PEEKF = [1, 1, 5, WM, 1, 1]            # sys_epoll_ctl's reclaim: a peek of the whole list, zero


def top(S, n):
    a = [0]
    def f(c):
        if c['pc'] == S.top:
            a[0] += 1
        return c['pc'] == S.top and a[0] == n
    return f


def directed(prog, S, forced, plan, fresh=True, mono=True, live=True, post=None, keep=None):
    """Run `plan`, a list of (CPU, mark), each CPU stepped alone to
    its mark, then `post` of the model. 'pass' if every check held,
    else the failed check."""
    m = Model(prog, 2, random.Random(0), S)
    m.forced = [list(f) for f in forced]; m.fresh = fresh; m.mono = mono; m.live = live
    if keep is not None: keep.append(m)
    try:
        for k, done in plan:
            for _ in range(3000):
                m.step(k); m.check()
                if done(m.cpus[k]): break
            else:
                raise RuntimeError('the schedule did not reach its mark')
        if post: post(m)
    except AssertionError as ex:
        return ex.args[0]
    return 'pass'


def stale_gen(prog, S, mono=True):
    """e1's schedule. CPU 1 opens descriptor 1 (serial 1), makes an
    event (generation 1) and registers it edge-triggered in epoll 1,
    slot 0. CPU 0 begins a wait and probes slot 0 (generation 1,
    ready) and stops before its second look. CPU 1 makes a second
    event (generation 2), waits and reports slot 0 (generation 2
    recorded), and waits again up to its look at slot 0, disarmed at
    the generation recorded. CPU 0 takes its second look and reports
    (2 is not its 1); e1's program recorded 1 there. CPU 1 then
    blocks: with the mend the slot records 2, its file's, and is not
    reportable; with e1's, it is behind and nobody owes a notify."""
    forced = [PROBE, OPEN + EVENT + ADD(1) + EVENT + WAIT1 + SLEEP]
    plan = [(1, top(S, 4)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 2)),
            (1, lambda c: c['pc'] == S.look and L(c, 'j') == 0),
            (0, lambda c: c['pc'] == S.recorded), (1, lambda c: c['pc'] == S.block_lo + 3)]
    return directed(prog, S, forced, plan, mono=mono)


def mod_race(prog, S, mono=True):
    """A MOD between another CPU's report and a stale probe's look.
    As stale_gen to CPU 1's first report (generation 2 recorded);
    then CPU 1 re-arms the slot by MOD (it notifies). CPU 0's look
    finds it armed and reports; e1's program recorded its 1 under the
    2 (`mono` fails). CPU 1 then waits and blocks: nothing reportable
    with the mend (disarmed, 2 recorded, 2 the file's)."""
    forced = [PROBE, OPEN + EVENT + ADD(1) + EVENT + WAIT1 + MOD(1) + SLEEP]
    plan = [(1, top(S, 4)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 3)),
            (0, lambda c: c['pc'] == S.look), (1, lambda c: c['pc'] == S.block_lo + 3)]
    return directed(prog, S, forced, plan, mono=mono)


def lt_to_et(prog, S, mono=True):
    """A level-triggered slot switched to edge-triggered by MOD while
    a waiter holds a probe. CPU 1 registers slot 0 level-triggered and
    makes an event (generation 1); CPU 0 probes (1, ready) and stops.
    CPU 1 makes it edge-triggered by MOD (armed), makes an event
    (generation 2), waits and reports (2 recorded, disarmed), waits
    again up to its look at slot 0. CPU 0's look finds it
    edge-triggered, disarmed, at 2 against its 1, and reports; e1's
    program recorded 1. CPU 1 then blocks."""
    forced = [PROBE, OPEN + ADD(0) + EVENT + MOD(1) + EVENT + WAIT1 + SLEEP]
    plan = [(1, top(S, 4)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 3)),
            (1, lambda c: c['pc'] == S.look and L(c, 'j') == 0),
            (0, lambda c: c['pc'] == S.recorded), (1, lambda c: c['pc'] == S.block_lo + 3)]
    return directed(prog, S, forced, plan, mono=mono)


def del_add(prog, S, mono=True):
    """A DEL and an ADD of the same descriptor and file between a
    probe and its look. CPU 1 registers slot 0 edge-triggered and makes
    an event (generation 1); CPU 0 probes (1) and stops. CPU 1
    removes the registration (DEL), makes an event (2), adds it again
    (armed, 0 recorded: the mend), waits and reports (2 recorded),
    waits again up to its look. CPU 0's look sees a registration of
    its descriptor and file with its events, the new one, and reports;
    e1's program recorded 1. CPU 1 then blocks."""
    forced = [PROBE, OPEN + ADD(1) + EVENT + DEL + EVENT + ADD(1) + WAIT1 + SLEEP]
    plan = [(1, top(S, 4)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 4)),
            (1, lambda c: c['pc'] == S.look and L(c, 'j') == 0),
            (0, lambda c: c['pc'] == S.recorded), (1, lambda c: c['pc'] == S.block_lo + 3)]
    return directed(prog, S, forced, plan, mono=mono)


def unmended(prog, S):
    """e2's program: the second look does not compare the serial the
    first look read (the clause `id = id0` of its test dropped)."""
    t = ('.and', ('.eq', ('.var', 'e2'), ('.var', 'ev')), ('.eq', ('.var', 'id'), ('.var', 'id0')))
    def f(x):
        if isinstance(x, tuple):
            if x == t: return ('.eq', ('.var', 'e2'), ('.var', 'ev'))
            return tuple(f(y) for y in x)
        return x
    return [f(i) for i in prog]


def fresh_clear(prog, S, fresh=True):
    """e2's finding, mended by e3. CPU 1 registers descriptor 1
    (serial 1) in slot 0; CPU 0 probes it and stops. CPU 1 closes
    descriptor 1, opens it again (serial 2), scans (its probe finds
    serial 2, so slot 0 is stale and leaves) and adds it: slot 0 again,
    serial 2, the same events. CPU 0's second look sees a slot in use
    for its descriptor with its events and the serial 2, not the 1 its
    first look read: another registration, passed over. e2's program
    took it for stale and cleared it, though its descriptor names its
    file (`fresh`). Before e4 the ADD itself cleared the stale slot and
    reused it; it clears nothing now, hence the scan."""
    forced = [PROBE, OPEN + ADD(1) + CLOSE + OPEN + PEEK2 + ADD(1)]
    plan = [(1, top(S, 3)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 4)),
            (0, lambda c: c['pc'] == S.look)]
    return directed(prog, S, forced, plan, fresh=fresh)


def del_scan(prog, S):
    """A DEL racing a scan. CPU 1 registers descriptor 1 and makes it
    ready; CPU 0 probes it and stops. CPU 1 removes the registration.
    CPU 0's look finds the slot not in use and passes it over."""
    forced = [PROBE, OPEN + ADD(1) + EVENT + DEL]
    plan = [(1, top(S, 4)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 1)),
            (0, lambda c: c['pc'] == S.look)]
    return directed(prog, S, forced, plan)


def del_add_ev(prog, S):
    """A DEL and an ADD of the same descriptor and file with other
    events between a probe and its look: the look finds other events
    and passes the slot over (the ADD notifies)."""
    forced = [PROBE, OPEN + ADD(1) + EVENT + DEL + ADD(1, ev=2)]
    plan = [(1, top(S, 4)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 2)),
            (0, lambda c: c['pc'] == S.look)]
    return directed(prog, S, forced, plan)


def mod_scan(prog, S):
    """A MOD of the events racing a scan: passed over, as above."""
    forced = [PROBE, OPEN + ADD(1) + EVENT + MOD(1, ev=2)]
    plan = [(1, top(S, 4)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 1)),
            (0, lambda c: c['pc'] == S.look)]
    return directed(prog, S, forced, plan)


def full_reclaim(prog, S):
    """The list full (two slots here), a stale slot reclaimed while a
    waiter holds a probe of it. CPU 1 registers descriptors 1 and 2
    (slots 0 and 1); CPU 0 probes slot 0 and stops. CPU 1 closes
    descriptor 1; its own scan clears slot 0 (stale: the probe finds
    nothing open); it opens descriptor 3 and adds it, in slot 0. CPU
    0's look finds another descriptor there and passes it over."""
    forced = [PROBE, OPEN + ADD(1) + OPEN2 + ADD(1, fd=2) + CLOSE + PEEK2 + OPEN3 + ADD(1, fd=3)]
    plan = [(1, top(S, 5)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 4)),
            (0, lambda c: c['pc'] == S.look)]
    return directed(prog, S, forced, plan)


def full_readd(prog, S):
    """The list full; descriptor 1 closed and opened again while CPU 0
    holds a probe of its slot. An ADD of a third descriptor is ENOSPC,
    and so is the ADD of descriptor 1 anew: epoll_ctl clears no stale
    slot (e4). sys_epoll_ctl's reclaim (files/calls.c), a scan and the
    ADD again: the scan takes slot 0 out (stale), the ADD reuses it;
    CPU 0's look finds the new serial and passes it over (with e2's
    program it cleared it: `fresh`)."""
    forced = [PROBE, OPEN + ADD(1) + OPEN2 + ADD(1, fd=2) + CLOSE + OPEN3 + ADD(1, fd=3) + OPEN + ADD(1)
              + PEEKF + ADD(1)]
    def post(m):
        assert m.rs[1] == [0, 0, ENOSPC, ENOSPC, 0], ('post: the answers', m.rs[1])
    plan = [(1, top(S, 5)), (0, lambda c: c['pc'] == S.probed), (1, top(S, 7)),
            (0, lambda c: c['pc'] == S.look)]
    return directed(prog, S, forced, plan, post=post)


def slot_of(m, fd, sid):
    return [j for j in range(WM) if m.slot(1, j, 'used') and m.slot(1, j, 'sfd') == fd
            and m.slot(1, j, 'sid') == sid]


def ctl_stale(prog, S, live=True, op=None):
    """e3's finding, mended here (e4). CPU 1 opens descriptor 1
    (serial 1). CPU 0 begins an epoll_ctl MOD (or DEL) of descriptor 1,
    reads its serial, 1, and stops before the lock. CPU 1 closes
    descriptor 1, opens it again (serial 2) and adds it: a registration
    whose ADD returned 0. CPU 0 takes the lock and finds no
    registration of descriptor 1 and serial 1: ENOENT, as Linux's
    answer for a file not registered, and the registration of serial 2
    stays. e3's program found the slot for descriptor 1 with serial 2,
    not its 1, took it for stale and cleared it (`live`)."""
    forced = [op or MOD(1), OPEN + CLOSE + OPEN + ADD(1)]
    def post(m):
        assert m.rs[0] == [ENOENT] and m.rs[1] == [0], ('post: the answers', m.rs)
        assert len(slot_of(m, 1, 2)) == 1, 'post: the ADD\'s registration is gone'
    plan = [(1, top(S, 2)), (0, lambda c: c['pc'] == S.idld + 1), (1, top(S, 3)),
            (0, top(S, 1))]
    return directed(prog, S, forced, plan, live=live, post=post)


def two_regs(prog, S):
    """One descriptor, two registrations at once (e4). CPU 1 opens
    descriptor 1 (serial 1) and adds it; closes it, opens it again
    (serial 2) and adds it: 0, not EEXIST, in slot 1 beside the stale
    slot 0. A MOD acts on serial 2's (CPU 1's serial) and re-arms it,
    slot 0 untouched. An event; CPU 0's wait clears slot 0 (stale) and
    reports slot 1 in one scan; a DEL then takes slot 1 out, and the
    list is empty."""
    forced = [WAIT1, OPEN + ADD(1) + CLOSE + OPEN + ADD(1) + MOD(1) + EVENT + DEL]
    M = []; seen = []
    t = top(S, 6)
    def mark(c):
        d = t(c)
        if d: seen.append((slot_of(M[0], 1, 1), slot_of(M[0], 1, 2)))
        return d
    def post(m):
        assert seen == [([0], [1])], ('post: the slots after the second ADD', seen)
        assert m.rs[1] == [0, 0, 0, 0], ('post: the answers', m.rs[1])
        assert not any(m.slot(1, j, 'used') for j in range(WM)), 'post: the list not empty'
        assert m.count['stale'] == 1 and m.count['lt'] + m.count['et'] == 1, m.count
    plan = [(1, mark), (1, top(S, 2)), (0, top(S, 2)), (1, top(S, 1))]
    return directed(prog, S, forced, plan, post=post, keep=M)


def full_stale(prog, S):
    """The list full of stale slots (e4's ENOSPC until a scan). CPU 1
    adds descriptors 1 and 2, closes both, opens descriptor 3 and adds
    it: ENOSPC, though no descriptor names a registered file. Then
    sys_epoll_ctl's reclaim: a scan of the whole list (a peek, zero,
    max EPOLL_WATCH_MAX) takes both stale slots out, and the ADD again
    is 0. Linux has no such refusal; the reclaim is why none is seen."""
    forced = [[], OPEN + ADD(1) + OPEN2 + ADD(1, fd=2) + CLOSE + CLOSE2 + OPEN3 + ADD(1, fd=3)
              + PEEKF + ADD(1, fd=3)]
    def post(m):
        assert m.rs[1] == [0, 0, ENOSPC, 0], ('post: the answers', m.rs[1])
        assert m.count['stale'] == 2, m.count
        assert slot_of(m, 3, 3) != [], 'post: descriptor 3 not registered'
    plan = [(1, top(S, 11))]
    return directed(prog, S, forced, plan, post=post)


def e3prog():
    """e3's program (commit e31f517), from git: the present listing
    before e4. None where the history is not at hand."""
    import subprocess, tempfile
    try:
        t = subprocess.run(['git', '-C', HERE, 'show', 'e31f517:files/epoll.lean'], capture_output=True,
                           text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write(t)
    try:
        return [resize(i) for i in T.load_prog(f.name)]
    finally:
        os.unlink(f.name)


def waiters(prog, S, w, runs, steps, fresh=True, live=True):
    """`w` waiters on epoll 1, one CPU for the rest of the kernel
    (events, drains, closes, opens, epoll_ctl), and one that closes,
    opens again and re-adds (role 'r': close, open, a peek of the
    whole list with zero, as sys_epoll_ctl's reclaim, ADD, an event,
    on descriptor 1 or 2), registrations edge-triggered at odds of 85 in
    100; the waiters now and then epoll_ctl too. Every check after
    every step."""
    tot = {}
    for seed in range(runs):
        rng = random.Random(1000 * w + seed)
        m = Model(prog, w + 2, rng, S)
        m.role = ['w'] * w + ['k', 'r']; m.fresh = fresh; m.live = live
        stall = {}
        for _ in range(steps):
            k = rng.randrange(w + 2)
            if stall.get(k, 0) > 0:
                stall[k] -= 1; continue
            if rng.random() < 0.004: stall[k] = rng.randrange(200)
            m.step(k); m.check()
        for a, b in m.count.items(): tot[a] = tot.get(a, 0) + b
    return tot


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    S = Sites(PROG0)
    tot = {}
    for seed in range(runs):
        rng = random.Random(seed)
        cnt = run(PROG0, rng, rng.choice((1, 2, 3, 4)), 6000, S)
        for a, b in cnt.items(): tot[a] = tot.get(a, 0) + b
    for a, b in tot.items():
        if a not in ('mod', 'dele', 'passed', 'fresh', 'ctlfresh', 'readd', 'two'): assert b > 0, ('counted', a, tot)
    assert tot['fresh'] == 0 and tot['ctlfresh'] == 0
    print('epoll_sim: %d runs agree' % runs, tot)
    for w in (2, 3):
        t = waiters(PROG0, S, w, runs, 6000)
        for a in ('et', 'sleep', 'woken', 'mono', 'add', 'kept', 'readd', 'stale', 'two', 'enospc'):
            assert t[a] > 0, ('counted', a, t)
        assert t['fresh'] == 0 and t['ctlfresh'] == 0
        print('epoll_sim: %d waiters on one epoll and a re-adder, %d runs agree' % (w, runs), t)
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
    old = older(PROG0, S)
    for name, sch, bad in (('stale_gen', stale_gen, 'wakeup'), ('mod_race', mod_race, 'mono'),
                           ('lt_to_et', lt_to_et, 'wakeup'), ('del_add', del_add, 'wakeup')):
        r = sch(PROG0, S)
        assert r == 'pass', (name, r)
        r0 = sch(old, S)
        assert r0 != 'pass' and str(r0[0]).startswith('mono'), (name, 'older', r0)
        if bad != 'mono':
            r1 = sch(old, S, mono=False)
            assert r1 != 'pass' and str(r1[0]).startswith(bad), (name, 'older', r1)
        print('epoll_sim: %s passes; e1\'s program (older) fails mono%s' %
              (name, ', and without it ' + bad if bad != 'mono' else ''))
    e2p = unmended(PROG0, S)
    assert e2p != PROG0
    for name, sch in (('fresh_clear', fresh_clear), ('full_readd', full_readd)):
        r = sch(PROG0, S)
        assert r == 'pass', (name, r)
        r0 = sch(e2p, S)
        assert r0 != 'pass' and str(r0[0]).startswith('fresh'), (name, 'unmended', r0)
        print('epoll_sim: %s passes; e2\'s program (unmended) fails fresh' % name)
    for name, sch in (('del_scan', del_scan), ('del_add_ev', del_add_ev), ('mod_scan', mod_scan),
                      ('full_reclaim', full_reclaim)):
        r = sch(PROG0, S)
        assert r == 'pass', (name, r)
        print('epoll_sim: %s passes' % name)
    e3p = e3prog()
    assert e3p is not None and e3p != PROG0, 'e3\'s program (git show e31f517) not at hand'
    S3 = Sites(e3p)
    for name, op in (('ctl_stale', MOD(1)), ('ctl_stale_del', DEL)):
        r = ctl_stale(PROG0, S, op=op)
        assert r == 'pass', (name, r)
        r0 = ctl_stale(e3p, S3, op=op)
        assert r0 != 'pass' and str(r0[0]).startswith('live'), (name, 'e3', r0)
        print('epoll_sim: %s passes; e3\'s program fails live' % name)
    for name, sch in (('two_regs', two_regs), ('full_stale', full_stale)):
        r = sch(PROG0, S)
        assert r == 'pass', (name, r)
        print('epoll_sim: %s passes' % name)
    for w in (2, 3):
        t = waiters(e2p, S, w, runs, 6000, fresh=False)
        assert t['fresh'] > 0, ('unmended: fresh not counted', w, t)
        print('epoll_sim: e2\'s program (unmended), %d waiters and a re-adder: fresh %d times in %d runs'
              % (w, t['fresh'], runs))
    for w in (2, 3):
        t = waiters(e3p, S3, w, runs, 6000, live=False)
        assert t['ctlfresh'] > 0, ('e3: ctlfresh not counted', w, t)
        print('epoll_sim: e3\'s program, %d waiters and a re-adder: ctlfresh %d times in %d runs'
              % (w, t['ctlfresh'], runs))

if __name__ == '__main__':
    main()
