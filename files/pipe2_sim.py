# Copyright 2026 Pebblebed Management Company, LLC.
"""files/pipe2_sim.py: the pipe's program on executions (PLAN.md,
p3, step 2a; HACKING.md, traps: check on executions before proving).

The program is files/pipe2.lean's prog_eq literal, run by model/Sem.lean's
semantics (model/tso_irq_sim.py's step, its buffer flushed at once). Here
PIPE_SIZE and PIPE_BUF are 8 and PIPE_RECS 3, so that the ring fills, wraps
and runs out of slots in a few steps; the text is otherwise as the Lean has
it.

Two kinds of run.

Interleavings, of 2 to 4 CPUs at random with stalls, each step checked:
  ring      with a pipe's lock free: head and len in range, the bytes
            written are those read and those held (wtot = rtot + len), and
            the ring holds, from head, the history's bytes from rtot.
  records   with the lock free: at most PIPE_RECS, the oldest slot in
            range, their lengths summing to len, each length at most its
            fill and each fill at most PIPE_BUF.
  peek      every byte a peek puts in the chunk is the history's byte at
            rtot + off + i: the piece's, and nothing is taken.
  commit    at a commit, the bytes the caller copied out since its last
            commit are the history's from rtot: what is taken is what the
            program got, in order, each once.
  count     a read call's count is the sum of its commits; a call whose
            copy faulted committed nothing of its open piece.
  read      every byte a socket's pipe_read puts in its buffer is the
            history's next.
  atomic    a write of at most PIPE_BUF goes in as one run.
  lock      a CPU inside a call of a pipe's lock or its call mutex has
            its pipe live (as the first program's simulator had it, deleted
            with that program); and no CPU sleeps holding a call mutex.
  wakeup    a reader asleep while a record is held or no writer is left,
            a writer asleep while its write would go in (room, and a slot
            or a merge) or no reader is left, has a wake coming.
  counted   the runs did the things.

One call at a time, on one CPU and pipe 1's file, against
files/pipe_linux_sim.py's model of the reference kernel (its PAGE and
SLOTS set to 8 and 3): random writes (some whose copy faults), reads
through the generic loop with chunks of 1 to 4 bytes into a buffer that
faults from a random byte, the writer's close; every answer, the bytes the
read wrote to the program's buffer and poll's readiness after each call
are the reference kernel's.

Mutants of the program, each of which must fail: `peektakes` (a peek
moves head as it copies), `commitall` (a commit takes the whole record),
`fillbylen` (the merge tests the record's length, not its fill),
`noempty` (a faulted write leaves no empty record), `pollbylen` (a read
end readable by bytes held), `waitpast` (a peek waits past the call's
first byte).

    python3 files/pipe2_sim.py [runs]
"""
import os
import random
import sys

sys.dont_write_bytecode = True          # no __pycache__ beside the modules it imports
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
sys.path.insert(0, HERE)
import tso_irq_sim as T          # noqa: E402
import pipe_linux_sim as LX      # noqa: E402

S = 8                            # PIPE_SIZE and PIPE_BUF in the runs
R = 3                            # PIPE_RECS
NP = 2
CH = 8192
ERR_MIN = 2 ** 64 - 4095
UNSET = 1000                     # a byte value no write makes
EFAULT = 2 ** 64 - 14
EAGAIN = 2 ** 64 - 11
PIPEWORDS = ('head', 'len', 'readers', 'writers', 'closed', 'rseq', 'wseq', 'rhead', 'rcnt')


def resize(t):
    if isinstance(t, tuple):
        if t[0] == '.sym' and t[1] in ('PIPE_SIZE', 'PIPE_BUF'):
            return ('.sym', t[1], S)
        if t[0] == '.sym' and t[1] == 'PIPE_RECS':
            return ('.sym', t[1], R)
        return tuple(resize(x) for x in t)
    return t


PROG = [resize(i) for i in T.load_prog(os.path.join(HERE, 'pipe2.lean'))]


def L(c, x): return c['l'].get(x, 0)


def find(prog, pred):
    return [pc for pc, ins in enumerate(prog) if pred(ins)]


def is_store(ins, name):
    return ins[0] == '.store' and ins[1][0] == 'Ref.at' and ins[1][1] == name


def step(prog, g, c, val):
    buf = []
    T.exec_tso(prog, g, buf, c, val)
    for e in buf:
        g[e[0]] = e[1]


class Landmarks:
    """The program's pcs that the checks name, found by their
    instructions, so that a change of the text moves them with it."""

    def __init__(self, prog):
        self.top = find(prog, lambda i: i[0] == '.choose' and i[1] == 'op')[0]
        self.waits = []
        for pc in find(prog, lambda i: i[0] == '.assign' and i[1] == 'ws' and i[2][0] == '.sym'
                       and i[2][1] == 'SLEEPQ_WOKEN'):
            chan = prog[pc + 1][2][1]
            assert prog[pc + 2][0] == '.br'
            self.waits.append((pc, prog[pc + 2][2], chan))
        assert len(self.waits) == 4, self.waits
        self.incall = set()
        self.tail = set()
        for pc in find(prog, lambda i: i == ('.assign', 'me', ('.cpu',))):
            self.incall |= set(range(pc, pc + 8))
        for pc in find(prog, lambda i: i[0] == '.xchg' and i[2][1] == 'owner'):
            self.incall |= {pc, pc + 1}
            self.tail.add(pc + 1)
        self.alloc = (find(prog, lambda i: i[0] == '.cas' and i[2][1] == 'plive')[0],
                      find(prog, lambda i: is_store(i, 'rtot') and 'np' in repr(i))[0])
        self.peek_put = find(prog, lambda i: is_store(i, 'rbuf') and i[1][2][2] == ('.var', 'i'))
        self.read_put = find(prog, lambda i: is_store(i, 'rbuf') and i[1][2][2] != ('.var', 'i'))
        self.commit_rtot = find(prog, lambda i: is_store(i, 'rtot') and ('.var', 'm') in i[2])
        self.read_rtot = find(prog, lambda i: is_store(i, 'rtot') and ('.var', 't') in i[2])
        self.file_start = find(prog, lambda i: i[0] == '.choose' and i[1] == 'fl')
        assert len(self.peek_put) == 1 and len(self.read_put) == 1, (self.peek_put, self.read_put)
        assert len(self.commit_rtot) == 1 and len(self.read_rtot) == 1 and len(self.file_start) == 1


class Model:
    def __init__(self, prog, n, rng, weights):
        self.prog, self.n, self.rng, self.weights = prog, n, rng, weights
        self.lm = Landmarks(prog)
        self.g = {}
        self.cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
        self.gen = [0] * (NP + 1)
        self.pgen = [None] * n
        self.owe = [set() for _ in range(n)]
        self.commits = [0] * n               # bytes committed in the CPU's read call
        self.count = dict(steps=0, peeked=0, committed=0, sockread=0, written=0, merged=0,
                          faultedwrite=0, emptyrec=0, faultedread=0, rsleep=0, wsleep=0,
                          rwoken=0, wwoken=0, freed=0, slotsfull=0, wrapped=0)

    def gw(self, name, i): return self.g.get((name, i), 0)

    def pipe_of(self, ins, c):
        r = next((x for x in ins[1:] if isinstance(x, tuple) and x[0] == 'Ref.at'), None)
        if r is None:
            return None
        name, idx = T.ref(c, r)
        if 'np' in repr(r):
            return None
        if name in PIPEWORDS:
            return idx
        if name == 'owner':
            return idx - NP if idx > NP else idx
        if name == 'ring':
            return idx // S
        if name in ('rlen', 'rfill'):
            return idx // R
        return None

    def choose(self, c, x):
        r = self.rng
        if x == 'op': return r.choices(range(12), weights=self.weights)[0]
        if x == 'np': return r.randrange(NP + 1)
        if x == 'n': return r.choice((0, 1, 2, 3, 4, 5, S - 1, S, S + 1))
        if x in ('nb', 'fw'): return 1 if r.random() < 0.25 else 0
        if x == 'sg': return 1 if r.random() < 0.01 else 0
        if x == 'c': return r.randrange(256)
        if x == 'kx': return r.randrange(4)
        if x == 'fl': return r.choice((S + 2, S + 2, r.randrange(S + 2)))
        return 0

    def step(self, k):
        c = self.cpus[k]; pc = c['pc']; ins = self.prog[pc]; h = ins[0]; g = self.g
        lm = self.lm; cnt = self.count
        cnt['steps'] += 1
        p = self.pipe_of(ins, c)
        if p is not None and not (ins[0] == '.xchg' and ins[2][1] == 'plive'):
            assert self.gw('plive', p) == 1 and self.pgen[k] == self.gen[p], \
                ('live: a freed pipe touched', pc, ins)
        if h == '.assign' and ins[1] == 'p':
            self.pgen[k] = self.gen[T.ev(c, ins[2])]
        val = self.choose(c, ins[1]) if h == '.choose' else 0
        if pc in lm.file_start:
            self.commits[k] = 0
        if h == '.store':
            name, idx = T.ref(c, ins[1]); new = T.ev(c, ins[2])
            p = L(c, 'p')
            if pc in lm.peek_put:
                want = self.gw('hist', (self.gw('rtot', p) + L(c, 'off') + L(c, 'i')) * (NP + 1) + p)
                assert new == want, ('peek: a byte peeked is not the piece\'s', pc)
                cnt['peeked'] += 1
            if pc in lm.read_put:
                want = self.gw('hist', (L(c, 'gt') + L(c, 'i')) * (NP + 1) + p)
                assert new == want, ('read: a byte read is not the next written', pc)
                cnt['sockread'] += 1
            if pc in lm.commit_rtot:
                base = c['id'] * CH + L(c, 'done')
                for j in range(L(c, 'm')):
                    assert g.get(('ubuf', base + j), 0) == \
                        self.gw('hist', (L(c, 'gt') + j) * (NP + 1) + p), \
                        ('commit: what is taken is not what the caller copied', pc, j)
                self.commits[k] += L(c, 'm')
                cnt['committed'] += L(c, 'm')
            if name == 'wtot' and 'np' not in repr(ins[1]):
                if L(c, 'n') <= S:
                    assert L(c, 'k') == L(c, 'n') and L(c, 'done') == 0, ('atomic', pc)
                cnt['written'] += L(c, 'k')
                cnt['merged'] += L(c, 'mg') != 0
            if name == 'len' and 'np' not in repr(ins[1]):
                old = self.gw('len', idx)
                if new > old: self.owe[k].add(('rseq', idx))
                if new < old: self.owe[k].add(('wseq', idx))
            if name == 'rcnt' and 'np' not in repr(ins[1]):
                old = self.gw('rcnt', idx)
                self.owe[k].add(('rseq', idx) if new > old else ('wseq', idx))
                if new == R: cnt['slotsfull'] += 1
                if new > old and L(c, 'fw') and L(c, 'op') == 6: cnt['emptyrec'] += 1
            if name == 'head' and 'np' not in repr(ins[1]) and new < self.gw('head', idx):
                cnt['wrapped'] += 1
            if name == 'readers' and 'np' not in repr(ins[1]): self.owe[k].add(('wseq', idx))
            if name == 'writers' and 'np' not in repr(ins[1]): self.owe[k].add(('rseq', idx))
        if h == '.fetchAdd':
            name, idx = T.ref(c, ins[2])
            if name in ('rseq', 'wseq'): self.owe[k].discard((name, idx))
        if h == '.xchg' and ins[2][1] == 'plive':
            q = T.ev(c, ins[2][2])
            assert self.gw('readers', q) == 0 and self.gw('writers', q) == 0, ('live: freed open', pc)
            assert self.gw('closed', q) == 2, ('live: freed early', pc)
            for d in self.cpus:
                assert (L(d, 're') != q or d['pc'] in (self.given_r(d))) and \
                    (L(d, 'we') != q or d['pc'] in self.given_w(d)), 'live: freed under a holder'
            self.gen[q] += 1; cnt['freed'] += 1
        was = self.asleep(c)
        step(self.prog, g, c, val)
        if c['pc'] == lm.top:
            if L(c, 'op') == 5 and L(c, 're') == 1:
                assert self.commits[k] == L(c, 'done'), \
                    ('count: a read\'s count is not what it committed', self.commits[k], L(c, 'done'))
                if L(c, 'r') < ERR_MIN and L(c, 'j') < L(c, 'r'):
                    cnt['faultedread'] += 1
            if L(c, 'op') == 6 and L(c, 'fw') and L(c, 'cm') and L(c, 'n'):
                cnt['faultedwrite'] += 1
            self.owe[k].clear()
        for lo, hi, chan in lm.waits:
            if pc == lo:
                cnt['rsleep' if chan == 'rseq' else 'wsleep'] += was is None and self.asleep(c) is not None
            if lo <= pc < hi and c['pc'] == hi and L(c, 'ws') != 3:
                cnt['rwoken' if chan == 'rseq' else 'wwoken'] += 1

    def given_r(self, d):
        # an end given to the box is the box's from the exchange on
        cas = find(self.prog, lambda i: i[0] == '.cas' and i[2] == ('Ref.scalar', 'boxr'))[0]
        return {cas + 2} | ({cas + 1} if L(d, 'bx') == 0 else set())

    def given_w(self, d):
        cas = find(self.prog, lambda i: i[0] == '.cas' and i[2] == ('Ref.scalar', 'boxw'))[0]
        return {cas + 2} | ({cas + 1} if L(d, 'bx') == 0 else set())

    def asleep(self, c):
        for lo, hi, chan in self.lm.waits:
            if lo <= c['pc'] < hi and L(c, 'ws') != 3 and self.gw(chan, L(c, 'p')) == L(c, 'sq'):
                return chan, L(c, 'p')
        return None

    def would_write(self, c, p):
        """Whether the sleeper's write would go in now: room and a slot or
        a merge; a faulted write's (pipe_write_fault) a slot or a merge
        alone, its bytes taking no room."""
        n = L(c, 'n'); ln = self.gw('len', p); rc = self.gw('rcnt', p)
        need = n if n <= S else 1
        mg = False
        if n < S and rc != 0:
            last = (self.gw('rhead', p) + rc - 1) % R
            mg = self.gw('rfill', p * R + last) + n <= S
        if L(c, 'op') == 6 and L(c, 'fw') and L(c, 'cm') and n:
            return mg or rc < R
        return S - ln >= need and (mg or rc < R)

    def check(self):
        lm = self.lm
        for p in range(1, NP + 1):
            if self.gw('plive', p) != 1 or self.gw('owner', p) != 0:
                continue
            if any(lm.alloc[0] < c['pc'] <= lm.alloc[1] and L(c, 'np') == p for c in self.cpus):
                continue
            hd, ln = self.gw('head', p), self.gw('len', p)
            assert hd < S and ln <= S, ('ring: out of range', p, hd, ln)
            assert self.gw('wtot', p) == self.gw('rtot', p) + ln, ('ring: count', p)
            for j in range(ln):
                assert self.gw('ring', p * S + (hd + j) % S) == \
                    self.gw('hist', (self.gw('rtot', p) + j) * (NP + 1) + p), ('ring: content', p, j)
            rh, rc = self.gw('rhead', p), self.gw('rcnt', p)
            assert rh < R and rc <= R, ('records: out of range', p, rh, rc)
            total = 0
            for j in range(rc):
                s = (rh + j) % R
                rl, rf = self.gw('rlen', p * R + s), self.gw('rfill', p * R + s)
                assert rl <= rf <= S, ('records: a length past its fill or a fill past a page', p, s)
                total += rl
            assert total == ln, ('records: their lengths are not the bytes held', p, total, ln)
        for k, c in enumerate(self.cpus):
            if c['pc'] in lm.incall:
                l = L(c, 'l'); q = l - NP if l > NP else l
                assert q == L(c, 'p') and self.gw('plive', q) == 1 and self.pgen[k] == self.gen[q], \
                    ('lock: inside a call of a freed pipe\'s lock', c['pc'], l)
            a = self.asleep(c)
            if a is None:
                continue
            chan, p = a
            assert self.gw('owner', p + NP) != c['id'] + 1, ('lock: asleep holding the call mutex', c['pc'])
            assert self.gw('plive', p) == 1 and self.pgen[k] == self.gen[p], 'live: asleep on a freed pipe'
            if self.gw('owner', p) != 0:
                continue
            if chan == 'rseq':
                due = self.gw('rcnt', p) > 0 or self.gw('writers', p) == 0
            else:
                due = self.would_write(c, p) or self.gw('readers', p) == 0
            if due:
                assert any((chan, p) in o for o in self.owe), \
                    ('wakeup: asleep with its condition true and no wake coming', chan, p, c['pc'])


BUSY = (6, 2, 6, 2, 6, 30, 30, 1, 1, 2, 2, 30)
EVEN = (1,) * 12


def run(prog, rng, n, steps, weights):
    m = Model(prog, n, rng, weights)
    stall = {}
    for _ in range(steps):
        k = rng.randrange(n)
        if stall.get(k, 0) > 0:
            stall[k] -= 1; continue
        if rng.random() < 0.002: stall[k] = rng.randrange(300)
        m.step(k)
        if m.cpus[k]['pc'] in m.lm.tail and rng.random() < 0.05: stall[k] = rng.randrange(300)
        m.check()
    return m


# ---- one call at a time, against the reference kernel ------------------

class Scripted(Model):
    """One CPU, its choices given."""

    def __init__(self, prog):
        super().__init__(prog, 1, random.Random(0), EVEN)
        self.script = {}
        self.bytes = []

    def choose(self, c, x):
        if x == 'c':
            return self.bytes.pop(0)
        return self.script.get(x, 0)

    def call(self, **script):
        self.script = script
        c = self.cpus[0]
        while c['pc'] != self.lm.top:                # the CPU's start, the first time
            self.step(0)
        self.step(0)                                 # the choice of the operation
        for _ in range(200000):
            self.step(0)
            self.check()
            if c['pc'] == self.lm.top:
                return c
        raise AssertionError('a call did not come back')


def ours_read_answer(c):
    if L(c, 'done'):
        return L(c, 'done')
    r = L(c, 'r')
    if r < ERR_MIN and L(c, 'j') < r:
        return LX.EFAULT
    if r >= ERR_MIN:
        return {EAGAIN: LX.EAGAIN}.get(r, r)
    return 0


def against_linux(prog, rng, runs):
    LX.PAGE, LX.SLOTS = S, R
    stats = dict(calls=0, faulted=0)
    for _ in range(runs):
        m = Scripted(prog)
        c = m.cpus[0]
        m.call(op=0, np=1)                          # pipe 1, a pipe's file
        assert L(c, 're') == 1 and L(c, 'we') == 1
        lx = LX.Linux()
        for _ in range(rng.randint(1, 30)):
            what = rng.random()
            if what < 0.45 and lx.writers:
                room = S - lx.live()
                n = rng.choice((room, rng.randint(0, room), rng.randint(0, min(room, 3))))
                src = [rng.randrange(256) for _ in range(n)]
                fault = n > 0 and rng.random() < 0.25
                valid = rng.randrange(n) if fault else n
                m.bytes = list(src)
                m.call(op=6, n=n, nb=1, fw=int(fault))
                ours = L(c, 'r'); theirs = lx.write(src, valid)
                ours = LX.EFAULT if ours == EFAULT else LX.EAGAIN if ours == EAGAIN else ours
                what = f'write {n}' + (f' faulting at {valid}' if fault else '')
            elif what < 0.95:
                n = rng.randint(1, S + 1)
                valid = n if rng.random() < 0.5 else rng.randrange(n + 1)
                kx = rng.randint(1, 4)
                # blocking whenever the reference kernel would not block, so a
                # read that waited past its first byte would not come back
                nb = 0 if (lx.live() > 0 or not lx.writers) and rng.random() < 0.5 else 1
                for i in range(S + 2):
                    m.g[('ubuf', i)] = UNSET
                m.call(op=5, n=n - 1, nb=nb, kx=kx - 1, fl=valid)
                out = {}
                theirs = lx.read(n, valid, out)
                ours = ours_read_answer(c)
                mine = {i: m.g[('ubuf', i)] for i in range(S + 2) if m.g[('ubuf', i)] != UNSET}
                assert mine == out, (f'read {n} faulting at {valid}, chunks of {kx}: the program\'s '
                                     f'buffer is not the reference kernel\'s: {mine} against {out}')
                stats['faulted'] += valid < n
                what = f'read {n} faulting at {valid}, chunks of {kx}'
            else:
                m.call(op=8)
                lx.writers = 0
                ours = theirs = None
                what = 'the writer\'s close'
            stats['calls'] += 1
            assert ours == theirs, f'{what}: the reference kernel answers {theirs}, this one {ours}'
            m.call(op=9)                                # the program's own poll of the read end
            assert ((L(c, 'ev') & 1) != 0) == lx.readable(), f'after {what}: poll differs'
    return stats


# ---- mutants -------------------------------------------------------------

def mutate(prog, name):
    out = list(prog)
    hits = 0
    if name == 'peektakes':
        # a peek's copy moves head by the bytes it peeked: replace the
        # assignment of `end` with a store of head
        pcs = find(prog, lambda i: i == ('.assign', 'end', ('.lit', 0)))
        pc = pcs[0]
        out[pc] = ('.store', ('Ref.at', 'head', ('.var', 'p')),
                   ('.mod', ('.add', ('.var', 'hd'), ('.var', 'got')), ('.sym', 'PIPE_SIZE', S)))
        hits = 1
    elif name == 'commitall':
        for pc, ins in enumerate(prog):
            if is_store(ins, 'rlen') and ins[2] == ('.sub', ('.var', 'rl'), ('.var', 'm')):
                out[pc] = ('.store', ins[1], ('.lit', 0)); hits += 1
    elif name == 'fillbylen':
        for pc, ins in enumerate(prog):
            if ins[0] == '.load' and ins[1] == 'lf':
                out[pc] = ('.load', 'lf', ('Ref.at', 'rlen', ins[2][2])); hits += 1
    elif name == 'noempty':
        for pc, ins in enumerate(prog):
            if is_store(ins, 'rcnt') and ins[2] == ('.add', ('.var', 'rc'), ('.lit', 1)) and \
                    is_store(prog[pc - 1], 'rfill') and prog[pc - 1][2] == ('.lit', 0):
                out[pc] = ('.assign', '_', ('.lit', 0)); hits += 1
    elif name == 'pollbylen':
        for pc, ins in enumerate(prog):
            if ins[0] == '.load' and ins[1] == 'rc' and prog[pc + 1][0] == '.load' and \
                    prog[pc + 1][1] == 'wr':
                out[pc] = ('.load', 'rc', ('Ref.at', 'len', ins[2][2])); hits += 1
    elif name == 'waitpast':
        for pc, ins in enumerate(prog):
            if ins[0] == '.br' and ins[1] == ('.or', ('.eq', ('.var', 'wr'), ('.lit', 0)),
                                              ('.eq', ('.var', 'first'), ('.lit', 0))):
                out[pc] = ('.br', ('.eq', ('.var', 'wr'), ('.lit', 0)), ins[2]); hits += 1
    assert hits >= 1, (name, 'not applied')
    return out


MUTANTS = ('peektakes', 'commitall', 'fillbylen', 'noempty', 'pollbylen', 'waitpast')


def fails(prog, rng, runs):
    try:
        against_linux(prog, rng, runs)
    except AssertionError as e:
        return str(e)
    for _ in range(runs // 4 + 1):
        try:
            run(prog, rng, rng.randrange(2, 5), 20000, rng.choice((BUSY, EVEN)))
        except AssertionError as e:
            return str(e)
    return None


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    rng = random.Random(20261120)
    tot = {}
    for _ in range(runs):
        m = run(PROG, rng, rng.randrange(2, 5), 40000, rng.choice((BUSY, EVEN)))
        for k, v in m.count.items():
            tot[k] = tot.get(k, 0) + v
    for k in tot:
        assert tot[k] > 0, ('the runs never did', k, tot)
    print(f'pipe2: {runs} runs, every check held after every step')
    print('  ' + ', '.join(f'{k} {v}' for k, v in tot.items()))
    st = against_linux(PROG, rng, runs * 50)
    print(f'pipe2 against the reference kernel: {st["calls"]} calls ({st["faulted"]} reads faulting),'
          ' every answer, the program\'s bytes and poll its')
    for name in MUTANTS:
        why = fails(mutate(PROG, name), random.Random(7), runs * 10)
        assert why, f'mutant {name} not caught'
        print(f'pipe2, mutant {name} caught: {why[:150]}')


if __name__ == '__main__':
    main()
