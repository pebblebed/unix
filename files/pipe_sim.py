# Copyright 2026 Pebblebed Management Company, LLC.
# The pipe's program on executions (HACKING.md, traps: check on
# executions before proving). The program is files/pipe.lean's prog_eq
# literal, run by model/Sem.lean's semantics on random interleavings in
# which a CPU now and then stalls for hundreds of steps. PIPE_SIZE and
# PIPE_BUF are 8 here, so that the ring fills and wraps in a few steps;
# the program's text is otherwise as the Lean has it.
#
# Checked after every step, of what files/pipe.lean is to prove:
#   ring       with a pipe's lock free: head and len in range, the bytes
#              written are the bytes read plus those held (wtot = rtot +
#              len), and the ring holds, in order from head, the bytes
#              written at positions rtot .. rtot + len - 1 (hist).
#   order      every byte a reader copies out is the next byte written
#              that no reader has had: hist[rtot + i], with rtot moved
#              by the count under the same section.
#   atomic     a write of at most PIPE_BUF bytes goes in as one run.
#   live       no instruction touches a pipe's words after the pipe is
#              freed (by a count of frees per pipe id, so a reuse of the
#              id does not hide it), and a pipe is freed with no end
#              open, no pin, nobody holding an end.
#   wakeup     a reader asleep (in sleepq_wait with the sequence word
#              still what it read) while the ring has bytes or no write
#              end is open has a wake on its way: some CPU has made that
#              true and not yet counted the reader channel's word up.
#              The same for a writer asleep with room for what it needs,
#              or with no read end open.
#   counted    the runs did the things: bytes moved, readers and writers
#              slept and were woken, pipes were freed, ends hung up.
#
# `nopin` is the close as files/pipe.c had it before 2026-11-12, with no
# pin across the closer's wake: `live` fails, the closer counting up a
# word of a pipe the other closer has freed.
#
# From the root:  python3 files/pipe_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T

S = 8                       # PIPE_SIZE and PIPE_BUF in the runs
NP = 2
PIPEWORDS = ('head', 'len', 'readers', 'writers', 'pins', 'rseq', 'wseq', 'owner')


def resize(t):
    if isinstance(t, tuple):
        if t[0] == '.sym' and t[1] in ('PIPE_SIZE', 'PIPE_BUF'):
            return ('.sym', t[1], S)
        return tuple(resize(x) for x in t)
    return t


def nopin(t):
    """The close before the pin: last is "no end open", decided once."""
    if isinstance(t, tuple):
        if t == ('.eq', ('.var', 'pn'), ('.lit', 0)): return ('.tt',)
        if t == ('.eq', ('.var', 'pn'), ('.lit', 1)): return ('.ne', ('.lit', 0), ('.lit', 0))
        return tuple(nopin(x) for x in t)
    return t


PROG0 = [resize(i) for i in T.load_prog(os.path.join(HERE, 'pipe.lean'))]


def L(c, x): return c['l'].get(x, 0)


def find(prog, pred):
    return [pc for pc, ins in enumerate(prog) if pred(ins)]


class Model:
    def __init__(self, prog, n, rng, weights):
        self.prog, self.n, self.rng, self.weights = prog, n, rng, weights
        self.g = {}
        self.cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
        self.gen = [0] * (NP + 1)               # frees of each pipe id
        self.pgen = [None] * n                  # the count when the CPU took `p`
        self.owe = [set() for _ in range(n)]    # wakes a CPU has made due and not made
        self.count = dict(steps=0, read=0, written=0, rsleep=0, wsleep=0, rwoken=0, wwoken=0,
                          freed=0, eof=0, epipe=0, intr=0, wrapped=0, full=0)
        # where a sleeper is: from the wait's first instruction to its loop's exit
        self.waits = []
        for pc in find(prog, lambda i: i[0] == '.assign' and i[1] == 'ws' and i[2][0] == '.sym'
                       and i[2][1] == 'SLEEPQ_WOKEN'):
            chan = prog[pc + 1][2][1]                      # the load of rseq or wseq
            assert prog[pc + 2][0] == '.br'
            self.waits.append((pc, prog[pc + 2][2], chan))
        assert len(self.waits) == 2, self.waits
        self.top = find(prog, lambda i: i[0] == '.choose' and i[1] == 'op')[0]
        # the allocator's stores: from its claim of the id to the last of them
        self.alloc = (find(prog, lambda i: i[0] == '.cas' and i[2][1] == 'plive')[0],
                      find(prog, lambda i: i[0] == '.store' and i[1][1] == 'rtot'
                           and 'np' in repr(i))[0])

    def gw(self, name, i): return self.g.get((name, i), 0)

    def pipe_of(self, ins, c):
        """The pipe an instruction's word belongs to, if it is a pipe's
        own word reached through `p`."""
        r = next((x for x in ins[1:] if isinstance(x, tuple) and x[0] == 'Ref.at'), None)
        if r is None: return None
        name, idx = T.ref(c, r)
        if 'np' in repr(r): return None                    # the allocator's own stores
        if name in PIPEWORDS: return idx
        if name == 'ring': return idx // S
        return None

    def step(self, k):
        c = self.cpus[k]; ins = self.prog[c['pc']]; h = ins[0]; cnt = self.count; g = self.g
        cnt['steps'] += 1
        pc = c['pc']
        # live: the pipe's words are touched only while this CPU's pipe is the one it took
        p = self.pipe_of(ins, c)
        if p is not None and not (ins[0] == '.xchg' and ins[2][1] == 'plive'):
            assert self.gw('plive', p) == 1 and self.pgen[k] == self.gen[p], \
                ('live: a freed pipe touched', pc, ins)
        if h == '.assign' and ins[1] == 'p':
            self.pgen[k] = self.gen[T.ev(c, ins[2])]
        val = 0
        if h == '.choose':
            x = ins[1]
            if x == 'op': val = self.rng.choices(range(11), weights=self.weights)[0]
            elif x == 'np': val = self.rng.randrange(NP + 1)
            elif x == 'n': val = self.rng.choice((0, 1, 2, 3, 5, S - 1, S, S + 1, S + 3))
            elif x == 'nb': val = 1 if self.rng.random() < 0.2 else 0
            elif x == 'sg': val = 1 if self.rng.random() < 0.01 else 0
            elif x == 'c': val = self.rng.randrange(256)
        # the facts of this instruction, before it runs
        if h == '.store':
            name, idx = T.ref(c, ins[1]); new = T.ev(c, ins[2])
            if name == 'rbuf':
                want = self.gw('hist', (L(c, 'gt') + L(c, 'i')) * (NP + 1) + L(c, 'p'))
                assert new == want, ('order: a byte read is not the next byte written', pc)
                cnt['read'] += 1
            if name == 'wtot' and 'np' not in repr(ins[1]):
                if L(c, 'n') <= S:
                    assert L(c, 'k') == L(c, 'n') and L(c, 'done') == 0, ('atomic', pc)
                cnt['written'] += L(c, 'k')
            if name == 'len' and 'np' not in repr(ins[1]):
                old = self.gw('len', idx)
                self.owe[k].add(('rseq', idx) if new > old else ('wseq', idx))
                if new == S: cnt['full'] += 1
            if name == 'head' and 'np' not in repr(ins[1]) and new < self.gw('head', idx):
                cnt['wrapped'] += 1
            if name == 'readers' and 'np' not in repr(ins[1]): self.owe[k].add(('wseq', idx))
            if name == 'writers' and 'np' not in repr(ins[1]): self.owe[k].add(('rseq', idx))
        if h == '.fetchAdd':
            name, idx = T.ref(c, ins[2])
            if name in ('rseq', 'wseq'): self.owe[k].discard((name, idx))
        if h == '.xchg' and ins[2][1] == 'plive':
            p = T.ev(c, ins[2][2])
            assert self.gw('readers', p) == 0 and self.gw('writers', p) == 0 and \
                self.gw('pins', p) == 0, ('live: freed with an end open or pinned', pc)
            for j, d in enumerate(self.cpus):
                assert L(d, 're') != p and L(d, 'we') != p, 'live: freed under a holder of an end'
            assert g.get(('boxr', 0), 0) != p and g.get(('boxw', 0), 0) != p
            self.gen[p] += 1; cnt['freed'] += 1
        if h == '.assign' and ins[1] == 'r' and ins[2][0] == '.sym':
            if ins[2][1] == 'ERR(EPIPE)': cnt['epipe'] += 1
            if ins[2][1] == 'ERR(ERESTARTSYS)': cnt['intr'] += 1
        if h == '.assign' and ins[1] == 'r' and ins[2] == ('.lit', 0): cnt['eof'] += 1
        was = self.asleep(c)
        T_step(self.prog, g, c, val)
        if c['pc'] == self.top: self.owe[k].clear()
        for lo, hi, chan in self.waits:
            if pc == lo: cnt['rsleep' if chan == 'rseq' else 'wsleep'] += was is None and \
                    self.asleep(c) is not None
            if lo <= pc < hi and c['pc'] == hi and L(c, 'ws') != 3:
                cnt['rwoken' if chan == 'rseq' else 'wwoken'] += 1

    def asleep(self, c):
        """(channel, pipe) if the CPU is in a wait whose word is still
        what it read: it would sleep, or is asleep."""
        for lo, hi, chan in self.waits:
            if lo <= c['pc'] < hi and L(c, 'ws') != 3 and self.gw(chan, L(c, 'p')) == L(c, 'sq'):
                return chan, L(c, 'p')
        return None

    def check(self):
        g = self.g
        for p in range(1, NP + 1):
            if self.gw('plive', p) != 1: continue
            if self.gw('owner', p) != 0: continue          # inside a section
            if any(self.alloc[0] < c['pc'] <= self.alloc[1] and L(c, 'np') == p
                   for c in self.cpus): continue           # being made
            hd, ln = self.gw('head', p), self.gw('len', p)
            assert hd < S and ln <= S, ('ring: out of range', p, hd, ln)
            assert self.gw('wtot', p) == self.gw('rtot', p) + ln, ('ring: count', p)
            for j in range(ln):
                assert self.gw('ring', p * S + (hd + j) % S) == \
                    self.gw('hist', (self.gw('rtot', p) + j) * (NP + 1) + p), ('ring: content', p, j)
            assert self.gw('readers', p) <= 1 and self.gw('writers', p) <= 1
        for k, c in enumerate(self.cpus):
            a = self.asleep(c)
            if a is None: continue
            chan, p = a
            assert self.gw('plive', p) == 1 and self.pgen[k] == self.gen[p], 'live: asleep on a freed pipe'
            if self.gw('owner', p) != 0: continue          # the condition is being changed
            if chan == 'rseq':
                due = self.gw('len', p) > 0 or self.gw('writers', p) == 0
            else:
                need = L(c, 'n') if L(c, 'n') <= S else 1
                due = S - self.gw('len', p) >= need or self.gw('readers', p) == 0
            if due:
                assert any((chan, p) in o for o in self.owe), \
                    ('wakeup: asleep with its condition true and no wake coming', chan, p, c['pc'])


def T_step(prog, g, c, val):
    """model/Sem.lean's step: TSO's with an empty buffer, flushed at once."""
    buf = []
    T.exec_tso(prog, g, buf, c, val)
    for e in buf:
        g[e[0]] = e[1]


BUSY = (6, 3, 6, 3, 6, 30, 30, 1, 1, 2, 2)    # mostly reads and writes
EVEN = (1,) * 11                                # ends made and closed all the time


def run(prog, rng, n, steps, weights):
    m = Model(prog, n, rng, weights)
    stall = {}
    for _ in range(steps):
        k = rng.randrange(n)
        if stall.get(k, 0) > 0:
            stall[k] -= 1; continue
        if rng.random() < 0.002: stall[k] = rng.randrange(300)
        m.step(k)
        m.check()
    return m


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    rng = random.Random(20261112)
    tot = {}
    for _ in range(runs):
        m = run(PROG0, rng, rng.randrange(2, 5), 40000, rng.choice((BUSY, EVEN)))
        for k, v in m.count.items(): tot[k] = tot.get(k, 0) + v
    for k in tot:
        assert tot[k] > 0, ('the runs never did', k, tot)
    print(f'pipe: {runs} runs, every check held after every step')
    print('  ' + ', '.join(f'{k} {v}' for k, v in tot.items()))
    bad = [nopin(i) for i in PROG0]
    assert bad != PROG0
    hit = 0
    for _ in range(runs * 2):
        try:
            run(bad, rng, rng.randrange(2, 5), 40000, EVEN)
        except AssertionError as e:
            assert 'live' in str(e), e
            hit += 1
    assert hit, 'nopin: expected a freed pipe touched'
    print(f'pipe, no pin across the closer\'s wake (files/pipe.c before 2026-11-12): '
          f'{hit} of {runs * 2} runs touched a freed pipe')


if __name__ == '__main__':
    main()
