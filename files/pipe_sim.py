# Copyright 2026 Pebblebed Management Company, LLC.
# The pipe's program on executions (HACKING.md, traps: check on
# executions before proving). The program is files/pipe.lean's prog_eq
# literal, run by model/Sem.lean's semantics on random interleavings in
# which a CPU now and then stalls for hundreds of steps, at any pc and,
# more often, at the pc after a release of the lock. PIPE_SIZE and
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
#              open, nobody holding an end.
#   lock       no CPU is inside a call of a freed pipe's lock: the
#              lock's own words included, which the listing does not
#              have. To a client a release is one exchange of the owner
#              word (concurrency/adaptive_spec.lean); the real release
#              goes on to load the lock's waiters word and, if it is
#              set, its class and its turnstile, and the real acquire
#              reads the same words between its attempts. Those
#              instructions stand, in the listing, at the abstract
#              acquire's eight pcs and at the pc after the exchange
#              (adaptive_spec's acquireMap and releaseMap), so the
#              check is of every CPU at one of those: the pipe its `l`
#              names is allocated and is the one it took
#              (concurrency/adaptive_outlive.lean's `LockOutlives`;
#              files/pipe_safe.lean's `lock_outlives`).
#   wakeup     a reader asleep (in sleepq_wait with the sequence word
#              still what it read) while the ring has bytes or no write
#              end is open has a wake on its way: some CPU has made that
#              true and not yet counted the reader channel's word up.
#              The same for a writer asleep with room for what it needs,
#              or with no read end open.
#   by pc      the invariant as the proof is to state it, stage one: who
#              holds a pipe's lock; who has a stake in a pipe (an end, a
#              closer's reference from its count's store to its count
#              of `closed`, the one who frees it, the one who makes
#              it), every stake in a live pipe and every instruction on
#              a pipe's word at a pc with one; the counts of ends as
#              sums over the CPUs and the boxes, and `closed` as two
#              less the references; a freer or a maker alone with its
#              pipe.
#   ring by pc stage two, files/pipe_ring.lean's `RI`: a pipe's ring is
#              its history from rtot unless a CPU is in one of three
#              windows on it; what a reader, a writer and the maker
#              have loaded and copied, by pc; a write of at most
#              PIPE_BUF the whole of its call.
#   wake by pc stage three: a sleeper whose sequence word is still what
#              it read has its condition false or a CPU owes its
#              channel a wake (it is between the store that made the
#              condition true and its count of the sequence); what a
#              read, a write and a poll decide on is the pipe's word
#              under the lock.
#   counted    the runs did the things: bytes moved, readers and writers
#              slept and were woken, pipes were freed, ends hung up.
#
# Two mutants, both of files/pipe_pinned.txt, the listing before p4
# (PLAN.md, p4), whose close decided the free under the pipe's own
# lock. `pinned` is that listing as it was: every check of the words
# the listing names holds, and `lock` fails. The schedule, both ends
# closed together by W and R: W counts its end down, pins, releases,
# wakes, takes the lock again, unpins, finds R's end still open and
# makes its last release's exchange; R takes the lock, counts its end
# down, finds no end and no pin, releases and frees; W is still at
# the pc after its exchange, where the real release loads the lock's
# waiters word, in memory now free. `nopin` is `pinned` with the pin
# taken out, the close as files/pipe.c had it before 2026-11-12:
# `live` fails, the closer counting up a word of a pipe the other
# closer has freed.
#
# From the root:  python3 files/pipe_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T

S = 8                       # PIPE_SIZE and PIPE_BUF in the runs
NP = 2
PIPEWORDS = ('head', 'len', 'readers', 'writers', 'pins', 'closed', 'rseq', 'wseq', 'owner')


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
PINNED = [resize(i) for i in T.load_prog(os.path.join(HERE, 'pipe_pinned.txt'))]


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
        # inside a call of the lock: the abstract acquire's eight
        # instructions, the release's exchange and the pc after it
        self.incall = set(); self.tail = set()
        for pc in find(prog, lambda i: i == ('.assign', 'me', ('.cpu',))):
            self.incall |= set(range(pc, pc + 8))
        for pc in find(prog, lambda i: i[0] == '.xchg' and i[2][1] == 'owner'):
            self.incall |= {pc, pc + 1}
            self.tail.add(pc + 1)
        assert len(self.incall) == 8 * len(find(prog, lambda i: i == ('.assign', 'me', ('.cpu',)))) + \
            2 * len(find(prog, lambda i: i[0] == '.xchg' and i[2][1] == 'owner'))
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
            assert self.prog is not PROG0 or self.gw('closed', p) == 2, ('live: freed early', pc)
            for d in self.cpus:
                # an end given to the box is the box's: the giver's local is stale
                # from its exchange (27 with `bx` zero, 28; 40, 41) to its clearing
                gr = d['pc'] == 28 or (d['pc'] == 27 and L(d, 'bx') == 0)
                gw = d['pc'] == 41 or (d['pc'] == 40 and L(d, 'bx') == 0)
                assert (L(d, 're') != p or gr) and (L(d, 'we') != p or gw), \
                    'live: freed under a holder of an end'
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

    def check_lock(self):
        for k, c in enumerate(self.cpus):
            if c['pc'] in self.incall:
                l = L(c, 'l')
                assert l == L(c, 'p') and self.gw('plive', l) == 1 and self.pgen[k] == self.gen[l], \
                    ('lock: inside a call of a freed pipe\'s lock', c['pc'], l)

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



# ---- the invariant by pc, as files/pipe.lean is to state it (stage one:
# who may touch a pipe, and the three counts)

def rng_(lo, hi): return set(range(lo, hi + 1))

HELD_PLAIN = (rng_(65, 82) | rng_(87, 89) | {93, 94, 98, 99} | {62} |
              rng_(138, 140) | rng_(149, 157) | {164, 165} | rng_(183, 199) | {135} |
              rng_(219, 225) | {216} | rng_(250, 256) | {247} |
              rng_(279, 281) | {276} | rng_(302, 304) | {299})
HELD_CAS = {61, 134, 215, 246, 275, 298}               # holding if the exchange found it free
MAKING = rng_(9, 16)                                     # the allocator's stores, `ok` zero
MAKER_R = {17, 19, 20}                           # made, the read end not yet in `re`
MAKER_W = {17, 19, 20, 21}
REL1, REL2 = rng_(210, 234), rng_(241, 265)


def holds(c):
    return c['pc'] in HELD_PLAIN or (c['pc'] in HELD_CAS and L(c, 'old') == 0)


def r_end(c, p):
    pc = c['pc']
    given = pc == 28 or (pc == 27 and L(c, 'bx') == 0)      # in the box already
    return (L(c, 're') == p and not given) or (209 <= pc <= 221 and L(c, 'p') == p) or \
        (pc in MAKER_R and L(c, 'np') == p)


def w_end(c, p):
    pc = c['pc']
    given = pc == 41 or (pc == 40 and L(c, 'bx') == 0)
    return (L(c, 'we') == p and not given) or (240 <= pc <= 255 and L(c, 'p') == p) or \
        (pc in MAKER_W and L(c, 'np') == p)


def closing(c, p):
    """A closer's reference: from its count's store, through its
    release and its wake, to its count of `closed`."""
    pc = c['pc']
    return (222 <= pc <= 230 or 256 <= pc <= 261) and L(c, 'p') == p


def freer(c, p):
    pc = c['pc']
    return L(c, 'p') == p and (pc in (232, 263) or (pc in (231, 262) and L(c, 'o') == 1))


def making(c, p):
    return c['pc'] in MAKING and (c['pc'] != 9 or L(c, 'ok') == 0) and L(c, 'np') == p


def stake(c, p):
    return r_end(c, p) or w_end(c, p) or closing(c, p) or freer(c, p) or making(c, p)


def check_pc(m):
    g = m.g
    for c in m.cpus:
        pc = c['pc']
        if pc in REL1: assert L(c, 'rdr') == 1, ('rdr', pc)
        if pc in REL2: assert L(c, 'rdr') == 0, ('rdr', pc)
        if holds(c):
            assert L(c, 'l') == L(c, 'p') and m.gw('owner', L(c, 'l')) == c['id'] + 1, ('held', pc)
    for p in range(1, NP + 1):
        hs = [c for c in m.cpus if holds(c) and L(c, 'p') == p]
        assert len(hs) <= 1, ('mutex', p)
        if m.gw('owner', p) != 0: assert len(hs) == 1, ('owner without a holder', p)
        st = [c for c in m.cpus if stake(c, p)]
        boxed = (g.get(('boxr', 0), 0) == p) + (g.get(('boxw', 0), 0) == p)
        if st or boxed:
            assert m.gw('plive', p) == 1, ('a stake in a pipe not live', p, [c['pc'] for c in st])
        fr = [c for c in m.cpus if freer(c, p)]
        mk = [c for c in m.cpus if making(c, p)]
        if fr or mk:
            assert len(st) == 1 and not boxed, ('a freer or a maker with company', p,
                                                 [c['pc'] for c in st])
        if fr:
            assert m.gw('readers', p) == 0 and m.gw('writers', p) == 0 and m.gw('closed', p) == 2
        if m.gw('plive', p) == 1 and not mk:
            assert m.gw('readers', p) == sum(r_end(c, p) for c in m.cpus) + \
                (g.get(('boxr', 0), 0) == p), ('readers', p)
            assert m.gw('writers', p) == sum(w_end(c, p) for c in m.cpus) + \
                (g.get(('boxw', 0), 0) == p), ('writers', p)
            assert m.gw('closed', p) + sum(r_end(c, p) + w_end(c, p) + closing(c, p) for c in m.cpus) \
                + boxed == 2, ('closed', p)
    # every instruction that names a pipe's word is at a pc with a stake in it
    for c in m.cpus:
        ins = m.prog[c['pc']]
        p = m.pipe_of(ins, c)
        if p is not None:
            assert 1 <= p <= NP and stake(c, p), ('access without a stake', c['pc'], ins)
    # and every CPU inside a call of the lock has a stake in the lock's pipe
    for c in m.cpus:
        if c['pc'] in m.incall:
            assert stake(c, L(c, 'l')), ('in a call of the lock without a stake', c['pc'])


# ---- stage two: the ring by pc. A pipe's ring is as `check` says (in
# range, counted, its bytes the history's from rtot) unless a CPU is in
# one of three windows on it: the maker between its store of head and of
# rtot, a reader between its stores of head and of rtot, a writer
# between its stores of len and of wtot. A CPU in a section knows by pc
# what it has loaded and copied.
CH = 8192


def ring_ok(m, p, hd, ln, rt, wt):
    assert hd < S and ln <= S, ('ring: range', p, hd, ln)
    assert wt == rt + ln, ('ring: count', p)
    for j in range(ln):
        assert m.gw('ring', p * S + (hd + j) % S) == m.gw('hist', (rt + j) * (NP + 1) + p), \
            ('ring: content', p, j)


def dirty_on(c, p):
    pc = c['pc']
    return (L(c, 'np') == p and 11 <= pc <= 13) or (L(c, 'p') == p and pc in (80, 81, 197))


def check_ring_pc(m):
    g = m.g
    assert g.get(('boxr', 0), 0) <= NP and g.get(('boxw', 0), 0) <= NP
    for p in range(1, NP + 1):
        if not any(dirty_on(c, p) for c in m.cpus):
            ring_ok(m, p, m.gw('head', p), m.gw('len', p), m.gw('rtot', p), m.gw('wtot', p))
    for c in m.cpus:
        pc = c['pc']; p = L(c, 'p'); B = c['id'] * CH
        l = lambda x: L(c, x)
        H = lambda x: m.gw('hist', x * (NP + 1) + p)
        R = lambda x: m.gw('ring', p * S + x % S)
        for x in ('re', 'we', 'np', 'p'): assert l(x) <= NP, ('id', x, pc)
        np_ = l('np')
        # the maker
        if 11 <= pc <= 13: assert m.gw('head', np_) == 0, ('mk head', pc)
        if 12 <= pc <= 13: assert m.gw('len', np_) == 0, ('mk len', pc)
        if pc == 13: assert l('gt') == m.gw('wtot', np_), ('mk gt', pc)
        # the reader
        if 54 <= pc <= 85: assert l('n') < 4098
        if 66 <= pc <= 80: assert l('ln') == m.gw('len', p), ('r ln', pc)
        if pc == 68: assert l('got') == l('n')
        if pc == 70: assert l('got') == l('ln')
        if pc in (69, 70): assert l('ln') < l('n')
        if 71 <= pc <= 82: assert l('got') <= l('ln') and l('got') <= l('n'), ('r got', pc)
        if 72 <= pc <= 79: assert l('hd') == m.gw('head', p), ('r hd', pc)
        if 73 <= pc <= 81: assert l('gt') == m.gw('rtot', p), ('r gt', pc)
        if 74 <= pc <= 78: assert l('i') <= l('got')
        if 75 <= pc <= 77: assert l('i') < l('got')
        if 79 <= pc <= 82: assert l('i') == l('got')
        if 74 <= pc <= 82:
            for j in range(l('i')):
                assert g.get(('rbuf', B + j), 0) == H(l('gt') + j), ('r copied', pc, j)
        if pc == 76: assert l('c') == H(l('gt') + l('i')), ('r c', pc)
        if pc == 77: assert g.get(('rbuf', B + l('i')), 0) == H(l('gt') + l('i')), ('r put', pc)
        if pc in (80, 81):
            ring_ok(m, p, m.gw('head', p), l('ln') - l('got'), l('gt') + l('got'), m.gw('wtot', p))
        if pc == 81: assert m.gw('len', p) == l('ln') - l('got')
        if pc == 82: assert m.gw('rtot', p) == l('gt') + l('got')
        # the writer
        if 120 <= pc <= 203: assert l('n') < 4098
        if 123 <= pc <= 124: assert l('i') < l('n')
        if 128 <= pc <= 201 and l('n') <= S: assert l('done') in (0, l('n')), ('w whole', pc)
        if 129 <= pc <= 198: assert l('done') < l('n'), ('w done', pc)
        if 150 <= pc <= 165 or 183 <= pc <= 196:
            assert l('ln') == m.gw('len', p) and l('ln') <= S, ('w ln', pc)
        if 151 <= pc <= 199: assert l('room') == S - l('ln'), ('w room', pc)
        if pc == 152: assert l('need') == 1
        if pc == 153: assert l('n') <= S
        if pc == 154: assert l('need') == l('n')
        if 155 <= pc <= 199 and l('n') <= S: assert l('need') == l('n'), ('w need', pc)
        if 183 <= pc <= 199: assert l('need') <= l('room'), ('w fits', pc)
        if pc == 184: assert l('k') == l('n') - l('done')
        if pc == 185: assert l('room') < l('n') - l('done')
        if pc == 186: assert l('k') == l('room') and l('room') < l('n') - l('done')
        if 187 <= pc <= 198:
            assert l('k') <= l('room') and l('k') <= l('n') - l('done'), ('w k', pc)
            if l('n') <= S: assert l('k') == l('n'), ('w atomic', pc)
        if 188 <= pc <= 199: assert l('hd') == m.gw('head', p), ('w hd', pc)
        if 189 <= pc <= 197: assert l('gt') == m.gw('wtot', p), ('w gt', pc)
        if 190 <= pc <= 195: assert l('i') <= l('k')
        if 191 <= pc <= 194: assert l('i') < l('k')
        if 196 <= pc <= 198: assert l('i') == l('k')
        if 190 <= pc <= 198:
            for j in range(l('i')):
                assert R(l('hd') + l('ln') + j) == H(l('gt') + j) == \
                    g.get(('wbuf', B + l('done') + j), 0), ('w copied', pc, j)
        if 192 <= pc <= 194: assert l('c') == g.get(('wbuf', B + l('done') + l('i')), 0)
        if 193 <= pc <= 194: assert R(l('hd') + l('ln') + l('i')) == l('c')
        if pc == 194: assert H(l('gt') + l('i')) == l('c')
        if pc == 197:
            assert m.gw('len', p) == l('ln') + l('k')
            ring_ok(m, p, m.gw('head', p), l('ln') + l('k'), m.gw('rtot', p), l('gt') + l('k'))
        if pc == 198: assert m.gw('wtot', p) == l('gt') + l('k')



# ---- stage three: the wake by pc. A sleeper on a channel whose
# sequence word is still what it read has its condition false, or some
# CPU owes that channel a wake: it has stored what made the condition
# true and has not yet counted the sequence up. And what a reader, a
# writer and a poll decide on is the pipe's word, read under the lock.
def owe_r(c, p):
    """Owes rseq of p a wake: a writer from its store of len, the closer
    of a write end from its store of the count."""
    pc = c['pc']
    return L(c, 'p') == p and (197 <= pc <= 200 or pc in (256, 257, 260))


def owe_w(c, p):
    pc = c['pc']
    return L(c, 'p') == p and (81 <= pc <= 83 or pc in (222, 225, 226, 227))


def check_wake_pc(m):
    g = m.g
    for c in m.cpus:
        pc = c['pc']; p = L(c, 'p'); l = lambda x: L(c, x)
        ln, wr, rd = m.gw('len', p), m.gw('writers', p), m.gw('readers', p)
        # a reader with nothing to read
        if pc in (87, 88, 89, 93, 94, 98, 99): assert ln == 0, ('e len', pc)
        if pc in (88, 89, 93, 94, 98, 99): assert l('wr') == wr, ('e wr', pc)
        if pc == 89: assert l('wr') == 0
        if pc in (93, 94, 98, 99): assert l('wr') != 0
        if 99 <= pc <= 108:
            assert l('sq') <= m.gw('rseq', p), ('sq ahead', pc)
            if m.gw('rseq', p) == l('sq'):
                assert (ln == 0 and wr != 0) or any(owe_r(o, p) for o in m.cpus), \
                    ('reader asleep, condition true, no wake owed', pc, p)
        # a writer
        hw = 149 <= pc <= 157 or 164 <= pc <= 165 or 183 <= pc <= 199     # the lock held
        if 139 <= pc <= 140 or hw: assert l('rd') == rd, ('f rd', pc)
        if pc == 140: assert l('rd') == 0
        if hw: assert l('rd') != 0
        if pc in (156, 157, 164, 165):
            assert l('ln') == ln and l('room') == S - l('ln') and l('room') < l('need'), ('f room', pc)
        if 165 <= pc <= 174:
            assert l('sq') <= m.gw('wseq', p), ('sq ahead', pc)
            if m.gw('wseq', p) == l('sq'):
                assert (S - ln < l('need') and rd != 0) or any(owe_w(o, p) for o in m.cpus), \
                    ('writer asleep, condition true, no wake owed', pc, p)
        # the polls
        if 280 <= pc <= 281: assert l('ln') == ln
        if pc == 281: assert l('wr') == wr
        if pc == 289: assert l('ev') == (1 if l('ln') != 0 else 0) + (16 if l('wr') == 0 else 0)
        if 303 <= pc <= 304: assert l('ln') == ln
        if pc == 304: assert l('rd') == rd
        if pc == 312: assert l('ev') == (4 if l('ln') < S else 0) + (8 if l('rd') == 0 else 0)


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
        # the real release's instructions after its exchange stand here: a
        # CPU is as likely to lose its timeslice among them as anywhere
        if m.cpus[k]['pc'] in m.tail and rng.random() < 0.05: stall[k] = rng.randrange(300)
        m.check()
        m.check_lock()
        if prog is PROG0:
            check_pc(m); check_ring_pc(m); check_wake_pc(m)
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
    hit = 0
    for _ in range(runs * 2):
        try:
            run(PINNED, rng, rng.randrange(2, 5), 40000, EVEN)
        except AssertionError as e:
            assert 'lock:' in str(e), e
            hit += 1
    assert hit, 'pinned: expected a call of the lock on a freed pipe'
    print(f'pipe, the free decided under the pipe\'s own lock (files/pipe.c to 2026-11-16): '
          f'{hit} of {runs * 2} runs were inside a call of a freed pipe\'s lock, and no other check failed')
    bad = [nopin(i) for i in PINNED]
    assert bad != PINNED
    hit = both = 0
    for _ in range(runs * 2):
        try:
            run(bad, rng, rng.randrange(2, 5), 40000, EVEN)
        except AssertionError as e:
            assert 'live' in str(e) or 'lock:' in str(e), e
            hit += 'live' in str(e); both += 1
    assert hit, 'nopin: expected a freed pipe touched'
    print(f'pipe, no pin across the closer\'s wake (files/pipe.c before 2026-11-12): '
          f'{hit} of {runs * 2} runs touched a freed pipe, {both - hit} more were in its lock')


if __name__ == '__main__':
    main()
