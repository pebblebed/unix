#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""The virtqueue on executions (devices/virtio/virtq.lean; PLAN.md, n1i).

Reads the program out of virtq.lean's `prog_eq` literal, so the text
run here is the text the proofs are about, and runs the machine of
virtq.lean: the driver's instructions and the device's moves, chosen
at random, with now and then a long stall of one side.

  python3 devices/virtio/virtq_sim.py            every mode below
  python3 devices/virtio/virtq_sim.py contract   the device within its
      contract (`Dev`): every clause of PI, PLoc, CG and CL
      (virtq_inv.lean, virtq_step.lean, virtq_thm.lean) is checked
      after every step. Must hold.
  python3 devices/virtio/virtq_sim.py tso        the same driver with a
      store buffer (x86-TSO): its stores reach memory later, in order;
      the device reads memory. Checked at every `take`: no store to
      the entry's ring slot or to its descriptor's fields is still in
      the buffer (virtq_tso.lean's statement), and the entry the
      device reads is the one the driver wrote. Must hold. With
      `tso-swapped` the index's store is moved before the ring's:
      must fail.
  python3 devices/virtio/virtq_sim.py <breach>   a device outside its
      contract, one clause broken: `early` (takes an entry the
      available index does not cover), `unfilled` (raises the used
      index over an entry it has not written), `twice` (returns a
      head twice), `stray` (writes a buffer it does not have),
      a length past the buffer is not a breach of this machine (a
      buffer is one word; the caller checks the length). One breach
      a run, then two thousand steps more. For each, the clauses
      that fail are printed, and the driver's own accounting (PI,
      PLoc) must still hold: the breach is inside `Hav`.

The last line is "virtq_sim: ok" when every mode did what it must.
"""
import random
import re
import sys
import os

N = 4
WRAP = 65536
HERE = os.path.dirname(os.path.abspath(__file__))


# ---- the program, from the Lean text --------------------------------

def tokens(s):
    return re.findall(r'\(|\)|"[^"]*"|[^\s()]+', s)


def parse(tok, i):
    """One term at tok[i]: an atom or a parenthesised application."""
    if tok[i] == '(':
        out = []
        i += 1
        while tok[i] != ')':
            t, i = parse(tok, i)
            out.append(t)
        return out, i + 1
    return tok[i], i + 1


def parse_line(line):
    tok = tokens(line)
    out = []
    i = 0
    while i < len(tok):
        t, i = parse(tok, i)
        out.append(t)
    return out


def load_prog():
    text = open(os.path.join(HERE, 'virtq.lean')).read()
    a = text.index('theorem prog_eq')
    a = text.index('[', a)
    b = text.index('] := rfl', a)
    prog = []
    for line in text[a + 1:b].splitlines():
        line = line.split('--')[0].strip().rstrip(',')
        if line:
            prog.append(parse_line(line))
    return prog


def ev(e, l):
    if e[0] == '.lit':
        return int(e[1])
    if e[0] == '.var':
        return l.get(e[1].strip('"'), 0)
    if e[0] == '.sym':
        return N if e[1] == '"VIRTQ_N"' else int(e[2])
    a, b = ev(e[1], l), ev(e[2], l)
    if e[0] == '.add':
        return a + b
    if e[0] == '.mod':
        return a % b
    if e[0] == '.sub':
        return max(a - b, 0)
    raise ValueError(e)


def cond(c, l):
    if c == '.tt':
        return True
    a, b = ev(c[1], l), ev(c[2], l)
    return {'.eq': a == b, '.ne': a != b, '.lt': a < b}[c[0]]


def ref(r, l):
    if r[0] == 'Ref.scalar':
        return (r[1].strip('"'), 0)
    return (r[1].strip('"'), ev(r[2], l))


# ---- the machine ----------------------------------------------------

class Sys:
    def __init__(self, base, tso=False):
        self.g = {}
        self.pc = 0
        self.l = {}
        self.buf = []            # the driver's store buffer (TSO)
        self.tso = tso
        self.dl = self.dw = self.du = base
        self.infl = []           # (h, addr, len, fl)
        self.ta = self.tl = base
        self.own = {}
        self.at = {}
        for d in range(N):
            self.g[('free', d)] = d
            self.g[('baddr', d)] = 1000 + d
        self.g[('nfree', 0)] = N
        for w in ('a_idx', 'a_sh', 'l_used', 'u_idx'):
            self.g[(w, 0)] = base % WRAP
        self.count = {}
        self.dev_stale = 0
        self.view = dict(self.g)  # memory as the driver reads it: its buffered stores over g

    def rd(self, k):
        return self.g.get(k, 0)

    def drv_rd(self, k):
        return self.view.get(k, 0)

    def dev_wr(self, k, v):
        """A store of the device: to memory, and seen by the driver
        unless a store of its own to the word is still buffered."""
        self.g[k] = v
        if not any(kk == k for kk, _ in self.buf):
            self.view[k] = v

    def note(self, what):
        self.count[what] = self.count.get(what, 0) + 1

    def flush(self):
        if self.buf:
            k, v = self.buf.pop(0)
            self.g[k] = v

    def drv(self, prog, rng):
        ins = prog[self.pc]
        op = ins[0]
        l = self.l
        pc = self.pc
        nxt = pc + 1
        if op == '.assign':
            l[ins[1].strip('"')] = ev(ins[2], l)
        elif op == '.load':
            l[ins[1].strip('"')] = self.drv_rd(ref(ins[2], l))
        elif op == '.store':
            k, val = ref(ins[1], l), ev(ins[2], l)
            self.view[k] = val
            if self.tso:
                self.buf.append((k, val))
            else:
                self.g[k] = val
        elif op == '.choose':
            bound = ev(ins[2], l)
            x = ins[1].strip('"')
            if x in ('d', 'x') and rng.random() < 0.9:
                l[x] = rng.randrange(N)          # mostly a real descriptor
            else:
                l[x] = rng.randrange(bound)
        elif op == '.br':
            if not cond(ins[1], l):
                nxt = int(ins[2])
        elif op == '.jmp':
            nxt = int(ins[1])
        elif op == '.fence':
            while self.buf:
                self.flush()
        elif op == '.prim':
            self.note('misuse')
        else:
            raise ValueError(ins)
        # the ghosts, beside the two stores (virtq_step.lean, gdrv)
        if pc == 30:
            d = l['d']
            self.own[d] = 1
            self.at[d] = self.ta
            self.ta += 1
            self.note('offer')
        elif pc == 48:
            self.own[l['d']] = 0
            self.tl += 1
            self.note('reap')
        elif pc in (55, 57):
            self.note('bad')
        elif pc == 79:
            self.note('touch')
        self.pc = nxt

    # the device, within its contract
    def can_take(self):
        return self.dl % WRAP != self.rd(('a_idx', 0))

    def take(self):
        slot = ('a_ring', self.dl % N)
        h = self.rd(slot)
        if self.tso:
            pend = [k for k, _ in self.buf if k == slot or
                    k in (('d_addr', h), ('d_len', h), ('d_flags', h))]
            if pend:
                self.dev_stale += 1
        e = (h, self.rd(('d_addr', h)), self.rd(('d_len', h)), self.rd(('d_flags', h)))
        self.infl.insert(0, e)
        self.own[h] = 2
        self.dl += 1
        self.note('take')
        return e

    def fill(self, e, rng):
        self.infl.remove(e)
        self.dev_wr(('u_id', self.dw % N), e[0])
        self.dev_wr(('u_len', self.dw % N), rng.randrange(e[2] + 1))
        self.own[e[0]] = 3
        self.at[e[0]] = self.dw
        self.dw += 1
        self.note('fill')

    def publish(self, k):
        self.dev_wr(('u_idx', 0), k % WRAP)
        self.du = k
        self.note('publish')

    def dev(self, rng, breach=None):
        moves = []
        if self.can_take():
            moves.append('take')
        if self.infl:
            moves += ['fill', 'write']
        if self.du < self.dw:
            moves.append('publish')
        moves.append('flags')
        if self.count.get('breach'):
            breach = None                    # one breach a run: what follows is its doing
        if breach == 'early' and rng.random() < 0.05:
            self.take()
            self.note('breach')
            return
        if breach == 'unfilled' and rng.random() < 0.05:
            self.publish(self.dw + 1)
            self.note('breach')
            return
        if breach == 'twice' and self.du > self.tl and rng.random() < 0.05:
            # a second used entry for a head already in the used ring
            h = self.rd(('u_id', (self.dw - 1) % N))
            self.dev_wr(('u_id', self.dw % N), h)
            self.dw += 1
            self.publish(self.dw)
            self.note('breach')
            return
        if breach == 'stray' and rng.random() < 0.05:
            self.dev_wr(('mem', 1000 + rng.randrange(N)), rng.randrange(WRAP))
            self.note('breach')
            return
        mv = rng.choice(moves)
        if mv == 'take':
            self.take()
        elif mv == 'fill':
            self.fill(rng.choice(self.infl), rng)
        elif mv == 'write':
            e = rng.choice(self.infl)
            if e[3] == 2:
                self.dev_wr(('mem', e[1]), rng.randrange(WRAP))
                self.note('write')
        elif mv == 'publish':
            self.publish(rng.randrange(self.du + 1, self.dw + 1))
        else:
            self.dev_wr(('u_flags', 0), rng.randrange(4))


# ---- the clauses ----------------------------------------------------

def check_private(s):
    """PI and PLoc (virtq_inv.lean). On the memory the driver sees."""
    bad = []
    g = s.drv_rd
    pc, l = s.pc, s.l
    nfree = g(('nfree', 0))
    sz = nfree - 1 if pc == 10 else nfree + 1 if pc == 67 else nfree
    st = [g(('st', d)) for d in range(N)]
    free = [g(('free', i)) for i in range(max(sz, 0))]
    if sz != st.count(0):
        bad.append('PI.cnt')
    if any(not (f < N and st[f] == 0) for f in free):
        bad.append('PI.mem')
    if len(set(free)) != len(free):
        bad.append('PI.inj')
    d, x, nf = l.get('d', 0), l.get('x', 0), l.get('nf', 0)

    def clause(name, rng, fact):
        if rng and not fact():
            bad.append('PLoc.' + name)
    clause('a4', pc in (4, 7), lambda: nf == nfree)
    clause('a7', pc == 7, lambda: nf != 0)
    clause('a8', 8 <= pc <= 10, lambda: nf + 1 == nfree)
    clause('a9', pc == 9, lambda: d == g(('free', nf)))
    clause('o19', 19 <= pc <= 30, lambda: d < N)
    clause('o20', pc == 20, lambda: l.get('s', 0) == g(('st', d)))
    clause('o21', pc == 21, lambda: g(('st', d)) == 1)
    clause('r50', 50 <= pc <= 52, lambda: d < N)
    clause('r51', pc == 51, lambda: l.get('s', 0) == g(('st', d)))
    clause('r52', pc == 52, lambda: g(('st', d)) == 2)
    clause('f62', 62 <= pc <= 67, lambda: d < N)
    clause('f63', pc == 63, lambda: l.get('s', 0) == g(('st', d)))
    clause('f64', 64 <= pc <= 66, lambda: g(('st', d)) == 1)
    clause('f65', 65 <= pc <= 67, lambda: nf == nfree)
    clause('f66', 66 <= pc <= 67, lambda: g(('free', nf)) == d)
    clause('t75', 75 <= pc <= 79, lambda: x < N)
    clause('t76', pc == 76, lambda: l.get('s', 0) == g(('st', x)))
    clause('t77', 77 <= pc <= 79, lambda: g(('st', x)) == 1)
    clause('t78', 78 <= pc <= 79, lambda: l.get('ad', 0) == g(('baddr', x)))
    return bad


def check_contract(s):
    """CG (virtq_step.lean) and CL (virtq_thm.lean); SC runs."""
    bad = []
    g = s.rd
    pc, l = s.pc, s.l
    own = lambda d: s.own.get(d, 0)
    at = lambda d: s.at.get(d, 0)
    d = l.get('d', 0)

    def clause(name, fact):
        if not fact:
            bad.append(name)
    clause('CG.k1', len(s.infl) + s.dw == s.dl)
    clause('CG.k2', s.tl <= s.du <= s.dw and s.dl <= s.ta)
    clause('CG.k3', sum(1 for x in range(N) if own(x) == 0) + s.ta == N + s.tl)
    clause('CG.x1', g(('u_idx', 0)) == s.du % WRAP)
    clause('CG.x2', g(('a_idx', 0)) == s.ta % WRAP)
    clause('CG.x4', g(('l_used', 0)) == s.tl % WRAP)
    for k in range(s.dl, s.ta):
        h = g(('a_ring', k % N))
        clause('CG.av', h < N and own(h) == 1 and at(h) == k and
               g(('d_addr', h)) == g(('baddr', h)))
    for e in s.infl:
        clause('CG.inf', e[0] < N and own(e[0]) == 2 and e[1] == g(('baddr', e[0])))
    clause('CG.nd', len(set(e[0] for e in s.infl)) == len(s.infl))
    for j in range(s.tl, s.dw):
        h = g(('u_id', j % N))
        clause('CG.us', h < N and own(h) == 3 and at(h) == j)
    for x in range(N):
        clause('CG.ow', own(x) == 0 or g(('st', x)) == 2)
    clause('CL.x3', g(('a_sh', 0)) == ((s.ta + 1) % WRAP if pc == 30 else s.ta % WRAP))
    if 22 <= pc <= 30:
        clause('CL.l22', g(('st', d)) == 2 and own(d) == 0)
    if pc == 23:
        clause('CL.l23', l.get('ad', 0) == g(('baddr', d)))
    if 24 <= pc <= 30:
        clause('CL.l24', g(('d_addr', d)) == g(('baddr', d)))
    if 27 <= pc <= 28:
        clause('CL.l27', l.get('a', 0) == s.ta % WRAP)
    if 28 <= pc <= 30:
        clause('CL.l28', g(('a_ring', s.ta % N)) == d)
    if 29 <= pc <= 30:
        clause('CL.l29', l.get('a', 0) == (s.ta + 1) % WRAP)
    if 41 <= pc <= 42:
        clause('CL.r41', l.get('u', 0) == s.tl % WRAP or s.tl < s.du)
    if pc == 42:
        clause('CL.r42', l.get('l', 0) == s.tl % WRAP)
    if 45 <= pc <= 48:
        clause('CL.r45', s.tl < s.du)
    if 45 <= pc <= 47:
        clause('CL.r45l', l.get('l', 0) == s.tl % WRAP)
    if 46 <= pc <= 48:
        clause('CL.r46', d < N and own(d) == 3 and at(d) == s.tl)
    if pc == 48:
        clause('CL.r48', l.get('l', 0) == (s.tl + 1) % WRAP)
    if 49 <= pc <= 52:
        clause('CL.r49', d < N and g(('st', d)) == 2 and own(d) == 0)
    clause('CL.r55', pc not in (55, 57))
    return bad


# ---- the runs -------------------------------------------------------

def run(prog, seed, steps, mode, breach=None):
    rng = random.Random(seed)
    s = Sys(WRAP - 7 + (seed % 3) * WRAP, tso=mode.startswith('tso'))
    fails = {}
    priv_fails = {}
    stall, who = 0, 0
    after = 0
    for _ in range(steps):
        if s.count.get('breach'):
            after += 1
            if after > 2000:                 # a breach and what it led to; then the next run
                break
        if stall == 0 and rng.random() < 0.002:
            stall, who = rng.randrange(50, 400), rng.randrange(2)
        if stall:
            stall -= 1
            side = who
        else:
            side = rng.randrange(3 if s.tso else 2)
        if side == 0:
            s.drv(prog, rng)
        elif side == 1:
            before = dict((k, v) for k, v in s.g.items() if k[0] == 'mem')
            st = [s.rd(('st', x)) for x in range(N)]
            s.dev(rng, breach)
            for x in range(N):               # a buffer not offered is not written
                k = ('mem', 1000 + x)
                if st[x] != 2 and s.g.get(k, 0) != before.get(k, 0):
                    fails['frame: a buffer not offered was written'] = \
                        fails.get('frame: a buffer not offered was written', 0) + 1
        else:
            s.flush()
        for b in check_private(s):
            priv_fails[b] = priv_fails.get(b, 0) + 1
        if not s.tso:
            for b in check_contract(s):
                fails[b] = fails.get(b, 0) + 1
    return s, fails, priv_fails


def swapped(prog):
    """The index's store (pc 30) before the ring's (pc 27): the order
    2.7.13 forbids. The stores between keep their places."""
    p = list(prog)
    ring, a_inc, a_sh, a_idx = p[27], p[28], p[29], p[30]
    p[27], p[28], p[29], p[30] = a_inc, a_sh, a_idx, \
        ['.store', ['Ref.at', '"a_ring"', ['.mod', ['.sub', ['.add', ['.var', '"a"'], ['.lit', '65535']],
                                                    ['.lit', '0']], ['.sym', '"VIRTQ_N"', str(N)]]],
         ['.var', '"d"']]
    return p


def total(dicts):
    out = {}
    for d in dicts:
        for k, v in d.items():
            out[k] = out.get(k, 0) + v
    return out


def main():
    prog = load_prog()
    assert len(prog) == 83, len(prog)
    modes = sys.argv[1:] or ['contract', 'tso', 'tso-swapped', 'early', 'unfilled', 'twice', 'stray']
    ok = True
    runs, steps = 40, 40000
    for mode in modes:
        breach = mode if mode in ('early', 'unfilled', 'twice', 'stray') else None
        p = swapped(prog) if mode == 'tso-swapped' else prog
        res = [run(p, seed, steps, mode, breach) for seed in range(runs)]
        fails = total(r[1] for r in res)
        priv = total(r[2] for r in res)
        counts = total(r[0].count for r in res)
        stale = sum(r[0].dev_stale for r in res)
        line = '%s: %d runs of %d steps, N %d; %s' % (
            mode, runs, steps, N, ', '.join('%s %d' % kv for kv in sorted(counts.items())))
        if mode == 'contract':
            good = not fails and not priv and counts.get('bad', 0) == 0
            for ev_ in ('offer', 'reap', 'take', 'fill', 'publish', 'write', 'touch', 'misuse'):
                good = good and counts.get(ev_, 0) > 0      # the events the theorems are about
            line += '; every clause held' if good else '; FAILED %s %s' % (fails, priv)
        elif mode == 'tso':
            good = not priv and stale == 0 and counts.get('take', 0) > 0 and counts.get('bad', 0) == 0
            line += '; takes over a pending store %d; the driver\'s clauses held' % stale if good \
                else '; FAILED: takes over a pending store %d, %s' % (stale, priv)
        elif mode == 'tso-swapped':
            good = stale > 0
            line += '; takes over a pending store %d (the index stored before the ring: must be >0)' % stale
        else:
            good = bool(fails) and not priv and counts.get('breach', 0) > 0
            line += '; clauses failing: %s; the driver\'s own clauses %s' % (
                ', '.join(sorted(fails)) or 'none', 'held' if not priv else 'FAILED %s' % priv)
        print(line)
        ok = ok and good
    print('virtq_sim: ok' if ok else 'virtq_sim: FAILED')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
