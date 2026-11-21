# Copyright 2026 Pebblebed Management Company, LLC.
"""files/pipe2_ring_tables.py: the clauses of files/pipe2_ring.lean, the
third layer of pipe2's invariant (PLAN.md, p3, step 2b), checked on
executions before they are proved, and printed as Lean.

The layer is pipe_ring.lean's for the first program, with the records:
a pipe is clean (`PSOK` of its words, `ps`) unless a CPU is in a window
on it, and each CPU has facts at its pc. A clause is written once here,
in a small language of expressions over a CPU's locals, its pipe's words
as `ps` has them (`Q`, the pipe `p` names; `QN`, the one `np` names), and
its own buffers (`B`), and is both evaluated on files/pipe2_sim.py's
interleavings and printed as the Lean field. A window's fact is the pipe
clean once the CPU's stores still to come have landed: `PSOK (pend q)`,
with the stores as Lean functions here mirrored in Python (`PEND`).

What is checked, on runs of 2 to 4 CPUs (pipe2_sim.py's machine, with
PIPE_SIZE 8 and 3 records): after every step, every clause of every
CPU at its pc, and every pipe no CPU is in a window on clean; and of the
text, that every clause that reads a pipe's words lies where the CPU
acts on that pipe (a section of its lock, the file reader's call mutex,
the maker's stores), and that every store to a pipe's word is at such a
pc.

    python3 files/pipe2_ring_tables.py [runs]     check on executions
    python3 files/pipe2_ring_tables.py --lean     print the Lean
"""
import os
import random
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pipe2_sim as SIM  # noqa: E402

S, R, NP, CH = SIM.S, SIM.R, SIM.NP, SIM.CH
LEAN_K = {'SZ': 4096, 'PB': 4096, 'RC': 16, 'CHK': 8192, 'ERRMIN': 2 ** 64 - 4095}
SIM_K = {'SZ': S, 'PB': S, 'RC': R, 'CHK': CH, 'ERRMIN': SIM.ERR_MIN}


# ---- the language -------------------------------------------------------

class X:
    def __add__(self, o): return Op('+', self, ex(o))
    def __radd__(self, o): return Op('+', ex(o), self)
    def __sub__(self, o): return Op('-', self, ex(o))
    def __mul__(self, o): return Op('*', self, ex(o))
    def __mod__(self, o): return Op('%', self, ex(o))
    def __eq__(self, o): return Rel('=', self, ex(o))
    def __ne__(self, o): return Rel('≠', self, ex(o))
    def __lt__(self, o): return Rel('<', self, ex(o))
    def __le__(self, o): return Rel('≤', self, ex(o))
    def __ge__(self, o): return Rel('≤', ex(o), self)
    def __gt__(self, o): return Rel('<', ex(o), self)
    __hash__ = None


def ex(o):
    return Lit(o) if isinstance(o, int) else o


def arg(e):
    """An expression as a function's argument in Lean."""
    s = e.lean()
    return s if isinstance(e, (Lit, K, BV, Op, Min)) else f'({s})'


class Lit(X):
    def __init__(self, n): self.n = n
    def lean(self): return str(self.n)
    def ev(self, e): return self.n
    def locs(self): return set()


class K(X):
    def __init__(self, k): self.k = k
    def lean(self): return str(LEAN_K[self.k])
    def ev(self, e): return SIM_K[self.k]
    def locs(self): return set()


class V(X):
    """A local of the CPU."""
    def __init__(self, x): self.x = x
    def lean(self): return f'c.l "{self.x}"'
    def ev(self, e): return SIM.L(e['c'], self.x)
    def locs(self): return {self.x}


class BV(X):
    """A bound variable."""
    def __init__(self, x): self.x = x
    def lean(self): return self.x
    def ev(self, e): return e[self.x]
    def locs(self): return set()


class Op(X):
    def __init__(self, op, a, b): self.op, self.a, self.b = op, a, b

    def lean(self):
        return f'({self.a.lean()} {self.op} {self.b.lean()})'

    def ev(self, e):
        a, b = self.a.ev(e), self.b.ev(e)
        return {'+': a + b, '-': max(0, a - b), '*': a * b, '%': a % b if b else a}[self.op]

    def locs(self): return self.a.locs() | self.b.locs()


class Min(X):
    def __init__(self, a, b): self.a, self.b = ex(a), ex(b)
    def lean(self): return f'(min {arg(self.a)} {arg(self.b)})'
    def ev(self, e): return min(self.a.ev(e), self.b.ev(e))
    def locs(self): return self.a.locs() | self.b.locs()


class PSv:
    """A pipe's words as files/pipe2_ring.lean's `ps` has them, in Python."""

    def __init__(self, m, p):
        g = m.g
        self.f = {w: m.gw(w, p) for w in ('head', 'len', 'rtot', 'wtot', 'rhead', 'rcnt')}
        self.fn = {
            'ring': lambda x: g.get(('ring', p * S + x % S), 0),
            'hist': lambda k: g.get(('hist', k * (NP + 1) + p), 0),
            'rlen': lambda s: g.get(('rlen', p * R + s % R), 0),
            'rfill': lambda s: g.get(('rfill', p * R + s % R), 0)}

    def with_(self, **kw):
        q = PSv.__new__(PSv)
        q.f = dict(self.f); q.fn = dict(self.fn)
        for k, v in kw.items():
            if k in q.f:
                q.f[k] = v
            else:
                q.fn[k] = v
        return q

    def slot(self, fn, s, v):
        """fupd16: slot s of rlen or rfill set to v."""
        old = self.fn[fn]
        return self.with_(**{fn: lambda x: v if x % R == s % R else old(x)})


def ps_of(e, which):
    p = SIM.L(e['c'], which)
    return PSv(e['m'], p)


class Qf(X):
    """A word of the CPU's pipe: `(Q g c).len`; `(QN g c)` for np's."""
    def __init__(self, f, which='p'): self.f, self.which = f, which

    def lean(self):
        return f'({"Q" if self.which == "p" else "QN"} g c).{self.f}'

    def ev(self, e): return ps_of(e, self.which).f[self.f]
    def locs(self): return {self.which}


class Qfn(X):
    """`(Q g c).ring x`, `.hist k`, `.rlen s`, `.rfill s`."""
    def __init__(self, f, a, which='p'): self.f, self.a, self.which = f, ex(a), which

    def lean(self):
        return f'({"Q" if self.which == "p" else "QN"} g c).{self.f} {arg(self.a)}'

    def ev(self, e): return ps_of(e, self.which).fn[self.f](self.a.ev(e))
    def locs(self): return {self.which} | self.a.locs()


class Bf(X):
    """The CPU's own buffer: `(B g c).rbuf j`."""
    def __init__(self, f, a): self.f, self.a = f, ex(a)
    def lean(self): return f'(B g c).{self.f} {arg(self.a)}'

    def ev(self, e):
        return e['m'].g.get((self.f, e['c']['id'] * CH + self.a.ev(e) % CH), 0)

    def locs(self): return self.a.locs()


class P:
    """A proposition."""
    def __and__(self, o): return And(self, o)
    def __or__(self, o): return Or(self, o)
    def __rshift__(self, o): return Imp(self, o)


class Rel(P):
    def __init__(self, op, a, b): self.op, self.a, self.b = op, a, b
    def lean(self): return f'{self.a.lean()} {self.op} {self.b.lean()}'

    def ev(self, e):
        a, b = self.a.ev(e), self.b.ev(e)
        return {'=': a == b, '≠': a != b, '<': a < b, '≤': a <= b}[self.op]

    def locs(self): return self.a.locs() | self.b.locs()


class And(P):
    def __init__(self, *ps): self.ps = ps
    def lean(self): return ' ∧ '.join(f'({p.lean()})' for p in self.ps)
    def ev(self, e): return all(p.ev(e) for p in self.ps)
    def locs(self): return set().union(*(p.locs() for p in self.ps))


class Or(P):
    def __init__(self, *ps): self.ps = ps
    def lean(self): return ' ∨ '.join(f'({p.lean()})' for p in self.ps)
    def ev(self, e): return any(p.ev(e) for p in self.ps)
    def locs(self): return set().union(*(p.locs() for p in self.ps))


class Imp(P):
    def __init__(self, a, b): self.a, self.b = a, b
    def lean(self): return f'({self.a.lean()}) → ({self.b.lean()})'
    def ev(self, e): return (not self.a.ev(e)) or self.b.ev(e)
    def locs(self): return self.a.locs() | self.b.locs()


class All(P):
    """∀ x, x < bound → body."""
    def __init__(self, x, bound, body): self.x, self.bound, self.body = x, ex(bound), body
    def lean(self): return f'∀ {self.x}, {self.x} < {self.bound.lean()} → {self.body.lean()}'

    def ev(self, e):
        n = self.bound.ev(e)
        assert n < 10 * CH, ('a bound out of range', n)
        return all(self.body.ev(dict(e, **{self.x: j})) for j in range(n))

    def locs(self): return self.bound.locs() | self.body.locs()


def psok(q):
    f, fn = q.f, q.fn
    if not (f['head'] < S and f['len'] <= S and f['wtot'] == f['rtot'] + f['len']):
        return False
    if any(fn['ring'](f['head'] + j) != fn['hist'](f['rtot'] + j) for j in range(f['len'])):
        return False
    if not (f['rhead'] < R and f['rcnt'] <= R):
        return False
    if sum(fn['rlen'](f['rhead'] + j) for j in range(f['rcnt'])) != f['len']:
        return False
    return all(fn['rlen'](f['rhead'] + j) <= fn['rfill'](f['rhead'] + j) <= S
               for j in range(f['rcnt']))


class OK(P):
    """`PSOK (pend (Q g c) c)`: the pipe clean once the stores still to
    come land; `pend` None for the pipe as it is."""
    def __init__(self, pend=None, which='p'): self.pend, self.which = pend, which

    def lean(self):
        q = f'({"Q" if self.which == "p" else "QN"} g c)'
        if self.pend is None:
            return f'PSOK {q}'
        fn, xs = PEND_LEAN[self.pend]
        return f'PSOK ({fn} {q} ' + ' '.join(f'(c.l "{x}")' for x in xs) + ')'

    def ev(self, e):
        q = ps_of(e, self.which)
        if self.pend is not None:
            q = PEND[self.pend](q, e['c'])
        return psok(q)

    def locs(self): return {self.which} | (set(PEND_LEAN[self.pend][1]) if self.pend else set())


# ---- the stores still to come, in a window ------------------------------
# Each is files/pipe2_ring.lean's function of the same name: the pipe's
# words after the CPU's stores from its pc to the window's end.

def Lc(c, x): return SIM.L(c, x)


def take_from(stage, q, c, m):
    """A taker's stores (pipe_commit's, pipe_read's) from `stage` on:
    1 len, 2 the record's length, 3 rtot, 4 the record's slot, 5 the
    count; the last two only when the record empties. `m` the bytes
    taken."""
    rh, rl, ln, gt = Lc(c, 'rh'), Lc(c, 'rl'), Lc(c, 'ln'), Lc(c, 'gt')
    if stage <= 1: q = q.with_(len=max(0, ln - m))
    if stage <= 2: q = q.slot('rlen', rh, max(0, rl - m))
    if stage <= 3: q = q.with_(rtot=gt + m)
    if rl == m:
        rc = q.f['rcnt'] if stage <= 4 else Lc(c, 'rc')
        if stage <= 4: q = q.with_(rhead=(rh + 1) % R)
        q = q.with_(rcnt=max(0, rc - 1))
    return q


def write_from(stage, q, c):
    """A writer's stores from `stage` on: 1 wtot, then a merge's (2 the
    newest record's length, 3 its fill) or a new record's (2 its length,
    3 its fill, 4 the count)."""
    k, gt, rc = Lc(c, 'k'), Lc(c, 'gt'), Lc(c, 'rc')
    if stage <= 1: q = q.with_(wtot=gt + k)
    if Lc(c, 'mg') != 0:
        lt = Lc(c, 'lt')
        rl = q.fn['rlen'](lt) if stage <= 2 else Lc(c, 'rl')
        if stage <= 2: q = q.slot('rlen', lt, rl + k)
        q = q.slot('rfill', lt, Lc(c, 'lf') + k)
    else:
        ns = (q.f['rhead'] + rc) % R            # a write moves no record's slot
        if stage <= 2: q = q.slot('rlen', ns, k)
        if stage <= 3: q = q.slot('rfill', ns, k)
        q = q.with_(rcnt=rc + 1)
    return q


PEND = {
    **{f'tkP{s} "m"': (lambda s: lambda q, c: take_from(s, q, c, Lc(c, 'm')))(s) for s in range(1, 6)},
    **{f'tkP{s} "t"': (lambda s: lambda q, c: take_from(s, q, c, Lc(c, 't')))(s) for s in range(1, 6)},
    **{f'wrP{s}': (lambda s: lambda q, c: write_from(s, q, c))(s) for s in range(1, 5)},
}
def _tk(s, x):
    return {1: ('tkP1', ['rh', 'rl', 'ln', 'gt', x]), 2: ('tkP2', ['rh', 'rl', 'gt', x]),
            3: ('tkP3', ['rh', 'rl', 'gt', x]), 4: ('tkP4', ['rh', 'rl', x]), 5: ('tkP5', ['rc'])}[s]


PEND_LEAN = {
    **{f'tkP{s} "m"': _tk(s, 'm') for s in range(1, 6)},
    **{f'tkP{s} "t"': _tk(s, 't') for s in range(1, 6)},
    'wrP1': ('wrP1', ['mg', 'rc', 'k', 'lt', 'lf', 'gt']),
    'wrP2': ('wrP2', ['mg', 'rc', 'k', 'lt', 'lf']),
    'wrP3': ('wrP3', ['mg', 'rc', 'k', 'lt', 'lf']),
    'wrP4': ('wrP4', ['rc']),
}
PEND_LOCS = {
    **{f'tkP{s} "m"': {'rh', 'rl', 'ln', 'gt', 'm', 'rc'} for s in range(1, 6)},
    **{f'tkP{s} "t"': {'rh', 'rl', 'ln', 'gt', 't', 'rc'} for s in range(1, 6)},
    **{f'wrP{s}': {'k', 'gt', 'rc', 'mg', 'lt', 'lf'} for s in range(1, 5)},
}


# ---- the clauses ---------------------------------------------------------

p, np_, n, k, i, j = V('p'), V('np'), V('n'), V('k'), V('i'), V('j')
pos, done, off, want, first, end, r = V('pos'), V('done'), V('off'), V('want'), V('first'), \
    V('end'), V('r')
rh, rl, hd, ln, gt, m, rc, t, got = V('rh'), V('rl'), V('hd'), V('ln'), V('gt'), V('m'), \
    V('rc'), V('t'), V('got')
pz, c_, kx, cm, mg, lt, lf, ns, room, need = V('pz'), V('c'), V('kx'), V('cm'), V('mg'), \
    V('lt'), V('lf'), V('ns'), V('room'), V('need')
x = BV('x')
SZ, PB, RC, ERRMIN = K('SZ'), K('PB'), K('RC'), K('ERRMIN')
Qh, Ql, Qrt, Qwt, Qrh, Qrc = (Qf(f) for f in ('head', 'len', 'rtot', 'wtot', 'rhead', 'rcnt'))
def ring(a): return Qfn('ring', a)
def hist(a): return Qfn('hist', a)
def rlen(a): return Qfn('rlen', a)
def rfill(a): return Qfn('rfill', a)


CLAUSES = []


def C(name, ranges, body):
    CLAUSES.append((name, ranges, body))


# the maker, pcs 10 to 18: head, len, rhead, rcnt, then rtot from wtot
C('m1', [(11, 15)], Qf('head', 'np') == 0)
C('m2', [(12, 15)], Qf('len', 'np') == 0)
C('m3', [(13, 15)], Qf('rhead', 'np') == 0)
C('m4', [(14, 15)], Qf('rcnt', 'np') == 0)
C('m5', [(15, 15)], gt == Qf('wtot', 'np'))

# the generic read of pipe 1's file (fileRead, 54 to 211), its peek
# (84 to 162) and its commit (175 to 202)
C('fr', [(54, 54)], V('re') == 1)
C('f0', [(55, 211)], p == 1)
C('f1', [(56, 56)], n <= SZ)
C('f2', [(57, 211)], (1 <= n) & (n <= SZ + 1))
C('f3', [(59, 59)], kx <= 3)
C('f4', [(60, 211)], (1 <= kx) & (kx <= 4))
C('f5', [(71, 71)], pos == 0)
C('f6', [(72, 211)], (done <= pos) & (pos <= n))
C('f7', [(74, 173)], pos < n)
C('f8', [(75, 75)], k == n - pos)
C('f9', [(76, 76)], (kx < k) & (k == n - pos))
C('f10', [(77, 173)], (1 <= k) & (k <= kx) & (k + pos <= n))
C('f11', [(79, 173)], off == pos - done)
C('f12', [(80, 173)], want == n - done)
C('f13', [(82, 82)], pos == 0)
C('f16', [(81, 82)], first == 0)
C('f14', [(83, 162)], (first != 0) >> (pos == 0))
C('f15', [(129, 162)], (pos == 0) & (done == 0))
# the open piece: what the call has copied out and not committed is
# the start of the oldest record, less than the piece
PF = [(72, 137), (158, 173), (203, 211)]
C('pf1', PF, (pos != done) >> ((Qrc != 0) & (pos - done < Min(n - done, rlen(Qrh)))))
C('pf2', [(72, 137), (158, 193), (203, 211)],
  All('x', pos - done, Bf('ubuf', done + x) == hist(Qrt + x)))
# the peek's section, 94 to 117
C('k1', [(95, 95)], rc == Qrc)
C('k2', [(96, 119)], Qrc != 0)
C('k3', [(97, 117)], rh == Qrh)
C('k4', [(98, 98)], pz == rlen(Qrh))
C('k5', [(99, 99)], (want < pz) & (pz == rlen(Qrh)))
C('k6', [(100, 119)], pz == Min(want, rlen(Qrh)))
C('k7', [(102, 102)], got == pz - off)
C('k8', [(103, 103)], (k < got) & (got == pz - off))
C('k9', [(104, 119)], (got <= k) & (off + got <= pz))
C('k10', [(106, 111)], hd == Qh)
C('k11', [(107, 111)], i <= got)
C('k12', [(108, 110)], i < got)
C('k13', [(107, 118)], All('x', i, Bf('rbuf', x) == hist(Qrt + off + x)))
C('k14', [(109, 109)], c_ == hist(Qrt + off + i))
C('k15', [(110, 110)], Bf('rbuf', i) == hist(Qrt + off + i))
C('k16', [(112, 119)], i == got)
C('k17', [(113, 113)], end == 0)
C('k18', [(114, 114)], (end == 0) & (off + got == pz))
C('k19', [(115, 119)], ((end != 0) >> (off + got == pz)) & ((end == 0) >> (off + got != pz)))
C('k20', [(119, 119)], r == got)
C('k21', [(122, 127)], end == 0)
C('k22', [(127, 127)], r == 0)
# the peek's answer, back in the loop (and at each of its returns)
RF = [(119, 119), (127, 127), (133, 133), (160, 160), (163, 173)]
C('a1', RF, (r < ERRMIN) >> (r <= k))
C('a2', RF, (r < ERRMIN) >> All('x', r, Bf('rbuf', x) == hist(Qrt + off + x)))
C('a3', RF, (r < ERRMIN) >> ((end != 0) >> ((Qrc != 0) & (off + r == Min(want, rlen(Qrh))))))
C('a4', RF, (r < ERRMIN) >> ((end == 0) >> ((r != 0) >> ((Qrc != 0) & (off + r < Min(want, rlen(Qrh)))))))
C('a5', [(164, 173)], r < ERRMIN)
# the copy out, 164 to 172
C('o1', [(165, 173)], j <= r)
C('o2', [(166, 168)], j < r)
C('o3', [(165, 173)], All('x', j, Bf('ubuf', pos + x) == hist(Qrt + off + x)))
C('o4', [(167, 167)], c_ == hist(Qrt + off + j))
C('o5', [(168, 168)], Bf('ubuf', pos + j) == hist(Qrt + off + j))
C('o6', [(173, 173)], r <= j)
# after the piece: its end, or not
C('e0', [(174, 174)], (end == 0) >> ((pos != done) >> ((Qrc != 0) & (pos - done < Min(n - done, rlen(Qrh))))))
C('e1', [(174, 174)], (end != 0) >> ((Qrc != 0) & (pos - done <= rlen(Qrh))))
C('e2', [(175, 190)], (Qrc != 0) & (pos - done <= rlen(Qrh)))
# the commit's section, 185 to 200
C('c0', [(176, 202)], m == pos - done)
C('c1', [(186, 196)], rh == Qrh)
C('c2', [(187, 192)], rl == rlen(Qrh))
C('c15', [(187, 192)], rh < RC)
C('c3', [(187, 194)], m <= rl)
C('c4', [(188, 190)], hd == Qh)
C('c5', [(189, 191)], ln == Ql)
C('c6', [(190, 193)], gt == Qrt)
C('c7', [(191, 191)], OK('tkP1 "m"'))
C('c8', [(192, 192)], OK('tkP2 "m"'))
C('c9', [(193, 193)], OK('tkP3 "m"'))
C('c10', [(194, 194)], OK('tkP4 "m"'))
C('c11', [(195, 195)], (rl == m) & OK('tkP4 "m"'))
C('c12', [(196, 197)], (rl == m))
C('c13', [(196, 196)], (rc == Qrc) & OK('tkP4 "m"'))
C('c14', [(197, 197)], OK('tkP5 "m"'))

# the socket's read, pipe 2 (564 to 650), its section 581 to 613
C('sr', [(564, 564)], V('re') == 2)
C('s0', [(565, 650)], p == 2)
C('s1', [(566, 650)], n <= SZ + 1)
C('s2', [(582, 611)], got <= n)
C('s3', [(585, 609)], got < n)
C('s4', [(585, 606)], rc != 0)
C('s5', [(583, 606), (608, 610)], rc == Qrc)
C('s6', [(607, 607)], Qrc + 1 == rc)
C('s7', [(582, 603), (610, 613)], (got <= Qrt) & All('x', got, Bf('rbuf', x) == hist(Qrt - got + x)))
C('s8', [(604, 609)], (got <= gt) & All('x', got, Bf('rbuf', x) == hist(gt - got + x)))
C('s9', [(586, 605)], rh == Qrh)
C('s10', [(587, 602)], rl == rlen(rh))
C('s31', [(587, 602)], rh < RC)
C('s11', [(588, 588)], t == rl)
C('s12', [(589, 589)], (n - got < t) & (t == rl))
C('s13', [(590, 609)], (t <= rl) & (t <= n - got))
C('s14', [(592, 600)], hd == Qh)
C('s15', [(593, 601)], ln == Ql)
C('s16', [(594, 603)], gt == Qrt)
C('s17', [(595, 599)], i <= t)
C('s18', [(596, 598)], i < t)
C('s19', [(600, 609)], i == t)
C('s20', [(595, 609)], All('x', i, Bf('rbuf', got + x) == hist(gt + x)))
C('s21', [(597, 597)], c_ == hist(gt + i))
C('s22', [(598, 598)], Bf('rbuf', got + i) == hist(gt + i))
C('s23', [(601, 601)], OK('tkP1 "t"'))
C('s24', [(602, 602)], OK('tkP2 "t"'))
C('s25', [(603, 603)], OK('tkP3 "t"'))
C('s26', [(604, 604)], OK('tkP4 "t"'))
C('s27', [(604, 609)], Qrt == gt + t)
C('s28', [(605, 606)], rl == t)
C('s29', [(605, 605)], OK('tkP4 "t"'))
C('s30', [(606, 606)], OK('tkP5 "t"'))

# the write (op 6, 216 to 446): its bytes, the call mutex by the pipe
C('w0', [(218, 446)], n <= SZ + 1)
C('w1', [(221, 222)], i < n)
C('w2', [(226, 226)], cm == 0)
C('w3', [(227, 227)], (cm == 0) & (p == 1))
C('w4', [(228, 446)], ((cm == 1) & (p == 1)) | ((cm == 0) & (p != 1)))
# pipe_write, 327 to 441; its section's main path 350 to 366 and 411 to 438
WS = [(350, 366), (411, 438)]
C('w5', [(328, 440)], (done <= n) & ((n <= PB) >> ((done == 0) | (done == n))))
C('w6', [(329, 436)], done < n)
C('w7', [(351, 366), (411, 424)], ln == Ql)
C('w8', [(351, 366), (411, 436)], ln <= SZ)
C('w9', [(352, 366), (411, 436)], room == SZ - ln)
C('w10', [(353, 353)], need == 1)
C('w11', [(354, 354)], (n <= PB) & (need == 1))
C('w12', [(355, 366), (411, 436)], (n <= PB) >> (need == n))
C('w13', [(357, 366), (411, 435)], (rc == Qrc) & (rc <= RC))
C('w14', [(358, 358)], mg == 0)
C('w15', [(359, 363)], (n < PB) & (rc != 0) & (mg == 0))
C('w16', [(360, 363)], rh == Qrh)
C('w17', [(361, 363)], lt == (rh + (rc - 1)) % RC)
C('w18', [(362, 363)], lf == rfill(lt))
C('w19', [(363, 363)], lf + n <= PB)
C('w20', [(364, 366), (411, 435)],
  (mg != 0) >> ((n < PB) & (rc != 0) & (lt == (Qrh + (rc - 1)) % RC) & (lf + n <= PB)))
C('w21', [(364, 366), (411, 429)], (mg != 0) >> (lf == rfill(lt)))
C('w22', [(411, 436)], (need <= room) & ((mg == 0) >> (rc < RC)))
C('w23', [(412, 412)], k == n - done)
C('w24', [(413, 413)], (room < n - done) & (k == n - done))
C('w25', [(414, 414)], (k == room) & (room < n - done))
C('w26', [(415, 436)], (k <= room) & (k <= n - done) & ((n <= PB) >> (k == n)))
C('w27', [(416, 424)], hd == Qh)
C('w28', [(417, 425)], gt == Qwt)
C('w29', [(418, 423)], i <= k)
C('w30', [(419, 422)], i < k)
C('w31', [(424, 436)], i == k)
C('w32', [(418, 424)], All('x', i, ring((hd + ln + x) % SZ) == hist(gt + x)))
C('w33', [(418, 436)], All('x', i, hist(gt + x) == Bf('wbuf', done + x)))
C('w34', [(420, 420)], c_ == Bf('wbuf', done + i))
C('w35', [(421, 421)], (ring((hd + ln + i) % SZ) == c_) & (c_ == Bf('wbuf', done + i)))
C('w36', [(422, 422)], (ring((hd + ln + i) % SZ) == c_) & (hist(gt + i) == c_) & (c_ == Bf('wbuf', done + i)))
C('w37', [(425, 425)], OK('wrP1'))
C('w38', [(426, 436)], Qwt == gt + k)
C('w39', [(426, 426)], OK('wrP2'))
C('w40', [(427, 427)], (mg != 0) & OK('wrP2'))
C('w41', [(428, 428)], (mg != 0) & (rl == rlen(lt)) & OK('wrP2'))
C('w42', [(429, 429)], (mg != 0) & OK('wrP3'))
C('w43', [(431, 431)], (mg == 0) & OK('wrP2'))
C('w44', [(432, 434)], (mg == 0) & (rh == Qrh))
C('w45', [(432, 432)], OK('wrP2'))
C('w46', [(433, 434)], ns == (rh + rc) % RC)
C('w47', [(433, 433)], OK('wrP2'))
C('w48', [(434, 434)], OK('wrP3'))
C('w49', [(435, 435)], (mg == 0) & OK('wrP4'))
# pipe_write_fault, 242 to 326: an empty record in a free slot
C('v1', [(261, 270), (276, 281)], (rc == Qrc) & (rc <= RC))
C('v2', [(277, 281)], rc < RC)
C('v3', [(278, 281)], rh == Qrh)
C('v4', [(279, 281)], ns == (rh + rc) % RC)
C('v5', [(280, 281)], rlen(ns) == 0)
C('v6', [(281, 281)], rfill(ns) == 0)

# where a pipe is mid-update: the maker's, a taker's and a writer's
WINDOWS = {'np': [(11, 15)], 'p': [(191, 197), (425, 429), (431, 435), (601, 606)]}


# ---- where a CPU acts on a pipe ------------------------------------------

def lock_tables():
    import re
    text = open(os.path.join(HERE, 'pipe2_lock.lean')).read()
    out = {}
    for name in ('heldPc', 'heldCPc', 'deadPc'):
        body = re.search(r'def ' + name + r' \(pc : Nat\) : Bool :=\n  inR \[(.*?)\] pc', text).group(1)
        out[name] = [tuple(map(int, mm)) for mm in re.findall(r'\((\d+), (\d+)\)', body)]
    return out


LOCK = lock_tables()
OPS = [(54, 213), (216, 447), (564, 650)]          # the file read, the write, the socket's read
MAKER = [(10, 15)]
CMR = [(70, 211)]                                  # the file read's call mutex


def inR(rs, pc): return any(a <= pc <= b for a, b in rs)


def ring_sec(pc): return inR(LOCK['heldPc'], pc) and inR(OPS, pc)
def fr_cm(pc): return inR(LOCK['heldCPc'], pc) and inR(CMR, pc)
def acts_p(pc): return ring_sec(pc) or fr_cm(pc)


def check_text():
    """Every clause that reads a pipe's words lies where its CPU acts on
    that pipe; every store to a pipe's word or a buffer is at such a pc
    (or the CPU's own buffer)."""
    for name, rs, body in CLAUSES:
        lc = body.locs()
        for a, b in rs:
            for pc in range(a, b + 1):
                if inR(LOCK['deadPc'], pc):
                    continue                    # reached by nothing
                if needs(body, 'p'):
                    assert acts_p(pc), ('a clause reads its pipe where the CPU does not act', name, pc)
                if needs(body, 'np'):
                    assert inR(MAKER, pc), ('a clause reads the made pipe outside the stores', name, pc)
        del lc
    words = ('head', 'len', 'rtot', 'wtot', 'rhead', 'rcnt', 'ring', 'hist', 'rlen', 'rfill')
    for pc, ins in enumerate(SIM.PROG):
        if ins[0] == '.store' and ins[1][1] in words:
            if 'np' in repr(ins[1]):
                assert inR(MAKER, pc), ('the maker stores outside its range', pc)
            else:
                assert ring_sec(pc), ('a store to a pipe outside a section', pc, ins)
        if ins[0] in ('.fetchAdd', '.cas', '.xchg') and ins[2][1] in words:
            raise AssertionError(('a read-modify-write of a pipe word', pc))


def needs(body, which):
    s = body.lean()
    return ('(Q g c)' in s) if which == 'p' else ('(QN g c)' in s)


# ---- on executions ---------------------------------------------------------

def check_state(mdl):
    e0 = {'m': mdl}
    for c in mdl.cpus:
        e = dict(e0, c=c)
        for name, rs, body in CLAUSES:
            if inR(rs, c['pc']):
                assert body.ev(e), ('a clause fails', name, 'pc', c['pc'], dict(c['l']))
    for q in range(1, NP + 1):
        dirty = any((inR(WINDOWS['np'], c['pc']) and SIM.L(c, 'np') == q) or
                    (inR(WINDOWS['p'], c['pc']) and SIM.L(c, 'p') == q) for c in mdl.cpus)
        if not dirty:
            assert psok(PSv(mdl, q)), ('a pipe not clean outside every window', q)


class Model(SIM.Model):
    """pipe2_sim.py's machine, its choice of a file read's size kept
    below the program's bound as the Lean has it (n < PIPE_SIZE + 1)."""

    def choose(self, c, x):
        v = super().choose(c, x)
        return min(v, S) if x == 'n' and SIM.L(c, 'op') == 5 else v


def run(rng, n, steps):
    mdl = Model(SIM.PROG, n, rng, rng.choice((SIM.BUSY, SIM.EVEN)))
    stall = {}
    seen = set()
    for _ in range(steps):
        kk = rng.randrange(n)
        if stall.get(kk, 0) > 0:
            stall[kk] -= 1; continue
        if rng.random() < 0.002: stall[kk] = rng.randrange(300)
        mdl.step(kk)
        seen.add(mdl.cpus[kk]['pc'])
        if mdl.cpus[kk]['pc'] in mdl.lm.tail and rng.random() < 0.05: stall[kk] = rng.randrange(300)
        check_state(mdl)
    return seen


# ---- the Lean ----------------------------------------------------------------

def lean_ranges(rs): return '[' + ', '.join(f'({a}, {b})' for a, b in rs) + ']'


def succs(pc):
    """pipe2_lock.lean's `succs`: a `while (true)`'s test only falls
    through."""
    ins = SIM.PROG[pc]
    if ins[0] == '.jmp':
        return [ins[1]]
    if ins[0] == '.br':
        return [pc + 1] if ins[1] == ('.tt',) else [pc + 1, ins[2]]
    return [pc + 1]


def defined(ins):
    return ins[1] if ins[0] in ('.assign', '.load', '.fetchAdd', '.cas', '.xchg', '.choose') else None


RING_WORDS = ('head', 'len', 'rtot', 'wtot', 'rhead', 'rcnt', 'ring', 'hist', 'rlen', 'rfill',
              'rbuf', 'ubuf', 'wbuf')


def wref(ins):
    if ins[0] == '.store':
        return ins[1][1]
    if ins[0] in ('.fetchAdd', '.cas', '.xchg'):
        return ins[2][1]
    return None


def edge3(pc):
    """files/pipe2_ring.lean's `edge3`: an instruction the ring's
    invariant does not see."""
    ins = SIM.PROG[pc]
    if wref(ins) in RING_WORDS:
        return False
    d = defined(ins)
    for q in succs(pc):
        for name, rs, body in CLAUSES:
            if inR(rs, q) and not (inR(rs, pc) and d not in body.locs()):
                return False
        for x, ws in WINDOWS.items():
            if inR(ws, pc) and not (inR(ws, q) and d != x):
                return False
    return True


def specials():
    return [pc for pc in range(len(SIM.PROG)) if not inR(LOCK['deadPc'], pc) and not edge3(pc)]


def frame_field(name, rs, body):
    s = body.lean()
    rw = []
    if '(Q g c)' in s:
        rw.append('hQ (act_rng (by decide) hr hal)')
    if '(QN g c)' in s:
        rw.append('hQN (by sub_rng)')
    if '(B g c)' in s:
        rw.append('hB')
    if not rw:
        return f'    {name} := h.{name}'
    return f'    {name} := fun hr => by rw [{", ".join(rw)}]; exact h.{name} hr'


def quiet_field(name, rs, body):
    xs = sorted(body.locs())
    hx = ', '.join(f'hx "{x}" (by simp)' for x in xs)
    lst = '[' + ', '.join(f'"{x}"' for x in xs) + ']'
    return (f'    {name} := fun hr => by\n'
            f'      obtain ⟨hp, hx⟩ := keepL_use (hch ({lean_ranges(rs)}, {lst}) (by decide)) hr s.g (s.cpu k) v\n'
            f'      have := hk.{name} hp\n'
            f'      simpa only [Q, QN, B, {hx + ", " if hx else ""}eid, hps, hbf] using this')


def print_lean():
    print('-- printed by files/pipe2_ring_tables.py --lean: SecOK')
    print('structure SecOK (g : Store) (c : Cpu) : Prop where')
    for name, rs, body in CLAUSES:
        print(f'  {name} : inR {lean_ranges(rs)} c.pc = true →\n    {body.lean()}')
    print()
    print('-- checks')
    print('def checks : List (List (Nat × Nat) × List String) :=')
    rows = []
    for name, rs, body in CLAUSES:
        rows.append(f'({lean_ranges(rs)}, [{", ".join(chr(34) + x + chr(34) for x in sorted(body.locs()))}])')
    print('  [' + ',\n   '.join(rows) + ']')
    print()
    sp = specials()
    print(f'-- special3 ({len(sp)})')
    print('def special3 (pc : Nat) : Bool :=')
    body = ', '.join(str(x) for x in sp)
    lines, cur = [], '  ['
    for tok in body.split(' '):
        if len(cur) + len(tok) > 98:
            lines.append(cur.rstrip()); cur = '   '
        cur += tok + ' '
    lines.append(cur.rstrip() + '].contains pc')
    print('\n'.join(lines))
    print()
    print('-- frame')
    print('  exact {')
    print(',\n'.join(frame_field(*c) for c in CLAUSES))
    print('  }')
    print()
    print('-- quiet')
    print('  exact {')
    print(',\n'.join(quiet_field(*c) for c in CLAUSES))
    print('  }')


def ranges(pcs):
    out = []
    for pc in sorted(set(pcs)):
        if out and out[-1][1] == pc - 1:
            out[-1][1] = pc
        else:
            out.append([pc, pc])
    return [tuple(r) for r in out]


def main():
    check_text()
    if '--lean' in sys.argv:
        print_lean()
        return
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    rng = random.Random(20261121)
    seen = set()
    for _ in range(runs):
        seen |= run(rng, rng.randrange(2, 5), 30000)
    used = {name for name, rs, _ in CLAUSES if any(inR(rs, pc) for pc in seen)}
    unseen = [name for name, _, _ in CLAUSES if name not in used]
    print(f'pipe2_ring: {runs} runs, {len(CLAUSES)} clauses held at every step; '
          f'{len(seen)} pcs reached; clauses never active: {unseen}')


if __name__ == '__main__':
    main()
