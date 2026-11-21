# Copyright 2026 Pebblebed Management Company, LLC.
"""files/pipe2_wake_tables.py: the clauses of files/pipe2_wake.lean, the
fourth layer of pipe2's invariant (PLAN.md, p3, step 2b), checked on
executions before they are proved, and printed as Lean.

The layer is pipe_wake.lean's for the first program: a CPU asleep in a
wait whose sequence word is still what it read under the pipe's lock is
right to sleep, or some CPU owes its channel a wake. With the records,
the conditions are:

* a reader (the peek's wait, 140 to 148, and the socket read's, 636 to
  644) is right to sleep with no record held and a write end open
  (`RB`);
* a writer (the write's wait, 383 to 391) with a read end open and
  less room than it needs, or no free slot and no merge into the
  newest record (`WB`, `MG`);
* a faulted write (pipe_write_fault's wait, 301 to 309) with a read end
  open, no free slot and no merge (`FB`).

Owed (`oweR`, `oweW`): to the readers, a writer from its store of the
count of records to its wake (435, the merge path's too, and the empty
record's at 281), and the closer of a write end from its store of the
count of write ends; to the writers, a commit from its store of len to
its wake, a socket's read once it has taken something (bytes, or an
empty record) to its wake, and the closer of a read end.

The clauses (`WkOK`) are a CPU's facts at its pc, under its pipe's lock
or of its own locals, in pipe2_ring_tables.py's language with the
pipe's other words (`Wd`) and the conditions as predicates.

    python3 files/pipe2_wake_tables.py [runs]     check on executions
    python3 files/pipe2_wake_tables.py --lean     print the Lean
"""
import os
import random
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pipe2_ring_tables as RT  # noqa: E402
from pipe2_ring_tables import V, K, P, X, Rel, And, Or, Imp, Min  # noqa: E402,F401

SIM = RT.SIM
S, R, NP = RT.S, RT.R, RT.NP


class Wd(X):
    """A word of the CPU's pipe: `(Wc g c).readers`; a sequence word as
    the store has it, `g "rseq" (c.l "p")`."""
    def __init__(self, w): self.w = w

    def lean(self):
        if self.w in ('rseq', 'wseq'):
            return f'g "{self.w}" (c.l "p")'
        return f'(Wc g c).{self.w}'
    def ev(self, e): return e['m'].gw(self.w, SIM.L(e['c'], 'p'))
    def locs(self): return {'p'}


class WdF(X):
    """A record's fill of the CPU's pipe: `(Wc g c).rfill x`."""
    def __init__(self, a): self.a = RT.ex(a)
    def lean(self): return f'(Wc g c).rfill {RT.arg(self.a)}'

    def ev(self, e):
        return e['m'].gw('rfill', SIM.L(e['c'], 'p') * R + self.a.ev(e) % R)

    def locs(self): return {'p'} | self.a.locs()


def mg_py(m, p, n):
    rc = m.gw('rcnt', p)
    if not (n < S and rc != 0):
        return False
    last = (m.gw('rhead', p) + rc - 1) % R
    return m.gw('rfill', p * R + last) + n <= S


class Pred(P):
    """A condition on the CPU's pipe: `RB g (c.l "p")`, `WB g (c.l "p")
    need n`, `FB g (c.l "p") n`, `MG g (c.l "p") n`."""
    def __init__(self, name, *args): self.name, self.args = name, [RT.ex(a) for a in args]

    def lean(self):
        return f'{self.name} (Wc g c)' + ''.join(' ' + RT.arg(a) for a in self.args)

    def ev(self, e):
        m, p = e['m'], SIM.L(e['c'], 'p')
        a = [x.ev(e) for x in self.args]
        return PRED[self.name](m, p, *a)

    def locs(self): return {'p'}.union(*(a.locs() for a in self.args))


def rb(m, p): return m.gw('rcnt', p) == 0 and m.gw('writers', p) != 0
def wb(m, p, need, n):
    return m.gw('readers', p) != 0 and (
        max(0, S - m.gw('len', p)) < need or (not mg_py(m, p, n) and m.gw('rcnt', p) == R))
def fb(m, p, n): return m.gw('readers', p) != 0 and not mg_py(m, p, n) and m.gw('rcnt', p) == R


PRED = {'RB': rb, 'WB': wb, 'FB': fb, 'MG': mg_py}


class Not(P):
    def __init__(self, a): self.a = a
    def lean(self): return f'¬ ({self.a.lean()})'
    def ev(self, e): return not self.a.ev(e)
    def locs(self): return self.a.locs()


p, n, k, rc, rc0, got, t, rl, wr, rd, sq, ln, room, need, mg, ev, first, rdr, r, rh, lt, lf = (
    V(x) for x in ('p', 'n', 'k', 'rc', 'rc0', 'got', 't', 'rl', 'wr', 'rd', 'sq', 'ln', 'room',
                   'need', 'mg', 'ev', 'first', 'rdr', 'r', 'rh', 'lt', 'lf'))
SZ, RC, PB = K('SZ'), K('RC'), K('PB')
rcnt, length, readers, writers, rseq, wseq, rhead = (
    Wd(w) for w in ('rcnt', 'len', 'readers', 'writers', 'rseq', 'wseq', 'rhead'))

CLAUSES = []


def C(name, ranges, body):
    CLAUSES.append((name, ranges, body))


# the peek (84 to 162): no record and a write end open, under the lock
C('pk1', [(121, 125), (129, 131), (135, 136)], rcnt == 0)
C('pk2', [(123, 125), (129, 131), (135, 136)], wr == writers)
C('pk3', [(124, 125)], (wr == 0) | (first == 0))
C('pk4', [(129, 131), (135, 136)], wr != 0)
C('pk5', [(136, 148)], sq <= rseq)
# the commit's pop of a record (195 to 197): its count loaded under the lock
C('cm1', [(196, 197)], rc == rcnt)
# the socket's read (564 to 650): its loop's record count, then the wait
C('sk0', [(582, 583)], got == 0)
C('sk1', [(584, 611)], (rc <= rc0) & ((got != 0) >> (rc0 != 0)))
C('sk2', [(584, 584), (611, 611)], rc == rcnt)
C('sk3', [(590, 609)], (t == 0) >> (rl == t))
C('sk9', [(608, 609)], (rc0 != 0) & ((rl == t) >> (rc < rc0)))
C('sk4', [(620, 623), (627, 629), (633, 635)], rcnt == 0)
C('sk5', [(621, 623), (627, 629), (633, 635)], wr == writers)
C('sk6', [(622, 623)], wr == 0)
C('sk7', [(627, 629), (633, 635)], wr != 0)
C('sk8', [(634, 644)], sq <= rseq)
# the write (327 to 441): a read end open, and blocked
C('wr1', [(339, 341), (350, 369), (376, 376), (411, 438)], rd == readers)
C('wr2', [(340, 341)], rd == 0)
C('wr3', [(350, 369), (376, 376), (411, 438)], rd != 0)
C('wr4', [(364, 366), (411, 435)], (mg == 0) >> Not(Pred('MG', n)))
# its merge test (357 to 366), in the words
C('wr7', [(357, 366)], rc == rcnt)
C('wr8', [(358, 363)], mg == 0)
C('wr9', [(359, 363)], (n < PB) & (rc != 0))
C('wr10', [(360, 363)], rh == rhead)
C('wr11', [(361, 363)], lt == (rh + (rc - 1)) % RC)
C('wr12', [(362, 363)], lf == WdF(lt))
C('wr13', [(363, 364)], Pred('MG', n))
C('wr14', [(351, 366)], ln == length)
C('wr15', [(352, 366)], room == SZ - ln)
C('wr5', [(367, 367), (376, 376)], Pred('WB', need, n))
C('wr6', [(377, 391)], sq <= wseq)
# the faulted write (242 to 326): no slot and no merge
C('wf1', [(253, 255), (260, 272), (276, 283), (288, 290), (294, 296)], rd == readers)
C('wf2', [(254, 255)], rd == 0)
C('wf3', [(260, 272), (276, 283), (288, 290), (294, 296)], rd != 0)
C('wf4', [(268, 270), (276, 276), (288, 290), (294, 296)], (mg == 0) >> Not(Pred('MG', n)))
# its merge test (261 to 270), in the words
C('wf0', [(261, 270)], rc == rcnt)
C('wf9', [(262, 266)], mg == 0)
C('wf10', [(263, 266)], (n < PB) & (rc != 0))
C('wf11', [(264, 266)], rh == rhead)
C('wf12', [(265, 266)], lt == (rh + (rc - 1)) % RC)
C('wf13', [(266, 266)], lf == WdF(lt))
C('wf14', [(267, 268)], Pred('MG', n))
C('wf5', [(271, 274)], mg != 0)
C('wf6', [(276, 276)], mg == 0)
C('wf7', [(288, 288), (294, 294)], Pred('FB', n))
C('wf8', [(295, 309)], sq <= wseq)
# the closes: which end
C('cl1', [(453, 478)], rdr == 1)
C('cl2', [(485, 510)], rdr == 0)
# the other end's path of a close, which its `rdr` rules out
C('cl3', [(466, 467), (473, 473), (498, 499), (505, 505)], rdr == 0)
C('cl4', [(463, 464), (471, 471), (495, 496), (503, 503)], rdr != 0)
# the read end's poll (514 to 536): what it reports
C('pr1', [(525, 527)], rc == rcnt)
C('pr2', [(526, 527)], wr == writers)
C('pr3', [(529, 529)], ev == 0)
C('pr4', [(530, 530)], (ev == 0) & (rc != 0))
C('pr5', [(531, 531)], (ev == 1) & (rc != 0))
C('pr6', [(532, 532)], ((rc != 0) >> (ev == 1)) & ((rc == 0) >> (ev == 0)))
C('pr7', [(533, 533)], ((rc != 0) >> (ev == 1)) & ((rc == 0) >> (ev == 0)) & (wr == 0))
C('pr8', [(534, 534)], ((rc != 0) >> (ev == 17)) & ((rc == 0) >> (ev == 16)) & (wr == 0))
C('pr9', [(535, 535)],
  ((rc != 0) >> (((wr == 0) >> (ev == 17)) & ((wr != 0) >> (ev == 1)))) &
  ((rc == 0) >> (((wr == 0) >> (ev == 16)) & ((wr != 0) >> (ev == 0)))))
# the write end's poll (539 to 562)
A = (ln < SZ) & (rc < RC)
C('pw1', [(550, 553)], ln == length)
C('pw2', [(551, 553)], rc == rcnt)
C('pw3', [(552, 553)], rd == readers)
C('pw4', [(555, 555)], ev == 0)
C('pw5', [(556, 556)], (ev == 0) & A)
C('pw6', [(557, 557)], (ev == 4) & A)
C('pw7', [(558, 558)], (A >> (ev == 4)) & (Not(A) >> (ev == 0)))
C('pw8', [(559, 559)], (A >> (ev == 4)) & (Not(A) >> (ev == 0)) & (rd == 0))
C('pw9', [(560, 560)], (A >> (ev == 12)) & (Not(A) >> (ev == 8)) & (rd == 0))
C('pw10', [(561, 561)],
  (A >> (((rd == 0) >> (ev == 12)) & ((rd != 0) >> (ev == 4)))) &
  (Not(A) >> (((rd == 0) >> (ev == 8)) & ((rd != 0) >> (ev == 0)))))

# the waits: (from, to) of each sleeper's range after its load of the
# sequence word, the channel, and its condition
SLEEP = {
    'peek': ([(136, 148)], 'rseq'),
    'sock': ([(634, 644)], 'rseq'),
    'write': ([(377, 391)], 'wseq'),
    'fault': ([(295, 309)], 'wseq'),
}


def inR(rs, pc): return any(a <= pc <= b for a, b in rs)


def L(c, x): return SIM.L(c, x)


def owe_r(c):
    pc = c['pc']
    return inR([(436, 439), (282, 284)], pc) or (inR([(500, 502), (505, 505)], pc) and L(c, 'rdr') == 0)


def owe_w(c):
    pc = c['pc']
    if inR([(191, 201)], pc):
        return True
    if inR([(601, 609)], pc):
        return True
    if inR([(584, 600), (610, 614)], pc) and (L(c, 'got') != 0 or L(c, 'rc') < L(c, 'rc0')):
        return True
    return inR([(465, 465), (468, 471)], pc) and L(c, 'rdr') == 1


def condition(m, c, kind):
    pp = L(c, 'p')
    if kind in ('peek', 'sock'):
        return rb(m, pp)
    if kind == 'write':
        return wb(m, pp, L(c, 'need'), L(c, 'n'))
    return fb(m, pp, L(c, 'n'))


def check_text():
    """Every clause that reads a word of the pipe lies where its CPU holds
    the pipe's lock (pipe2_lock.lean's `heldPc`), or a pc nothing reaches."""
    held, dead = RT.LOCK['heldPc'], RT.LOCK['deadPc']
    for name, rs, body in CLAUSES:
        s = body.lean()
        if 'g "' not in s and ' g (c.l' not in s:
            continue
        if name in ('pk5', 'sk8', 'wr6', 'wf8'):
            continue                    # sq <= the sequence word: it only goes up
        for a, b in rs:
            for pc in range(a, b + 1):
                assert inR(held, pc) or inR(dead, pc), ('a fact of the words outside the lock', name, pc)


def check_state(m):
    e0 = {'m': m}
    for c in m.cpus:
        e = dict(e0, c=c)
        for name, rs, body in CLAUSES:
            if inR(rs, c['pc']):
                assert body.ev(e), ('a clause fails', name, 'pc', c['pc'], dict(c['l']))
    for c in m.cpus:
        for kind, (rs, chan) in SLEEP.items():
            if inR(rs, c['pc']) and m.gw(chan, L(c, 'p')) == L(c, 'sq'):
                if condition(m, c, kind):
                    continue
                pp = L(c, 'p')
                owe = owe_r if chan == 'rseq' else owe_w
                assert any(owe(d) and L(d, 'p') == pp for d in m.cpus), \
                    ('a sleeper not right to sleep, and no wake owed', kind, c['pc'], dict(c['l']))


def run(rng, n, steps):
    mdl = RT.Model(SIM.PROG, n, rng, rng.choice((SIM.BUSY, SIM.EVEN)))
    stall = {}
    seen = set()
    for _ in range(steps):
        kk = rng.randrange(n)
        if stall.get(kk, 0) > 0:
            stall[kk] -= 1; continue
        if rng.random() < 0.002: stall[kk] = rng.randrange(300)
        before = [owe_r(c) or owe_w(c) for c in mdl.cpus]
        c = mdl.cpus[kk]
        pc0 = c['pc']
        owing = (owe_r(c), owe_w(c), L(c, 'p'))
        mdl.step(kk)
        seen.add(c['pc'])
        # a debt is paid: a CPU that owed still owes after its own step, or
        # that step counted the sequence word up
        ins = SIM.PROG[pc0]
        paid_r = ins[0] == '.fetchAdd' and ins[2][1] == 'rseq'
        paid_w = ins[0] == '.fetchAdd' and ins[2][1] == 'wseq'
        if owing[0]:
            assert owe_r(c) or paid_r, ('a reader\'s wake owed and not paid', pc0)
        if owing[1]:
            assert owe_w(c) or paid_w, ('a writer\'s wake owed and not paid', pc0)
        del before
        if c['pc'] in mdl.lm.tail and rng.random() < 0.05: stall[kk] = rng.randrange(300)
        check_state(mdl)
    return seen


SEQ_CLAUSES = {'pk5': 'rseq', 'sk8': 'rseq', 'wr6': 'wseq', 'wf8': 'wseq'}
WINDOWS_OWE = {'R': [(282, 284), (436, 439), (500, 502), (505, 505)],
               'W': [(191, 201), (465, 465), (468, 471), (601, 609)],
               'Wt': [(584, 600), (610, 614)]}
SLEEP_LEAN = {'slpR': [(136, 148), (634, 644)], 'slpW': [(377, 391)], 'slpF': [(295, 309)]}
SLEEP_LOCS = {'slpR': ['sq', 'p'], 'slpW': ['sq', 'p', 'need', 'n'], 'slpF': ['sq', 'p', 'n']}
WAKE_WORDS = ('rcnt', 'len', 'readers', 'writers', 'rhead', 'rfill', 'rseq', 'wseq')


def wref(ins):
    if ins[0] == '.store':
        return ins[1][1]
    if ins[0] in ('.fetchAdd', '.cas', '.xchg'):
        return ins[2][1]
    return None


def edge4(pc):
    """files/pipe2_wake.lean's `edge4`."""
    ins = SIM.PROG[pc]
    if wref(ins) in WAKE_WORDS:
        return False
    d = RT.defined(ins)
    for q in RT.succs(pc):
        for name, rs, body in CLAUSES:
            if inR(rs, q) and not (inR(rs, pc) and d not in body.locs()):
                return False
        for nm, rs in SLEEP_LEAN.items():
            if inR(rs, q) and not (inR(rs, pc) and d not in SLEEP_LOCS[nm]):
                return False
        for nm, rs in (('R', WINDOWS_OWE['R']), ('W', WINDOWS_OWE['W'])):
            if inR(rs, pc) and not (inR(rs, q) and d != 'p'):
                return False
        if inR(WINDOWS_OWE['Wt'], pc) and not (inR(WINDOWS_OWE['Wt'], q) and
                                                d not in ('p', 'got', 'rc', 'rc0')):
            return False
    return True


def specials():
    return [pc for pc in range(len(SIM.PROG)) if not inR(RT.LOCK['deadPc'], pc) and not edge4(pc)]


def frame_field(name, rs, body):
    s = body.lean()
    if name in SEQ_CLAUSES:
        which = '1' if SEQ_CLAUSES[name] == 'rseq' else '2'
        return f'    {name} := fun hr => Nat.le_trans (h.{name} hr) hs.{which}'
    if '(Wc g c)' in s:
        return f'    {name} := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.{name} hr'
    return f'    {name} := h.{name}'


def quiet_field(name, rs, body):
    xs = sorted(body.locs())
    hx = ', '.join(f'hx "{x}" (by simp)' for x in xs)
    lst = '[' + ', '.join(f'"{x}"' for x in xs) + ']'
    return (f'    {name} := fun hr => by\n'
            f'      obtain ⟨hp, hx⟩ := keepL_use (hch ({RT.lean_ranges(rs)}, {lst}) (by decide)) hr s.g (s.cpu k) v\n'
            f'      have := hk.{name} hp\n'
            f'      simpa only [Wc, {hx + ", " if hx else ""}hwv, hrs, hws] using this')


def print_lean():
    print('-- printed by files/pipe2_wake_tables.py --lean: WkOK')
    print('structure WkOK (g : Store) (c : Cpu) : Prop where')
    for name, rs, body in CLAUSES:
        print(f'  {name} : inR {RT.lean_ranges(rs)} c.pc = true →\n    {body.lean()}')
    print()
    print('-- checks4')
    print('def checks4 : List (List (Nat × Nat) × List String) :=')
    rows = []
    for name, rs, body in CLAUSES:
        rows.append(f'({RT.lean_ranges(rs)}, [{", ".join(chr(34) + x + chr(34) for x in sorted(body.locs()))}])')
    print('  [' + ',\n   '.join(rows) + ']')
    print()
    sp = specials()
    print(f'-- special4 ({len(sp)})')
    print('def special4 (pc : Nat) : Bool :=')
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


def main():
    check_text()
    if '--lean' in sys.argv:
        print_lean()
        return
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    rng = random.Random(20261122)
    seen = set()
    for _ in range(runs):
        seen |= run(rng, rng.randrange(2, 5), 30000)
    used = {name for name, rs, _ in CLAUSES if any(inR(rs, pc) for pc in seen)}
    unseen = [name for name, _, _ in CLAUSES if name not in used]
    print(f'pipe2_wake: {runs} runs, {len(CLAUSES)} clauses held at every step, every sleeper '
          f'right to sleep or owed a wake, every debt paid; clauses never active: {unseen}')


if __name__ == '__main__':
    main()
