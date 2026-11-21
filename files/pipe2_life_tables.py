# Copyright 2026 Pebblebed Management Company, LLC.
"""files/pipe2_life_tables.py: files/pipe2_life.lean's tables (PLAN.md, p3,
step 2b), and its table's check, on executions of nothing: over the text.

The second layer of the pipe's invariant says who may touch a pipe and
counts its ends. Its tables are of two kinds here.

* The roles (`rEd`, `wEd`, `cLd`, `fRd`, `mKd`: where a CPU's read end,
  write end, closer's reference, freer's and maker's pipe are read from),
  the closer's loads under the lock (`gfacts`), the maker's stores
  (`mkRPc`, `mkWPc`) and the close's other branch (`dead2Pc`) are of the
  lifetime's code, which pipe2.lean has as the first program (files/
  pipe.lean, removed when pipe2 replaced it) had it at other pcs: they
  were that program's tables, carried by an alignment of the two flat
  forms (a range by its ends, so an instruction pipe2 inserts inside one,
  the ghost `l := p` before a release, is in it), and are kept here as
  that alignment left them.
* A CPU's own facts (`re0Pc`, ..., `rdr0Pc`) are computed of pipe2's text
  by a dataflow over its edges: a fact holds at a pc when every path into
  it makes it hold (an assignment, a branch's arm), and no assignment of
  the locals it reads lies between.

Then it checks `edge2` (pipe2_life.lean's) of every instruction that is not
special, dead or the close's other branch, and lists the special ones:
the stores of the lifetime's words and the instructions that make a fact
or move a role. `--lean` prints the tables as Lean.

    python3 files/pipe2_life_tables.py [--lean]
"""
import os
import re
import sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T  # noqa: E402

NEW = T.load_prog(os.path.join(HERE, 'pipe2.lean'))
N = len(NEW)


def inR(rs, pc):
    return any(a <= pc <= b for a, b in rs)


# ---- the roles -------------------------------------------------------------
# Carried from the first program's tables (files/pipe_life.lean, now
# removed) by an alignment of the two flat forms (a range by its ends, so
# the ghost `l := p` pipe2 inserts before a release falls inside one), and
# kept here at pipe2's pcs.

def src_tables():
    """Each role as a list of (ranges, source), first match, else the
    default."""
    return {
        'rEd': ([([(19, 19), (21, 22)], ('v', 'np')), ([(452, 464)], ('v', 'p')),
                 ([(30, 30)], ('zero',)), ([(29, 29)], ('vUnless', 'bx', 0, 're'))],
                ('v', 're')),
        'wEd': ([([(19, 19), (21, 23)], ('v', 'np')), ([(484, 499)], ('v', 'p')),
                 ([(43, 43)], ('zero',)), ([(42, 42)], ('vUnless', 'bx', 0, 'we'))],
                ('v', 'we')),
        # a closer's reference from the pc after its count's store, the
        # ghost `l := p` and the release between
        'cLd': ([([(465, 474), (500, 506)], ('v', 'p'))], ('zero',)),
        'fRd': ([([(475, 475), (507, 507)], ('vIf', 'o', 1, 'p')),
                 ([(476, 476), (508, 508)], ('v', 'p'))], ('zero',)),
        'mKd': ([([(9, 9)], ('vIf', 'ok', 0, 'np')), ([(10, 18)], ('v', 'np'))], ('zero',)),
    }


SRC = src_tables()


def src_at(name, pc):
    rules, dflt = SRC[name]
    for rs, s in rules:
        if inR(rs, pc):
            return s
    return dflt


def src_reads(s):
    if s[0] == 'zero':
        return []
    if s[0] == 'v':
        return [s[1]]
    return [s[1], s[3]]


GFACTS = [([(464, 464)], 'e', 'readers'), ([(499, 499)], 'e', 'writers')]
MKR = [(17, 18)]
MKW = [(18, 18)]
DEAD2 = [(466, 467), (473, 473), (495, 497), (503, 504)]


# ---- a CPU's own facts, by dataflow -------------------------------------

FACTS = {
    're0': lambda k: ('re', 'eq0') in k,
    'we0': lambda k: ('we', 'eq0') in k,
    'rd': lambda k: ('p', 'eqre') in k and ('re', 'nz') in k,
    'wr': lambda k: ('p', 'eqwe') in k and ('we', 'nz') in k,
    'renz': lambda k: ('re', 'nz') in k,
    'wenz': lambda k: ('we', 'nz') in k,
    'npnz': lambda k: ('np', 'nz') in k,
    'pnz': lambda k: ('p', 'nz') in k,
    'rdr1': lambda k: ('rdr', 'eq1') in k,
    'rdr0': lambda k: ('rdr', 'eq0') in k,
}
FACT_LOCALS = {'re0': ['re'], 'we0': ['we'], 'rd': ['p', 're'], 'wr': ['p', 'we'], 'renz': ['re'],
               'wenz': ['we'], 'npnz': ['np'], 'pnz': ['p'], 'rdr1': ['rdr'], 'rdr0': ['rdr']}


def succs(pc):
    ins = NEW[pc]
    if ins[0] == '.jmp':
        return [ins[1]]
    if ins[0] == '.br':
        return [pc + 1] if ins[1] == ('.tt',) else [pc + 1, ins[2]]
    return [pc + 1] if pc + 1 < N else []


def defined(ins):
    return ins[1] if ins[0] in ('.assign', '.load', '.fetchAdd', '.cas', '.xchg', '.choose') else None


def kill(k, x):
    return {f for f in k if f[0] != x and not (f[0] == 'p' and f[1] in ('eq' + x,))}


def cond_facts(c, truth):
    """What a branch's condition says of the locals, on the arm it holds
    (truth) or fails."""
    out = set()
    if c[0] == '.ne' and c[2] == ('.lit', 0) and c[1][0] == '.var':
        out.add((c[1][1], 'nz') if truth else (c[1][1], 'eq0'))
    elif c[0] == '.eq' and c[2] == ('.lit', 0) and c[1][0] == '.var':
        out.add((c[1][1], 'eq0') if truth else (c[1][1], 'nz'))
    elif c[0] == '.eq' and c[2][0] == '.lit' and c[2][1] != 0 and c[1][0] == '.var' and truth:
        out.add((c[1][1], 'nz'))
        if c[2][1] == 1:
            out.add((c[1][1], 'eq1'))
    elif c[0] == '.and' and truth:
        out |= cond_facts(c[1], True) | cond_facts(c[2], True)
    elif c[0] == '.or' and not truth:
        out |= cond_facts(c[1], False) | cond_facts(c[2], False)
    return out


def transfer(pc, k):
    """The facts on each edge out of pc."""
    ins = NEW[pc]
    outs = []
    if ins[0] == '.br' and ins[1] != ('.tt',):
        outs.append((pc + 1, k | cond_facts(ins[1], True)))
        outs.append((ins[2], k | cond_facts(ins[1], False)))
        return outs
    k2 = set(k)
    x = defined(ins)
    if x is not None:
        k2 = kill(k2, x)
        if ins[0] == '.assign':
            e = ins[2]
            if e == ('.lit', 0):
                k2.add((x, 'eq0'))
            elif e[0] == '.lit' and e[1] != 0:
                k2.add((x, 'nz'))
                if e[1] == 1:
                    k2.add((x, 'eq1'))
            elif e[0] == '.var':
                y = e[1]
                for f in k:
                    if f[0] == y and f[1] in ('nz', 'eq0', 'eq1'):
                        k2.add((x, f[1]))
                if x == 'p' and y in ('re', 'we'):
                    k2.add(('p', 'eq' + y))
    return [(q, k2) for q in succs(ins and pc)]


def dataflow():
    state = {0: frozenset()}
    work = [0]
    while work:
        pc = work.pop()
        for q, k in transfer(pc, set(state[pc])):
            if q >= N:
                continue
            k = frozenset(k)
            if q in state:
                j = state[q] & k
                if j != state[q]:
                    state[q] = j
                    work.append(q)
            else:
                state[q] = k
                work.append(q)
    return state


STATE = dataflow()
REACH = set(STATE)


def fact_table(name):
    return [pc for pc in sorted(REACH) if FACTS[name](STATE[pc])]


TABLES = {name: fact_table(name) for name in FACTS}


def ranges(pcs):
    out = []
    for pc in sorted(set(pcs)):
        if out and out[-1][1] == pc - 1:
            out[-1][1] = pc
        else:
            out.append([pc, pc])
    return [tuple(r) for r in out]


# ---- the check of edge2 -------------------------------------------------

LIFE = ('plive', 'readers', 'writers', 'closed', 'boxr', 'boxw')


def wref(ins):
    if ins[0] == '.store':
        return ins[1][1]
    if ins[0] in ('.fetchAdd', '.cas', '.xchg'):
        return ins[2][1]
    return None


def edge2(pc):
    ins = NEW[pc]
    why = []
    if wref(ins) in LIFE:
        why.append('writes ' + wref(ins))
    d = defined(ins)
    for q in succs(pc) if not (ins[0] == '.br' and ins[1] == ('.tt',)) else [pc + 1]:
        for name in SRC:
            a, b = src_at(name, pc), src_at(name, q)
            if a != b or d in src_reads(a):
                why.append(f'{name} {q}')
        sets = {name: set(t) for name, t in TABLES.items()}
        for name, xs in FACT_LOCALS.items():
            if q in sets[name] and not (pc in sets[name] and d not in xs):
                why.append(f'{name} {q}')
        for nm, xs, R in [('mkR', ['np'], MKR), ('mkW', ['np'], MKW)]:
            if inR(R, q) and not (inR(R, pc) and d not in xs):
                why.append(f'{nm} {q}')
        if inR(DEAD2, q):
            why.append(f'dead2 {q}')
        for rs, x, _ in GFACTS:
            if inR(rs, q) and not (inR(rs, pc) and d not in (x, 'p')):
                why.append(f'gfact {q}')
    return why


def lock_dead():
    text = open(os.path.join(HERE, 'pipe2_lock.lean')).read()
    body = re.search(r'def deadPc \(pc : Nat\) : Bool :=\n  inR \[(.*?)\] pc', text).group(1)
    return [tuple(map(int, m)) for m in re.findall(r'\((\d+), (\d+)\)', body)]


DEAD = lock_dead()


def specials():
    out = []
    for pc in range(N):
        if inR(DEAD, pc) or inR(DEAD2, pc):
            continue
        if edge2(pc):
            out.append(pc)
    return out


def main():
    sp = specials()
    if '--lean' not in sys.argv:
        print(f'{N} instructions; {len(sp)} special')
        for pc in sp:
            print(pc, NEW[pc], edge2(pc)[:4])
        return
    for name, (rules, dflt) in SRC.items():
        print(name, rules, dflt)
    for name, t in TABLES.items():
        print(name, ranges(t))
    print('gfacts', GFACTS)
    print('mkR', MKR, 'mkW', MKW, 'dead2', DEAD2)
    print('special2', ranges(sp))


if __name__ == '__main__':
    main()
