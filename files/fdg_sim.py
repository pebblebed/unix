# Copyright 2026 Pebblebed Management Company, LLC.
# Check files/fdg.lean's invariant on executions before proving it
# (HACKING.md, traps: "Check an invariant on executions"; PLAN.md,
# c26). Nothing of the program or of the per-CPU clauses is written
# again here: the program is the `progAL` literal, the clauses are the
# role definitions, the held lists and the fields of LocOK and GlobOK
# (and of SLoc and SGlob, the storages' clauses, where the text has
# them), read from the Lean text and translated; the clauses of `Inv`
# over the whole system are written here beside their names. The
# second program, `progPL` (the storages' words where `progAL` has the
# tables': the C's), runs beside the first, instruction for
# instruction, and after every step the first's memory must be the
# second's seen through each table's storage and size (`view`): what
# files/fdg_view.lean proves.
#
# Random interleavings in which one CPU now and then stalls for
# hundreds of steps. The table is run small (FD_MAX 16, FD_SMALL 4:
# the constants are replaced in the text read, a pc that happens to be
# 1024 or 64 left alone), so a growth is a few dozen steps and races
# what the other CPUs do on the same table; the events the theorems
# are about are counted, and a run with none of some kind fails. From
# the root:
#   python3 files/fdg_sim.py [steps] [cpus] [seed]
import contextlib
import io
import random
import re
import sys

FDMAX, FDSMALL = 16, 4


def shrink(text):
    """FD_MAX and FD_SMALL made small, in the clauses' text: a numeral
    1024, 1025 or 64 that is not a pc."""
    keep = []

    def name(i):                         # no digit in a marker
        return ''.join(chr(97 + int(d)) for d in str(i))

    def hold(m):
        keep.append(m.group(0))
        return f'@{name(len(keep) - 1)}@'
    text = re.sub(r'c\.pc (?:=|≠|≤) \d+|\d+ ≤ c\.pc|putHeld c \d+|2 \^ 64', hold, text)
    text = re.sub(r'\b1024\b', str(FDMAX), text)
    text = re.sub(r'\b1025\b', str(FDMAX + 1), text)
    text = re.sub(r'\b64\b', str(FDSMALL), text)
    back = {name(i): k for i, k in enumerate(keep)}
    return re.sub(r'@([a-j]+)@', lambda m: back[m.group(1)], text)


def shrink_prog(text):
    text = text.replace('(.sym "FD_MAX" 1024)', f'(.sym "FD_MAX" {FDMAX})')
    text = text.replace('(.sym "FD_SMALL" 64)', f'(.sym "FD_SMALL" {FDSMALL})')
    return text.replace('(.lit 1025)', f'(.lit {FDMAX + 1})')


RAW = open('files/fdg.lean', encoding='utf-8').read()
_a, _b = RAW.index('def progAL'), RAW.index('theorem progA_eq')
SRC = shrink(RAW[:_a]) + shrink_prog(RAW[_a:_b]) + shrink(RAW[_b:])

TOK = re.compile(r'\s*(?:(\d+)|"([^"]*)"|(\+\+|[()\[\],→∨∧¬=≠≤<+*^∀-])|([A-Za-z_.][A-Za-z_0-9.\']*))')


def tokens(text):
    out, i = [], 0
    text = text.rstrip()
    while i < len(text):
        m = TOK.match(text, i)
        if not m:
            raise SyntaxError(f'cannot read {text[i:i + 30]!r}')
        i = m.end()
        if m.group(1) is not None:
            out.append(('num', int(m.group(1))))
        elif m.group(2) is not None:
            out.append(('str', m.group(2)))
        elif m.group(3) is not None:
            out.append(('sym', m.group(3)))
        else:
            out.append(('id', m.group(4)))
    return out


# --- The program: an s-expression per instruction ---------------------

def sexpr(toks, i):
    kind, val = toks[i]
    if kind == 'sym' and val == '(':
        items, i = [], i + 1
        while toks[i] != ('sym', ')'):
            item, i = sexpr(toks, i)
            items.append(item)
        return items, i + 1
    return val, i + 1


def read_prog():
    body = SRC[SRC.index('def progAL'):]
    body = body[body.index('[\n') + 2:body.index('\n    ]')]
    prog = []
    for line in body.split('\n'):
        line = re.sub(r',?\s*--.*$', '', line)
        toks = tokens(line)
        ins, i = [], 0
        while i < len(toks):
            item, i = sexpr(toks, i)
            ins.append(item)
        prog.append(ins)
    return prog


def ev(e, c):
    if e == '.cpu':
        return c.id
    h = e[0]
    if h == '.lit':
        return e[1]
    if h == '.var':
        return c.l.get(e[1], 0)
    if h == '.sym':
        return e[2]
    if h == '.add':
        return ev(e[1], c) + ev(e[2], c)
    if h == '.sub':
        return max(ev(e[1], c) - ev(e[2], c), 0)
    if h == '.mul':
        return ev(e[1], c) * ev(e[2], c)
    raise ValueError(e)


def cond(b, c):
    if b == '.tt':
        return True
    h = b[0]
    if h == '.eq':
        return ev(b[1], c) == ev(b[2], c)
    if h == '.ne':
        return ev(b[1], c) != ev(b[2], c)
    if h == '.lt':
        return ev(b[1], c) < ev(b[2], c)
    if h == '.and':
        return cond(b[1], c) and cond(b[2], c)
    if h == '.or':
        return cond(b[1], c) or cond(b[2], c)
    raise ValueError(b)


def ref(r, c):
    return (r[1], ev(r[2], c)) if r[0] == 'Ref.at' else (r[1], 0)


class Cpu:
    def __init__(self, i):
        self.pc, self.id, self.l = 0, i, {}


class G(dict):
    """Shared memory: a word never written reads 0."""
    def __call__(self, w, i):
        return self.get((w, i), 0)


def step(prog, g, c, v):
    """model/Sem.lean's execInstr."""
    if c.pc >= len(prog):
        return
    ins = prog[c.pc]
    op = ins[0]
    nxt = c.pc + 1
    if op == '.assign':
        c.l[ins[1]] = ev(ins[2], c)
    elif op == '.load':
        c.l[ins[1]] = g(*ref(ins[2], c))
    elif op == '.store':
        g[ref(ins[1], c)] = ev(ins[2], c)
    elif op == '.fetchAdd':
        r = ref(ins[2], c)
        old = g(*r)
        g[r] = old + ev(ins[3], c)
        c.l[ins[1]] = old
    elif op == '.cas':
        r = ref(ins[2], c)
        old = g(*r)
        if old == ev(ins[3], c):
            g[r] = ev(ins[4], c)
        c.l[ins[1]] = old
    elif op == '.xchg':
        r = ref(ins[2], c)
        old = g(*r)
        g[r] = ev(ins[3], c)
        c.l[ins[1]] = old
    elif op == '.choose':
        c.l[ins[1]] = v if v < ev(ins[2], c) else 0
    elif op == '.br':
        nxt = c.pc + 1 if cond(ins[1], c) else ins[2]
    elif op == '.jmp':
        nxt = ins[1]
    elif op == '.prim':
        pass
    else:
        raise ValueError(ins)
    c.pc = nxt


# --- The clauses: Lean propositions to Python -------------------------

CONST = {}


class P:
    """A recursive-descent translator for the fragment the clauses use."""
    def __init__(self, toks, defs):
        self.t, self.i, self.defs = toks, 0, defs

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else (None, None)

    def take(self, val=None):
        tok = self.peek()
        if val is not None and tok[1] != val:
            raise SyntaxError(f'expected {val}, found {tok}')
        self.i += 1
        return tok

    def forall(self):
        self.take()
        x = self.take()[1]
        self.take(',')
        return f'all(({self.imp()}) for {x} in range(FDMAX + 1))'

    def imp(self):
        if self.peek() == ('sym', '∀'):
            return self.forall()
        a = self.disj()
        if self.peek() == ('sym', '→'):
            self.take()
            return f'((not {a}) or {self.imp()})'
        return a

    def disj(self):
        a = self.conj()
        while self.peek() == ('sym', '∨'):
            self.take()
            a = f'({a} or {self.conj()})'
        return a

    def conj(self):
        a = self.neg()
        while self.peek() == ('sym', '∧'):
            self.take()
            a = f'({a} and {self.neg()})'
        return a

    def neg(self):
        if self.peek() == ('sym', '∀'):
            return self.forall()
        if self.peek() == ('sym', '¬'):
            self.take()
            return f'(not {self.neg()})'
        return self.cmp()

    def cmp(self):
        a = self.sum()
        ops = {'=': '==', '≠': '!=', '≤': '<=', '<': '<'}
        if self.peek()[0] == 'sym' and self.peek()[1] in ops:
            op = ops[self.take()[1]]
            return f'({a} {op} {self.sum()})'
        return a

    def sum(self):
        a = self.app()
        while self.peek()[0] == 'sym' and self.peek()[1] in ('+', '*', '++', '-', '^'):
            op = self.take()[1]
            b = self.app()
            if op == '-':
                a = f'max({a} - {b}, 0)'
            else:
                pyop = {'++': '+', '^': '**'}.get(op, op)
                a = f'({a} {pyop} {b})'
        return a

    def starts_atom(self):
        kind, val = self.peek()
        if kind in ('num', 'str'):
            return True
        if kind == 'id':
            return val not in ('then', 'else')
        return kind == 'sym' and val in ('(', '[')

    def app(self):
        kind, val = self.peek()
        if kind == 'id' and val == 'if':
            self.take()
            a = self.imp()
            self.take('then')
            b = self.imp()
            self.take('else')
            return f'({b} if {a} else {self.imp()})'
        head = self.atom()
        args = []
        while self.starts_atom():
            args.append(self.atom())
        if not args:
            return head
        if head == 'c.l':
            return f'c.l.get({args[0]}, 0)'
        return f'{head}({", ".join(args)})'

    def atom(self):
        kind, val = self.take()
        if kind == 'num':
            return str(val)
        if kind == 'str':
            return repr(val)
        if kind == 'id':
            return str(CONST[val]) if val in CONST else val
        if val == '(':
            a = self.imp()
            self.take(')')
            return a
        if val == '[':
            if self.peek() == ('sym', ']'):
                self.take()
                return '[]'
            a = self.imp()
            self.take(']')
            return f'[{a}]'
        raise SyntaxError(f'unexpected {val}')


def translate(text):
    p = P(tokens(text), None)
    out = p.imp()
    if p.i != len(p.t):
        raise SyntaxError(f'trailing {p.t[p.i:]} in {text!r}')
    return out


def strip_comments(text):
    text = re.sub(r'/--.*?-/', '', text, flags=re.S)
    return re.sub(r'--.*$', '', text, flags=re.M)


ENV = {'FDMAX': FDMAX, 'Sz': lambda x: x in (FDSMALL, FDMAX)}


def read_defs():
    for name, val in re.findall(r'^def (N[TFS]) : Nat := (\d+)', SRC, flags=re.M):
        CONST[name] = int(val)
    text = strip_comments(SRC)
    pat = re.compile(r'^def (\w+) \(c : Cpu\)((?: \(\w+ : Nat\))*) : (?:Prop|List Nat) :=(.*?)(?=^\S)',
                     flags=re.M | re.S)
    for name, params, body in pat.findall(text):
        ps = re.findall(r'\((\w+) : Nat\)', params)
        code = f'lambda {", ".join(["c"] + ps)}: {translate(body)}'
        ENV[name] = eval(code, ENV)


def read_struct(name):
    text = strip_comments(SRC)
    if f'structure {name} ' not in text:
        return []
    body = text[text.index(f'structure {name} '):]
    body = body[body.index('where\n') + 6:]
    body = body[:re.search(r'^\S', body, flags=re.M).start()]
    fields = re.split(r'^  (\w+) : ', body, flags=re.M)[1:]
    out = []
    for fname, ftext in zip(fields[0::2], fields[1::2]):
        out.append((fname, eval(f'lambda g, c: {translate(ftext)}', ENV)))
    return out




# --- The clauses of Inv over the whole system ------------------------

def count_word(g, w, x, m):
    return sum(1 for (w2, j), val in g.items() if w2 == w and j < m and val == x)


def check(g, cpus, loc, glob, only=None):
    for c in cpus:
        if only is None or c is only:
            for name, f in loc:
                if not f(g, c):
                    return f'{name} of CPU {c.id} at pc {c.pc}'
        for name, f in glob:
            if not f(g, c):
                return f'{name} of CPU {c.id} at pc {c.pc}'
    NT, NF, NS = (CONST[k] for k in ('NT', 'NF', 'NS'))
    SB = (NT + 1) * FDMAX
    stake, heldF, heldT, heldR = (ENV[k] for k in ('stake', 'heldF', 'heldT', 'heldR'))
    for a in cpus:
        for b in cpus:
            if a is not b:
                for t in range(NT + 2):
                    if stake(a, t) and stake(b, t):
                        return f'excl: CPUs {a.id} and {b.id} on table {t}'
    for x in range(1, NF + 1):
        want = count_word(g, 'slot', x, SB) + sum(heldF(c).count(x) for c in cpus)
        if g('fcnt', x) != want:
            return f'fcount: file {x} has {g("fcnt", x)}, the references are {want}'
    for t in range(1, NT + 1):
        want = (1 if g('box', 0) == t else 0) + sum(heldT(c).count(t) for c in cpus)
        if g('refs', t) != want:
            return f'tcount: table {t} has {g("refs", t)}, the shares are {want}'
        if g('tlive', t) > 1:
            return f'tlive1: table {t}'
        if g('tlive', t) == 0 and (g('refs', t) != 0 or any(g('slot', t * FDMAX + j) for j in range(FDMAX))):
            return f'dead: table {t}'
    if g('box', 0) > NT:
        return 'boxB'
    marks = {j for (w, j), val in g.items() if w == 'resv' and val}
    held = [a for c in cpus for a in heldR(c)]
    for a in marks | set(held):
        if g('resv', a) != held.count(a):
            return f'rcount: word {a} is {g("resv", a)}, held {held.count(a)} times'
        if g('resv', a) > 1:
            return f'rone: word {a}'
        if g('resv', a) != 0 and g('slot', a) != 0:
            return f'rempty: word {a}'
    for name in GLOBAL:
        if err := GLOBAL[name](g, cpus):
            return f'{name}: {err}'
    return None


def g_capZ(g, cpus):
    for t in range(CONST['NT'] + 1):
        for j in range(g('cap', t), FDMAX):
            if g('slot', t * FDMAX + j) or g('resv', t * FDMAX + j):
                return f'table {t} slot {j} beyond its size {g("cap", t)}'


def g_capV(g, cpus):
    for t in range(CONST['NT'] + 1):
        if g('cap', t) not in (0, FDSMALL, FDMAX):
            return f'table {t} size {g("cap", t)}'


def g_tinit(g, cpus):
    for t in range(1, CONST['NT'] + 1):
        if g('refs', t) >= 1 and (g('cap', t) not in (FDSMALL, FDMAX) or g('stor', t) == 0):
            return f'table {t} is shared with size {g("cap", t)} and storage {g("stor", t)}'


def g_deadS(g, cpus):
    for t in range(1, CONST['NT'] + 1):
        if g('tlive', t) == 0 and g('stor', t) != 0:
            return f'table {t} is not allocated and has storage {g("stor", t)}'


def g_storages(g, cpus):
    NT, NS = CONST['NT'], CONST['NS']
    sown = ENV['sown']
    named = {}
    for t in range(NT + 1):
        x = g('stor', t)
        if x == 0:
            continue
        if x > NS:
            return f'storB: table {t} has storage {x}'
        if x in named:
            return f'sinj: tables {named[x]} and {t} have storage {x}'
        named[x] = t
        if g('slive', x) != 1:
            return f'storL: table {t} has storage {x}, which is not out'
    for x in range(1, NS + 1):
        if g('slive', x) > 1:
            return f'slive1: storage {x}'
        hands = [c.id for c in cpus if sown(c, x)]
        if len(hands) > 1:
            return f'sexcl: storage {x} in the hands of CPUs {hands}'
        if hands and x in named:
            return f'spriv: storage {x} in the hand of CPU {hands[0]} is table {named[x]}\'s'
        if hands and g('slive', x) != 1:
            return f'sownL: storage {x} in the hand of CPU {hands[0]} is not out'
        if g('slive', x) == 1 and not hands and x not in named:
            return f'leak: storage {x} is out, in no hand and no table'
    for c in cpus:
        if sown(c, 0):
            return f'sown0: CPU {c.id}'


GLOBAL = {'capZ': g_capZ, 'capV': g_capV, 'tinit': g_tinit, 'deadS': g_deadS, 'storages': g_storages}


def view(gp):
    """The tables' words of the logical program, read off the C's
    memory: slot j of table t is slot j of t's storage below t's size,
    and nothing from there up, or with no storage."""
    out = {}
    for t in range(CONST['NT'] + 1):
        st, cap = gp('stor', t), gp('cap', t)
        if st == 0:
            continue
        for j in range(min(cap, FDMAX)):
            for lw, pw in (('slot', 'pslot'), ('cloex', 'pclx'), ('resv', 'prsv')):
                val = gp(pw, st * FDMAX + j)
                if val:
                    out[(lw, t * FDMAX + j)] = val
    return out


PWORDS = ('pslot', 'pclx', 'prsv')


def view_err(ga, gp, cpus):
    """What files/fdg_view.lean's relation says of the two memories:
    the tables' words of the first are the second's seen through the
    storages; a storage's words agree where the allocator's zeroing
    has passed and until the storage is a table's with its size; every
    other word is the same."""
    want = view(gp)
    for (w, j), val in ga.items():
        if w in ('slot', 'cloex', 'resv'):
            if val != want.get((w, j), 0):
                return f'{w}[{j}] is {val} in the tables and {want.get((w, j), 0)} through the storages'
        elif w not in PWORDS and gp(w, j) != val:
            return f'{w}[{j}] is {val} and {gp(w, j)}'
    for (w, j), val in want.items():
        if ga(w, j) != val:
            return f'{w}[{j}] is {ga(w, j)} in the tables and {val} through the storages'
    for (w, j), val in gp.items():
        if w not in ('slot', 'cloex', 'resv') + PWORDS and ga(w, j) != val:
            return f'{w}[{j}] is {ga(w, j)} and {val}'
    for c in cpus:
        ns, j = c.l.get('ns', 0), c.l.get('j', 0)
        if ns == 0:
            continue
        full = ENV['zFull'](c) or ENV['cpyWin'](c)
        for k, w in enumerate(PWORDS):
            if full:
                xs = range(FDMAX)
            elif ENV['zLoop'](c):
                xs = list(range(j)) + ([j] if ENV[('zP1', 'zP2', 'zP3')[k]](c) else [])
            else:
                xs = ()
            for x in xs:
                if ga(w, ns * FDMAX + x) != gp(w, ns * FDMAX + x):
                    return f'{w} of storage {ns} at {x}: {ga(w, ns * FDMAX + x)} and {gp(w, ns * FDMAX + x)} (CPU {c.id} at {c.pc})'
    return None


# The events the theorems are about, by the instruction that makes one.
EVENTS = [('.store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX"', 'a table grown'),
          ('.assign "r" (.sym "ERR(ENOMEM)"', 'a growth with no storage: ENOMEM'),
          ('.xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0)', 'a table freed by its last put'),
          ('.xchg "_" (Ref.at "slive" (.var "os")) (.lit 0)', "a growth's old storage freed"),
          ('.xchg "_" (Ref.at "slive" (.var "sl")) (.lit 0)', "a freed table's storage freed"),
          ('.xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0)', 'a storage given back: no table for it'),
          ('.store (Ref.at "cap" (.var "nt")) (.sym "FD_MAX"', 'a grown table copied'),
          ('.store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL"', 'a small table made or copied'),
          ('.store (Ref.at "resv" ', 'a mark stored'),
          ('.assign "r" (.sym "ERR(EBUSY)"', 'dup2 onto a reserved slot'),
          ('.store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 16)) (.var "j"))) (.var "gf")',
           'a slot copied by a growth'),
          ('.xchg "tab" (Ref.scalar "box")', 'a share taken from the box'),
          ('.load "r" (Ref.at "cap" (.var "fdt"))', "a table's size read")]


def src_of(prog_text):
    return [re.sub(r',?\s*--.*$', '', line).strip() for line in prog_text]


def prog_lines(name):
    body = SRC[SRC.index(f'def {name}'):]
    body = body[body.index('[\n') + 2:body.index('\n    ]')]
    return src_of(body.split('\n'))


def parse(lines):
    prog = []
    for line in lines:
        toks = tokens(line)
        ins, i = [], 0
        while i < len(toks):
            item, i = sexpr(toks, i)
            ins.append(item)
        prog.append(ins)
    return prog


def run(steps, ncpu, seed, mutate=None, quiet=False):
    rng = random.Random(seed)
    text = prog_lines('progAL')
    prog = parse(text)
    phys = parse(prog_lines('progPL')) if 'def progPL' in SRC else None
    if mutate:
        prog = mutate(text, prog)
        phys = mutate(prog_lines('progPL'), phys) if phys is not None else None
    read_defs()
    loc = read_struct('LocOK') + read_struct('SLoc')
    glob = read_struct('GlobOK') + read_struct('SGlob')
    kinds = {}
    for pc, line in enumerate(text):
        for pat, name in EVENTS:
            if line.startswith(pat):
                kinds[pc] = name
    seen = {name: 0 for _, name in EVENTS}
    for first in range(0, steps, EPISODE):
        g, cpus = G(), [Cpu(i) for i in range(ncpu)]
        gp, cpup = G(), [Cpu(i) for i in range(ncpu)]
        stalled, until = None, 0
        err = check(g, cpus, loc, glob)
        if err:
            print(f'initial state: {err}')
            return 1
        for n in range(first, min(first + EPISODE, steps)):
            if stalled is None and rng.random() < 0.002:
                stalled, until = rng.randrange(ncpu), n + rng.randrange(100, 600)
                # more often a CPU that holds a slot reserved, so that
                # the others meet the mark
                holding = [c.id for c in cpus if ENV['heldR'](c)]
                if holding and rng.random() < 0.7:
                    stalled = rng.choice(holding)
            if stalled is not None and n >= until:
                stalled = None
            k = rng.randrange(ncpu)
            while k == stalled and ncpu > 1:
                k = rng.randrange(ncpu)
            c = cpus[k]
            pc = c.pc
            v = rng.randrange(40)
            if prog[pc][0] == '.choose':
                # steer: mostly a value inside the bound; descriptors
                # low and high alike, so tables fill and grow; storages
                # and tables now and then not to be had
                if rng.random() < 0.9:
                    v = rng.randrange(ev(prog[pc][2], c))
                if prog[pc][1] in ('fd', 'minfd', 'oldfd', 'newfd') and rng.random() < 0.6:
                    v = rng.randrange(FDSMALL + 2)
                if prog[pc][1] == 'op' and rng.random() < 0.6:
                    v = rng.choice((1, 1, 2, 2, 3, 3, 5, 5, 8, 8, 8, 11, 11, 13, 14, 14, 15))
                if prog[pc][1] == 'two' and rng.random() < 0.7:
                    v = 1
                if prog[pc][1] == 'oldfd' and rng.random() < 0.7:
                    # a descriptor that is open, if any
                    t = c.l.get('tab', 0)
                    full = [j for j in range(FDMAX) if g('slot', t * FDMAX + j)]
                    if full:
                        v = rng.choice(full)
                if prog[pc][1] == 'newfd' and rng.random() < 0.5:
                    # onto a slot another thread has reserved, if any
                    t = c.l.get('tab', 0)
                    marks = [j for j in range(FDMAX) if g('resv', t * FDMAX + j)]
                    if marks:
                        v = rng.choice(marks)
            if pc in kinds:
                seen[kinds[pc]] += 1
            # fd_size's answer at its release: the size the table has
            # (c26c), FD_SMALL or FD_MAX
            sz_err = None
            if pc >= 1 and text[pc - 1].startswith('.load "r" (Ref.at "cap" (.var "fdt"))'):
                t = c.l.get('fdt', 0)
                if c.l.get('r') != g('cap', t) or c.l.get('r') not in (FDSMALL, FDMAX):
                    sz_err = f'fd_size answers {c.l.get("r")}, the table {t} has {g("cap", t)}'
            step(prog, g, c, v)
            err = sz_err or check(g, cpus, loc, glob, only=c)
            if err is None and phys is not None:
                step(phys, gp, cpup[k], v)
                if cpup[k].pc != c.pc or cpup[k].l != c.l:
                    err = f'the two programs part: pc {c.pc} and {cpup[k].pc}'
                else:
                    err = view_err(g, gp, cpus)
                    err = err and 'view: ' + err
            if err:
                if not quiet:
                    print(f'step {n}: CPU {k} from pc {pc} ({text[pc]}): {err}')
                    print('  locals:', dict(sorted(c.l.items())))
                    print('  memory:', {k2: v2 for k2, v2 in sorted(g.items()) if v2})
                return 1
    if not quiet:
        for name, count in seen.items():
            print(f'  {count:8d}  {name}')
    bad = [name for name, count in seen.items() if count == 0]
    if bad and not mutate:
        print('no event of kind: ' + ', '.join(bad))
        return 1
    if not quiet:
        print(f'{steps} steps on {ncpu} CPUs, seed {seed}: the invariant held'
              + (', and the tables are the storages seen through them' if phys is not None else ''))
    return 0


EPISODE = 6000

# A check that never fails is no evidence (HACKING.md): the changes to
# the program a growth must not survive, each made to both programs,
# and what must catch it. `python3 files/fdg_sim.py --mutants` runs
# each for a budget of steps and fails if one survives.
NOP = ['.prim', 'nop']
MUTANTS = [
    ('the growth does not copy the marks', '.store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 16)) (.var "j"))) (.var "gv")', NOP),
    ('the growth does not copy the files', '.store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 16)) (.var "j"))) (.var "gf")', NOP),
    ('the growth does not copy the flags', '.store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 16)) (.var "j"))) (.var "ge")', NOP),
    ('the growth does not publish the storage', '.store (Ref.at "stor" (.var "fdt")) (.var "ns")', NOP),
    ('the growth does not store the size', '.store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 16)', NOP),
    ('the growth does not free the old storage', '.xchg "_" (Ref.at "slive" (.var "os")) (.lit 0)', NOP),
    ('the growth frees the new storage', '.xchg "_" (Ref.at "slive" (.var "os")) (.lit 0)',
     ['.xchg', '_', ['Ref.at', 'slive', ['.var', 'ns']], ['.lit', 0]]),
    ('a section keeps the old storage after a growth', '.load "sl" (Ref.at "stor" (.var "fdt"))', NOP, 'after-grow'),
    ('the allocator does not zero the marks', '.store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 16)) (.var "j"))) (.lit 0)', NOP),
    ('the allocator does not zero the files', '.store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 16)) (.var "j"))) (.lit 0)', NOP),
    ('a freed table keeps its storage', '.store (Ref.at "stor" (.var "fdt")) (.lit 0)', NOP),
    ("a freed table's storage is not freed", '.xchg "_" (Ref.at "slive" (.var "sl")) (.lit 0)', NOP),
    ('a table is made with no storage', '.store (Ref.at "stor" (.var "nt")) (.var "ns")', NOP),
    ('a copy of a grown table is made small', '.store (Ref.at "cap" (.var "nt")) (.sym "FD_MAX" 16)',
     ['.store', ['Ref.at', 'cap', ['.var', 'nt']], ['.sym', 'FD_SMALL', 4]]),
    ('the copy grows by the wrong count', '.br (.lt (.var "j") (.sym "FD_SMALL" 4))', 'short'),
    # fd_size's (c26c)
    ('fd_size answers the small size', '.load "r" (Ref.at "cap" (.var "fdt"))',
     ['.assign', 'r', ['.sym', 'FD_SMALL', 4]]),
    ('fd_size reads with no lock', '.cas "old" (Ref.at "owner" (.var "l"))',
     ['.assign', 'old', ['.sym', 'THREAD_NONE', 0]], 'size'),
]


def mutant(spec):
    name, pat, repl = spec[:3]
    where = spec[3] if len(spec) > 3 else None

    def apply(prog_text, prog):
        out, n = list(prog), 0
        for pc, line in enumerate(prog_text):
            if not line.startswith(pat):
                continue
            if where == 'after-grow' and not prog_text[pc + 1].startswith('.assign "n" (.sym "FD_MAX"'):
                continue
            if where == 'size' and not any(x.startswith('.load "r" (Ref.at "cap"') for x in prog_text[pc:pc + 8]):
                continue
            if repl == 'short':
                ins = list(prog[pc])
                ins[1] = ['.lt', ['.var', 'j'], ['.lit', FDSMALL - 1]]
                out[pc] = ins
            else:
                out[pc] = repl
            n += 1
        if n == 0:
            raise ValueError(f'mutant {name!r}: no instruction')
        return out
    return apply


def run_mutants(steps):
    alive = 0
    for spec in MUTANTS:
        f = mutant(spec)
        killed = None
        for seed in (1, 2, 3):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                r = run(steps, 3, seed, mutate=f)
            if r:
                killed = out.getvalue().split('\n')[0]
                killed = re.sub(r'^step (\d+): CPU \d+ from pc \d+ \(.*\): ', r'step \1: ', killed)[:90]
                break
        print(f'  {"KILLED" if killed else "SURVIVED":8} {spec[0]}' + (f': {killed}' if killed else ''))
        alive += killed is None
    print(f'{len(MUTANTS)} mutants, {alive} survived')
    return 1 if alive else 0


if __name__ == '__main__':
    a = sys.argv[1:]
    if a and a[0] == '--mutants':
        sys.exit(run_mutants(int(a[1]) if len(a) > 1 else 60000))
    sys.exit(run(int(a[0]) if a else 300000, int(a[1]) if len(a) > 1 else 3, int(a[2]) if len(a) > 2 else 1))
