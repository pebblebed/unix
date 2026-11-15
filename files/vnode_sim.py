# Copyright 2026 Pebblebed Management Company, LLC.
# Check files/vnode.lean's invariant on executions before proving it
# (HACKING.md, traps: "Check an invariant on executions"). Nothing
# is transliterated by hand: the program is the `progL` literal and
# the clauses are the role definitions, the held lists and the fields
# of LocOK and GlobOK, all read from the Lean text and translated; the
# clauses of `Inv` over the whole system (the two counts, the stakes'
# exclusion, the dead files and mounts) are written here beside their
# names. Random interleavings in which one CPU now and then stalls for
# hundreds of steps; the events the theorems are about (a file closed
# by its last put, a refused open, a mount made and one refused, a
# vnode released, the gets from a file's word and a mount's, a walk
# up through a mount and down into one, to its end and refused) are
# counted and a run with none of some kind fails. From the root:
#   python3 files/vnode_sim.py [steps] [cpus] [seed]
import random
import re
import sys

SRC = open('files/vnode.lean', encoding='utf-8').read()

TOK = re.compile(r'\s*(?:(\d+)|"([^"]*)"|(\+\+|[()\[\],→∨∧¬=≠≤<+*])|([A-Za-z_.][A-Za-z_0-9.\']*))')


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
    body = SRC[SRC.index('def progL'):]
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

    def imp(self):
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
        while self.peek()[0] == 'sym' and self.peek()[1] in ('+', '*', '++'):
            op = self.take()[1]
            a = f'({a} {"+" if op == "++" else op} {self.app()})'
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


ENV = {}


def read_defs():
    for name, val in re.findall(r'^def (N[VFM]) : Nat := (\d+)', SRC, flags=re.M):
        CONST[name] = int(val)
    CONST['FB'] = CONST['NF'] + 1
    CONST['MB'] = CONST['NM'] + 1
    text = strip_comments(SRC)
    pat = re.compile(r'^def (\w+) \(c : Cpu\)((?: \(\w+ : Nat\))*) : (?:Prop|List Nat) :=(.*?)(?=^\S)',
                     flags=re.M | re.S)
    for name, params, body in pat.findall(text):
        ps = re.findall(r'\((\w+) : Nat\)', params)
        code = f'lambda {", ".join(["c"] + ps)}: {translate(body)}'
        ENV[name] = eval(code, ENV)


def read_struct(name):
    text = strip_comments(SRC)
    body = text[text.index(f'structure {name} '):]
    body = body[body.index('where\n') + 6:]
    body = body[:re.search(r'^\S', body, flags=re.M).start()]
    fields = re.split(r'^  (\w+) : ', body, flags=re.M)[1:]
    out = []
    for fname, ftext in zip(fields[0::2], fields[1::2]):
        out.append((fname, eval(f'lambda g, c: {translate(ftext)}', ENV)))
    return out


# --- The clauses of Inv over the whole system ------------------------

def count_below(g, w, x, m):
    return sum(1 for j in range(m) if g(w, j) == x)


def check(g, cpus, loc, glob):
    for c in cpus:
        for name, f in loc:
            if not f(g, c):
                return f'LocOK.{name} of CPU {c.id} at pc {c.pc}'
        for name, f in glob:
            if not f(g, c):
                return f'GlobOK.{name} of CPU {c.id} at pc {c.pc}'
    NV, NF, NM, FB, MB = (CONST[k] for k in ('NV', 'NF', 'NM', 'FB', 'MB'))
    fstake, mfill, heldV, heldF = (ENV[k] for k in ('fstake', 'mfill', 'heldV', 'heldF'))
    for a in cpus:
        for b in cpus:
            if a is b:
                continue
            for t in range(NF + 1):
                if fstake(a, t) and fstake(b, t):
                    return f'fexcl: CPUs {a.id} and {b.id} on file {t}'
            if mfill(a) and mfill(b) and a.l.get('nm', 0) == b.l.get('nm', 0):
                return f'mexcl: CPUs {a.id} and {b.id}'
    for x in range(1, NV + 1):
        want = (g('ext', x) + count_below(g, 'fv', x, FB) + count_below(g, 'mroot', x, MB) +
                count_below(g, 'mcov', x, MB) + sum(heldV(c).count(x) for c in cpus))
        if g('vcnt', x) != want:
            return f'vcount: vnode {x} has {g("vcnt", x)}, the references are {want}'
    for f in range(1, NF + 1):
        want = g('fext', f) + sum(heldF(c).count(f) for c in cpus)
        if g('frefs', f) != want:
            return f'fcount: file {f} has {g("frefs", f)}, the references are {want}'
        if g('flive', f) == 0 and (g('frefs', f) != 0 or g('fv', f) != 0):
            return f'fdead: file {f}'
    for m in range(1, NM + 1):
        if g('mlive', m) == 0 and (g('mroot', m) != 0 or g('mcov', m) != 0):
            return f'mdead: mount {m}'
    return None


# The events the theorems are about, by the pc that makes them.
EVENTS = {87: 'refused open closed', 154: 'file closed by its last put', 210: 'mount made',
          205: 'mount refused', 43: 'vnode released', 151: "a closed file's vnode released",
          162: "get from a file's word", 217: "get from a mount's root", 227: "get from a mount's covered",
          27: 'reference taken back', 123: 'descriptor taken back', 91: 'open',
          334: 'walk up through a mount', 388: 'walk down into a mount', 355: 'lookup', 409: 'walk to its end',
          406: 'walk refused at its end', 321: 'step from a non-directory', 273: 'walk from the root',
          243: 'vfs_lookup from a start', 247: 'vfs_lookup from the working directory',
          258: 'vfs_lookup_root', 423: 'vfs_lookup with no context', 426: "a lookup's start put",
          438: "a lookup's result into the hand",
          449: 'vfs_path_of', 595: 'vfs_path_of with no context', 478: 'path up through a mount',
          499: "a path's step up", 536: "a path's step refused", 549: 'path with no name',
          563: 'path too long', 574: 'path one component up', 576: "a path's end"}


def run(steps, ncpu, seed, prog=None):
    rng = random.Random(seed)
    prog = prog or read_prog()
    read_defs()
    loc, glob = read_struct('LocOK'), read_struct('GlobOK')
    seen = {pc: 0 for pc in EVENTS}
    # Mounts are for good and the tables are small, so a run is many
    # short episodes, each from the initial state.
    for first in range(0, steps, EPISODE):
        g, cpus = G(), [Cpu(i) for i in range(ncpu)]
        stalled, until = None, 0
        err = check(g, cpus, loc, glob)
        if err:
            print(f'initial state: {err}')
            return 1
        for n in range(first, min(first + EPISODE, steps)):
            if stalled is None and rng.random() < 0.002:
                stalled, until = rng.randrange(ncpu), n + rng.randrange(100, 600)
            if stalled is not None and n >= until:
                stalled = None
            k = rng.randrange(ncpu)
            while k == stalled and ncpu > 1:
                k = rng.randrange(ncpu)
            c = cpus[k]
            pc = c.pc
            v = rng.randrange(16) if rng.random() < 0.9 else rng.randrange(40)
            if prog[pc][0] == '.choose':
                # steer: a value inside the bound, so the few files and
                # mounts are reused and every kind of component comes
                # up; and toward the drops and the walk, or every vnode
                # ends up kept elsewhere
                if prog[pc][1] != 'op' and rng.random() < 0.9:
                    v = rng.randrange(ev(prog[pc][2], c))
                if prog[pc][1] == 'op' and rng.random() < 0.5:
                    v = rng.choice((2, 3, 3, 7, 8, 8, 13, 13, 13, 14, 14))
            if pc in seen:
                seen[pc] += 1
            step(prog, g, c, v)
            err = check(g, cpus, loc, glob)
            if err:
                print(f'step {n}: CPU {k} from pc {pc} ({prog[pc]}): {err}')
                print('  locals:', dict(sorted(c.l.items())))
                print('  memory:', {k2: v2 for k2, v2 in sorted(g.items()) if v2})
                return 1
    bad = [name for pc, name in EVENTS.items() if seen[pc] == 0]
    for pc, name in EVENTS.items():
        print(f'  {seen[pc]:8d}  {name}')
    if bad:
        print('no event of kind: ' + ', '.join(bad))
        return 1
    print(f'{steps} steps on {ncpu} CPUs, seed {seed}: the invariant held')
    return 0


EPISODE = 4000

if __name__ == '__main__':
    a = sys.argv[1:]
    sys.exit(run(int(a[0]) if a else 400000, int(a[1]) if len(a) > 1 else 3, int(a[2]) if len(a) > 2 else 1))
