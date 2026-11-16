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
# up through a mount and down into one, to its end and refused, and
# what a walk does with a symbolic link: followed in the middle of a
# text and at its end, an absolute target and a relative one, a frame
# opened over another, a text read out and its link put, the
# forty-first link refused and the frames it left unwound, a step
# refused under an open frame, a result after a link accepted and
# refused where a slash asked for a directory) are counted and a run
# with none of some kind fails. The model does not see a path's text:
# a loop of links and a chain past the limit are one event here, the
# forty-first link. Checked beside the invariant, read the same way
# from files/vnode_path.lean (X17): the clauses of `PathOK` (where
# vfs_path_of's loop stops and what it answers, mount_make's root,
# the crossings' record), `mount_rooted` (a live record has a root
# or a CPU filling it) and `up_step` (after a reader's NULL each own
# step lowers `upRank`, and from one the CPU is out of the walk up).
# With no seed named, seeds 1 to 4 are run until
# every kind has happened. From the root:
#   python3 files/vnode_sim.py [steps] [cpus] [seed]
import random
import re
import sys

SRC = open('files/vnode.lean', encoding='utf-8').read()
# files/vnode_path.lean's clauses of the same program (PathOK, upRank)
SRC2 = open('files/vnode_path.lean', encoding='utf-8').read()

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


def stack_list(m):
    """files/vnode.lean's `stackList`: the frames' links, newest first."""
    out = []
    while m:
        out.append(m % SB)
        m //= SB
    return out


SB = 4
ENV = {'stackList': stack_list}


def read_defs():
    for name, val in re.findall(r'^def (N[VFM]) : Nat := (\d+)', SRC, flags=re.M):
        CONST[name] = int(val)
    CONST['FB'] = CONST['NF'] + 1
    CONST['MB'] = CONST['NM'] + 1
    text = strip_comments(SRC) + strip_comments(SRC2)
    pat = re.compile(r'^def (\w+) \(c : Cpu\)((?: \(\w+ : Nat\))*) : (?:Prop|List Nat|Nat) :=(.*?)(?=^\S)',
                     flags=re.M | re.S)
    for name, params, body in pat.findall(text):
        ps = re.findall(r'\((\w+) : Nat\)', params)
        code = f'lambda {", ".join(["c"] + ps)}: {translate(body)}'
        ENV[name] = eval(code, ENV)


def read_struct(name, src=None):
    text = strip_comments(src or SRC)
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


def check(g, cpus, loc, glob, path=()):
    for c in cpus:
        for name, f in loc:
            if not f(g, c):
                return f'LocOK.{name} of CPU {c.id} at pc {c.pc}'
        for name, f in path:
            if not f(g, c):
                return f'PathOK.{name} of CPU {c.id} at pc {c.pc}'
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
        # vnode_path.lean, mount_rooted: a live record has a root or
        # a CPU is filling it
        if (path and g('mlive', m) != 0 and g('mroot', m) == 0 and
                not any(mfill(c) and c.l.get('nm', 0) == m for c in cpus)):
            return f'mount_rooted: mount {m} is live with no root and no CPU filling it'
    return None


# vnode_path.lean, up_step: where the walk up has a reader's NULL the
# CPU's own step lowers `upRank` by one, and from one it is out of the
# loop (the walk's copy and vfs_path_of's).
UP_EXIT = (387, 596)


def check_up(c, before):
    if before == 0:
        return None
    after = ENV['upRank'](c)
    if after != before - 1:
        return f'up_step: upRank {before} to {after} of CPU {c.id} at pc {c.pc}'
    if before == 1 and c.pc not in UP_EXIT:
        return f'up_step: not out of the walk up, CPU {c.id} at pc {c.pc}'
    return None


# The events the theorems are about, by the pc that makes them.
EVENTS = {87: 'refused open closed', 154: 'file closed by its last put', 210: 'mount made',
          205: 'mount refused', 43: 'vnode released', 151: "a closed file's vnode released",
          162: "get from a file's word", 217: "get from a mount's root", 227: "get from a mount's covered",
          27: 'reference taken back', 123: 'descriptor taken back', 91: 'open',
          369: 'walk up through a mount', 423: 'walk down into a mount', 390: 'lookup', 304: 'walk to its end',
          300: 'walk refused at its end', 356: 'step from a non-directory', 275: 'walk from the root',
          243: 'vfs_lookup from a start', 247: 'vfs_lookup from the working directory',
          258: 'vfs_lookup_root', 523: 'vfs_lookup with no context', 526: "a lookup's start put",
          538: "a lookup's result into the hand",
          549: 'vfs_path_of', 695: 'vfs_path_of with no context', 578: 'path up through a mount',
          599: "a path's step up", 636: "a path's step refused", 649: 'path with no name',
          663: 'path too long', 674: 'path one component up', 676: "a path's end",
          344: "the walk's own reference kept across a step",
          460: 'the forty-first link refused', 477: 'a link with an absolute target',
          314: "a link released by the put at its text's end", 510: 'a link released by the unwinding after an error'}

# The same of a pc and the CPU's locals there (the model's `wk` is
# what path_component answered: 3 the last component, 4 a step).
EVENTS2 = [
    (465, lambda c: c.l.get('wk', 0) == 4, 'a link followed in the middle of a text'),
    (465, lambda c: c.l.get('wk', 0) == 3, 'a link followed at the end of a text'),
    (465, lambda c: c.l.get('stk', 0) != 0, 'a frame opened over another'),
    (465, lambda c: len(stack_list(c.l.get('stk', 0))) >= 39, 'forty frames open'),
    (480, lambda c: c.l.get('wk', 0) == 0, 'a link with a relative target'),
    (307, lambda c: True, "a text read out and its link put"),
    (503, lambda c: True, 'a frame left by an error and its link put'),
    (427, lambda c: c.l.get('stk', 0) != 0, 'a step refused under an open frame (a dangling target)'),
    (304, lambda c: c.l.get('nl', 0) != 0, 'a result after a link'),
    (291, lambda c: c.l.get('nl', 0) != 0, 'a result after a link refused as no directory'),
    (501, lambda c: c.l.get('r', 0) == 0, 'a walk returned with its result'),
    (501, lambda c: c.l.get('r', 0) != 0, 'a walk returned with an error'),
]


def run(steps, ncpu, seed, prog=None):
    rng = random.Random(seed)
    prog = prog or read_prog()
    read_defs()
    loc, glob = read_struct('LocOK'), read_struct('GlobOK')
    path = read_struct('PathOK', SRC2)
    MISSING[:] = []
    seen = {pc: 0 for pc in EVENTS}
    seen2 = [0] * len(EVENTS2)
    # Mounts are for good and the tables are small, so a run is many
    # short episodes, each from the initial state.
    for first in range(0, steps, EPISODE):
        g, cpus = G(), [Cpu(i) for i in range(ncpu)]
        # one episode in eight walks deep: links one after another to
        # the limit and past it, every frame left open (1) or some
        # texts read out on the way (2)
        deep = {7: 1, 15: 2}.get((first // EPISODE) % 16, 0)
        stalled, until = None, 0
        err = check(g, cpus, loc, glob, path)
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
            if deep and rng.random() < 0.6:
                # forty-one links are some fifteen hundred steps of
                # one CPU: give the first most of a deep episode
                k = 0
            c = cpus[k]
            pc = c.pc
            v = rng.randrange(16) if rng.random() < 0.9 else rng.randrange(40)
            if prog[pc][0] == '.choose' and prog[pc][1] in ('lnk', 'sq') and rng.random() < 0.9:
                # the pop's answer is the environment's, taken until it
                # is the newest frame: mostly give it at once
                stk = c.l.get('stk', 0)
                v = stk % SB if prog[pc][1] == 'lnk' else stk // SB
            elif prog[pc][0] == '.choose' and deep and pc in DEEP and rng.random() < 0.995:
                v = rng.choice(DEEP[pc][deep - 1])
            elif prog[pc][0] == '.choose':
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
            for i, (epc, when, _) in enumerate(EVENTS2):
                if pc == epc and when(c):
                    seen2[i] += 1
            rank = ENV['upRank'](c)
            step(prog, g, c, v)
            err = check(g, cpus, loc, glob, path) or check_up(c, rank)
            if err:
                print(f'step {n}: CPU {k} from pc {pc} ({prog[pc]}): {err}')
                print('  locals:', dict(sorted(c.l.items())))
                print('  memory:', {k2: v2 for k2, v2 in sorted(g.items()) if v2})
                return 1
    bad = [name for pc, name in EVENTS.items() if seen[pc] == 0]
    bad += [name for i, (_, _, name) in enumerate(EVENTS2) if seen2[i] == 0]
    for pc, name in EVENTS.items():
        print(f'  {seen[pc]:8d}  {name}')
    for i, (_, _, name) in enumerate(EVENTS2):
        print(f'  {seen2[i]:8d}  {name}')
    MISSING[:] = bad
    if bad:
        print('no event of kind: ' + ', '.join(bad))
        return 1
    print(f'{steps} steps on {ncpu} CPUs, seed {seed}: the invariant held')
    return 0


EPISODE = 4000
# A deep episode's answers, by the pc of the choice, for its two
# kinds: lookups by vfs_lookup with a context, and in them steps down
# that find a vnode which is a link to follow, its target relative or
# absolute.
DEEP = {1: ((13,), (13,)), 234: ((0,), (0,)), 236: ((1, 2, 3), (1, 2, 3)),
        264: ((0, 1), (0, 1)), 279: ((4, 4, 3), (4, 4, 4, 3, 3, 0)), 345: ((3,), (3,)),
        388: ((1, 2, 3), (1, 2, 3)), 406: ((0,), (0,)), 438: ((1,), (1,)), 466: ((0, 0, 1), (0, 0, 1))}

MISSING = []

if __name__ == '__main__':
    a = sys.argv[1:]
    steps, ncpu = int(a[0]) if a else 400000, int(a[1]) if len(a) > 1 else 3
    if len(a) > 2:
        sys.exit(run(steps, ncpu, int(a[2])))
    # With no seed named the check of the events spans seeds, the next
    # run only while a kind is missing: the rarest (a path up through
    # a mount) comes a few times a seed or not at all, and a run that
    # misses one says nothing of the invariant (HACKING.md, traps).
    missing = None
    for seed in (1, 2, 3, 4):
        if run(steps, ncpu, seed) != 0 and not MISSING:
            sys.exit(1)
        missing = set(MISSING) if missing is None else missing & set(MISSING)
        if not missing:
            print(f'every kind of event in seeds 1 to {seed}')
            sys.exit(0)
    print('in no seed, an event of kind: ' + ', '.join(sorted(missing)))
    sys.exit(1)
