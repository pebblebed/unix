# Copyright 2026 Pebblebed Management Company, LLC.
# Check files/vcount.lean's joined invariant on executions before
# proving it (HACKING.md, traps: "Check an invariant on executions").
# The joined program is files/vnode.lean's round and
# files/fscontext.lean's round side by side, a CPU choosing one each
# time round, the vnode in its hand passing between them. The
# invariant is the two modules' own, each of its view of the joined
# state (`view_v`, `view_f`: a CPU inside the other module's round is
# seen parked at the loop's top, and the other module's references
# are counted where the view keeps references it does not look at),
# and the theorem is the count read off them: a vnode's count is the
# filesystems' own references, the contexts' words, the files' words
# and the mounts' words naming it, and what the CPUs hold.
#
# Nothing is transliterated by hand: both programs are the literals
# in the Lean text (the joined one is laid out here as vcount.lean
# lays it out, and compared with its `progL` when that file is
# there), and the clauses are the modules' own, read and translated by
# files/vnode_sim.py's reader. Events are counted and a run with none
# of some kind fails. From the root:
#   python3 files/vcount_sim.py [steps] [cpus] [seed]
import random
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, 'files')
import vnode_sim as vs  # noqa: E402

V_SRC = open('files/vnode.lean', encoding='utf-8').read()
F_SRC = open('files/fscontext.lean', encoding='utf-8').read()


def read_prog(src, name):
    body = src[src.index(f'def {name}'):]
    body = body[body.index('[\n') + 2:body.index('\n    ]')]
    prog = []
    for line in body.split('\n'):
        line = re.sub(r',?\s*--.*$', '', line)
        toks = vs.tokens(line)
        ins, i = [], 0
        while i < len(toks):
            item, i = vs.sexpr(toks, i)
            ins.append(item)
        prog.append(ins)
    return prog


def forall_two(text):
    """`∀ j, j < 2 → P j` as the conjunction of its two instances."""
    def inst(m):
        body = m.group(1)
        return ' ∧ '.join('(' + re.sub(r'\bj\b', str(j), body) + ')' for j in (0, 1))
    return re.sub(r'∀ j, j < 2 →([^\n]*(?:\n    [^\n]*)*)', inst, text)


class Module:
    """One module's clauses: constants, roles, held lists, LocOK, GlobOK."""
    def __init__(self, src, consts):
        self.src = forall_two(vs.strip_comments(src))
        self.env = {'stackList': vs.stack_list}
        vs.CONST.clear()
        vs.CONST.update(consts)
        pat = re.compile(r'^def (\w+) \(c : Cpu\)((?: \(\w+ : Nat\))*) : (?:Prop|List Nat) :=(.*?)(?=^\S)',
                         flags=re.M | re.S)
        for name, params, body in pat.findall(self.src):
            ps = re.findall(r'\((\w+) : Nat\)', params)
            self.env[name] = eval(f'lambda {", ".join(["c"] + ps)}: {vs.translate(body)}', self.env)
        self.loc = self.struct('LocOK')
        self.glob = self.struct('GlobOK')

    def struct(self, name):
        body = self.src[self.src.index(f'structure {name} '):]
        body = body[body.index('where\n') + 6:]
        body = body[:re.search(r'^\S', body, flags=re.M).start()]
        fields = re.split(r'^  (\w+) : ', body, flags=re.M)[1:]
        return [(f, eval(f'lambda g, c: {vs.translate(t)}', self.env))
                for f, t in zip(fields[0::2], fields[1::2])]

    def per_cpu(self, g, cpus, who):
        for c in cpus:
            for name, f in self.loc:
                if not f(g, c):
                    return f'{who} LocOK.{name} of CPU {c.id} at pc {c.pc}'
            for name, f in self.glob:
                if not f(g, c):
                    return f'{who} GlobOK.{name} of CPU {c.id} at pc {c.pc}'
        return None


# --- The joined program, as vcount.lean lays it out ----------------------

V_BASE, F_BASE = 5, 700       # a pc of vnode's round, of the contexts' round, plus this
V_LO, V_HI = 6, 702           # vnode's pcs 1..697
F_LO, F_HI = 703, 906         # the contexts' pcs 3..206
TOP = 907                     # the loop's jump back
GLUE = (2, 3, 4, 5, TOP)


def shift(ins, d):
    if ins[0] == '.br':
        return [ins[0], ins[1], ins[2] + d]
    if ins[0] == '.jmp':
        return [ins[0], ins[1] + d]
    return ins


def joined(vprog, fprog):
    prog = [fprog[0], fprog[1],
            ['.br', '.tt', TOP + 1],
            ['.assign', 'f', ['.lit', 0]],
            ['.choose', 'side', ['.lit', 2]],
            ['.br', ['.eq', ['.var', 'side'], ['.lit', 0]], F_LO]]
    prog += [shift(i, V_BASE) for i in vprog[1:697]]
    prog += [['.jmp', TOP]]
    prog += [shift(i, F_BASE) for i in fprog[3:207]]
    prog += [['.jmp', 2]]
    assert len(prog) == TOP + 1
    return prog


def step(prog, g, c, v):
    """vnode_sim's step, and the plain store the contexts make."""
    ins = prog[c.pc]
    if ins[0] == '.store':
        g[vs.ref(ins[1], c)] = vs.ev(ins[2], c)
        c.pc += 1
    else:
        vs.step(prog, g, c, v)


class View:
    def __init__(self, pc, ident, l):
        self.pc, self.id, self.l = pc, ident, l


def in_f(c):
    return c.pc <= 1 or F_LO <= c.pc <= F_HI


def view_v(c):
    if V_LO <= c.pc <= V_HI:
        return View(c.pc - V_BASE, c.id, c.l)
    keep = ('hf', 'nf', 'nm', 'm') if in_f(c) else ('hv', 'hf', 'nf', 'nm', 'm')
    return View(0, c.id, {x: c.l.get(x, 0) for x in keep})


def view_f(c):
    if c.pc <= 1:
        return View(c.pc, c.id, c.l)
    if F_LO <= c.pc <= F_HI:
        return View(c.pc - F_BASE, c.id, c.l)
    return View(2, c.id, {x: c.l.get(x, 0) for x in ('tab', 'pt', 'pv', 'nt', 'fc', 'src')})


class Over:
    """Memory with one word's values replaced."""
    def __init__(self, g, word, f):
        self.g, self.word, self.f = g, word, f

    def __call__(self, w, i):
        return self.f(i) if w == self.word else self.g(w, i)


def check(g, cpus, V, F):
    NV, NF, NM, NC = 3, 3, 2, 3
    FB, MB, SB = NF + 1, NM + 1, (NC + 1) * 2
    vv, fv = [view_v(c) for c in cpus], [view_f(c) for c in cpus]
    for c in cpus:
        if c.pc in (4, 5) and c.l.get('f', 0) != 0:
            return f'glue: f is {c.l["f"]} at pc {c.pc}'

    def fside(x):
        return vs.count_below(g, 'slot', x, SB) + sum(F.env['heldV'](c).count(x) for c in fv)

    gv = Over(g, 'ext', lambda i: g('ext', i) + fside(i))
    gf = Over(g, 'vcnt', fside)
    err = V.per_cpu(gv, vv, 'vnode') or F.per_cpu(gf, fv, 'fscontext')
    if err:
        return err
    # vnode.lean's Inv over the whole system, of its view
    fstake, mfill, heldV, heldF = (V.env[k] for k in ('fstake', 'mfill', 'heldV', 'heldF'))
    for a in vv:
        for b in vv:
            if a is b:
                continue
            for t in range(NF + 1):
                if fstake(a, t) and fstake(b, t):
                    return f'fexcl: CPUs {a.id} and {b.id} on file {t}'
            if mfill(a) and mfill(b) and a.l.get('nm', 0) == b.l.get('nm', 0):
                return f'mexcl: CPUs {a.id} and {b.id}'
    for x in range(1, NV + 1):
        # the joined count: this is vnode.lean's vcount of its view
        want = (g('ext', x) + vs.count_below(g, 'slot', x, SB) + vs.count_below(g, 'fv', x, FB) +
                vs.count_below(g, 'mroot', x, MB) + vs.count_below(g, 'mcov', x, MB) +
                sum(heldV(c).count(x) for c in vv) + sum(F.env['heldV'](c).count(x) for c in fv))
        if g('vcnt', x) != want:
            return f'vcount: vnode {x} has {g("vcnt", x)}, the references are {want}'
    for f in range(1, NF + 1):
        want = g('fext', f) + sum(heldF(c).count(f) for c in vv)
        if g('frefs', f) != want:
            return f'fcount: file {f} has {g("frefs", f)}, the references are {want}'
        if g('flive', f) == 0 and (g('frefs', f) != 0 or g('fv', f) != 0):
            return f'fdead: file {f}'
    for m in range(1, NM + 1):
        if g('mlive', m) == 0 and (g('mroot', m) != 0 or g('mcov', m) != 0):
            return f'mdead: mount {m}'
    # fscontext.lean's Inv over the whole system, of its view
    stake, heldC, fill = F.env['stake'], F.env['heldC'], F.env['fillStake']
    for i, c in enumerate(fv):
        if c.id != i:
            return 'ids'
    for a in fv:
        for b in fv:
            if a is not b:
                for t in range(SB):
                    if stake(a, t) and stake(b, t):
                        return f'excl: CPUs {a.id} and {b.id} on context {t}'
    if g('box', 0) > NC:
        return 'boxB'
    for t in range(1, NC + 1):
        want = (1 if g('box', 0) == t else 0) + sum(heldC(c).count(t) for c in fv)
        if g('refs', t) != want:
            return f'ccount: context {t} has {g("refs", t)}, the shares are {want}'
        if g('clive', t) > 1:
            return 'clive1'
        if g('clive', t) == 0 and (g('refs', t) != 0 or g('slot', t * 2) != 0 or g('slot', t * 2 + 1) != 0):
            return f'dead: context {t}'
        if g('clive', t) == 1 and not (any(fill(c, t) for c in fv) or
                                         (g('slot', t * 2) != 0 and g('slot', t * 2 + 1) != 0)):
            return f'nz: context {t}'
    return None


# The events the joined theorem is about, by the joined pc that makes them.
EVENTS = {
    F_BASE + 23: 'context made from the hand', F_BASE + 57: 'context copied',
    F_BASE + 112: 'cwd into the hand', F_BASE + 130: 'root into the hand',
    F_BASE + 155: 'cwd set from the hand', F_BASE + 189: 'context closed by its last put',
    F_BASE + 205: "context umask exchanged",
    V_BASE + 43: 'vnode released by vnode.c', V_BASE + 91: 'open', V_BASE + 210: 'mount made',
    V_BASE + 304: 'walk to its end', V_BASE + 27: "a filesystem's own reference taken back",
    V_BASE + 674: 'a path one component up', V_BASE + 465: 'a link followed',
    V_BASE + 307: "a link put at its text's end",
}


def run(steps, ncpu, seed):
    rng = random.Random(seed)
    vprog, fprog = read_prog(V_SRC, 'progL'), read_prog(F_SRC, 'progAL')
    prog = joined(vprog, fprog)
    try:
        lean = read_prog(open('files/vcount.lean', encoding='utf-8').read(), 'progL')
        if lean != prog:
            bad = [i for i, (a, b) in enumerate(zip(lean, prog)) if a != b][:5]
            print(f'vcount.lean lays the program out differently: pcs {bad}, lengths {len(lean)} {len(prog)}')
            return 1
    except (FileNotFoundError, ValueError):
        print('(files/vcount.lean has no progL yet: the layout is this script\'s)')
    V = Module(V_SRC, {'NV': 3, 'NF': 3, 'NM': 2, 'FB': 4, 'MB': 3})
    F = Module(F_SRC, {'NC': 3, 'NV': 3, 'SB': 8})
    seen = {pc: 0 for pc in EVENTS}
    crossed = {'file word and context word': 0, 'mount word and context word': 0,
               'last reference dropped by the contexts': 0, 'make refused, count not zero': 0}
    for first in range(0, steps, vs.EPISODE):
        g, cpus = vs.G(), [vs.Cpu(i) for i in range(ncpu)]
        stalled, until = None, 0
        err = check(g, cpus, V, F)
        if err:
            print(f'initial state: {err}')
            return 1
        for n in range(first, min(first + vs.EPISODE, steps)):
            if stalled is None and rng.random() < 0.002:
                stalled, until = rng.randrange(ncpu), n + rng.randrange(100, 600)
            if stalled is not None and n >= until:
                stalled = None
            k = rng.randrange(ncpu)
            while k == stalled and ncpu > 1:
                k = rng.randrange(ncpu)
            c = cpus[k]
            pc = c.pc
            ins = prog[pc]
            v = rng.randrange(15) if rng.random() < 0.9 else rng.randrange(40)
            if ins[0] == '.choose' and ins[1] in ('lnk', 'sq') and rng.random() < 0.9:
                # a pop's answer, as files/vnode_sim.py gives it
                stk = c.l.get('stk', 0)
                v = stk % vs.SB if ins[1] == 'lnk' else stk // vs.SB
            elif ins[0] == '.choose':
                if ins[1] != 'op' and rng.random() < 0.9:
                    v = rng.randrange(vs.ev(ins[2], c))
                if ins[1] == 'op' and pc < F_LO and rng.random() < 0.5:
                    v = rng.choice((2, 3, 3, 7, 8, 8, 13, 13, 13))
                if ins[1] == 'op' and pc >= F_LO and rng.random() < 0.3:
                    v = rng.choice((0, 4, 8, 9, 9))
            if pc in seen:
                seen[pc] += 1
            if pc == F_BASE + 91 and g('vcnt', c.l.get('mv', 0)) != 0:
                crossed['make refused, count not zero'] += 1
            before = {x: g('vcnt', x) for x in (1, 2, 3)}
            step(prog, g, c, v)
            if pc >= F_LO and pc <= F_HI:
                for x in (1, 2, 3):
                    if before[x] == 1 and g('vcnt', x) == 0:
                        crossed['last reference dropped by the contexts'] += 1
            for x in (1, 2, 3):
                slot = any(g('slot', j) == x for j in range(8))
                if slot and any(g('fv', j) == x for j in range(4)):
                    crossed['file word and context word'] += 1
                if slot and any(g('mroot', j) == x or g('mcov', j) == x for j in range(3)):
                    crossed['mount word and context word'] += 1
            err = check(g, cpus, V, F)
            if err:
                print(f'step {n}: CPU {k} from pc {pc} ({ins}): {err}')
                print('  locals:', dict(sorted(c.l.items())))
                print('  memory:', {k2: v2 for k2, v2 in sorted(g.items()) if v2})
                return 1
    bad = [name for pc, name in EVENTS.items() if seen[pc] == 0] + [k for k, v in crossed.items() if v == 0]
    for pc, name in EVENTS.items():
        print(f'  {seen[pc]:8d}  {name}')
    for name, cnt in crossed.items():
        print(f'  {cnt:8d}  {name}')
    if bad:
        print('no event of kind: ' + ', '.join(bad))
        return 1
    print(f'{steps} steps on {ncpu} CPUs, seed {seed}: the joined invariant held')
    return 0


if __name__ == '__main__':
    a = sys.argv[1:]
    sys.exit(run(int(a[0]) if a else 400000, int(a[1]) if len(a) > 1 else 3, int(a[2]) if len(a) > 2 else 1))
