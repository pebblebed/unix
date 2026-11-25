# Copyright 2026 Pebblebed Management Company, LLC.
# A per-pc invariant's Lean text read as data (model/Clause.lean;
# HACKING.md, "Slow step theorems": the clauses carried). The step
# theorems' generators (files/fdg_regen.py and the like) use it to
#   - parse the roles, the clauses of the per-CPU structures and the
#     lists of what a CPU holds out of the module that states them,
#     in the fragment they are written in: ranges of the pc,
#     comparisons of locals and shared words, roles that are
#     conjunctions and disjunctions of both;
#   - print them as model/Clause.lean's `Fm`, `Cl` and `HE`, for the
#     module's *_data.lean, where Lean proves each is the definition
#     it was read from;
#   - compute what the kernel will compute (`Fm.may`, `Fm.must`,
#     `Fm.imp`): which clauses are in force at a pc, and which a step
#     cannot change, so that a window names only the others.
# Nothing here is trusted: a clause misread fails its `rfl` in the
# data module, a check miscomputed fails its `decide` in the window.
import re

TOK = re.compile(r'\s*(?:(--[^\n]*)|(/--.*?-/)|(\d+)|("[^"]*")|([A-Za-z_][A-Za-z_0-9.\']*)|(\+\+|[()\[\],∧∨→¬≠≤<=+*\-^∀↔]))', re.S)

def tokens(text):
    out, i = [], 0
    text = text.rstrip()
    while i < len(text):
        m = TOK.match(text, i)
        if not m: raise SyntaxError('token at: ' + text[i:i + 40])
        i = m.end()
        if m.group(1) or m.group(2): continue
        if m.group(3): out.append(('num', int(m.group(3))))
        elif m.group(4): out.append(('str', m.group(4)[1:-1]))
        elif m.group(5): out.append(('id', m.group(5)))
        else: out.append(('sym', m.group(6)))
    return out

class P:
    """Parser of the fragment. `roles` maps a role's name to its arity
    beyond the CPU."""
    def __init__(self, toks, roles, cv='c'):
        self.t, self.i, self.roles, self.cv = toks, 0, roles, cv
    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ('eof', None)
    def eat(self, kind=None, val=None):
        tk = self.peek()
        if (kind and tk[0] != kind) or (val is not None and tk[1] != val):
            raise SyntaxError(f'expected {kind} {val}, got {tk} at {self.t[max(0,self.i-6):self.i+6]}')
        self.i += 1
        return tk
    def at(self, val): return self.peek() == ('sym', val)
    # propositions
    def prop(self):
        a = self.por()
        if self.at('→'):
            self.eat(); return ('imp', a, self.prop())
        return a
    def por(self):
        a = self.pand()
        if self.at('∨'):
            self.eat(); return ('or', a, self.por())
        return a
    def pand(self):
        a = self.pneg()
        if self.at('∧'):
            self.eat(); return ('and', a, self.pand())
        return a
    def pneg(self):
        if self.at('¬'):
            self.eat(); return ('not', self.pneg())
        return self.patom()
    def patom(self):
        tk = self.peek()
        if tk == ('sym', '∀'):
            self.eat(); vs = []
            while self.peek()[0] == 'id': vs.append(self.eat()[1])
            self.eat('sym', ',')
            return ('forall', vs, self.prop())
        if tk == ('id', 'True'):
            self.eat(); return ('true',)
        if tk[0] == 'id' and tk[1] in self.roles:
            self.eat(); self.eat('id', self.cv)
            args = [self.tatom() for _ in range(self.roles[tk[1]])]
            return ('role', tk[1], args)
        if tk == ('sym', '('):
            # a parenthesised proposition, or a term that starts with one
            save = self.i
            self.eat()
            try:
                a = self.prop()
                self.eat('sym', ')')
                if self.peek() in [('sym', s) for s in '=≠≤<+*-^']: raise SyntaxError('term')
                return ('par', a)
            except SyntaxError:
                self.i = save
        a = self.term()
        op = self.eat('sym')[1]
        if op not in '=≠≤<': raise SyntaxError('comparison, got ' + op)
        return ('cmp', op, a, self.term())
    # terms
    def term(self):
        a = self.tmul()
        while self.peek() in (('sym', '+'), ('sym', '-')):
            op = self.eat()[1]; a = ('bin', op, a, self.tmul())
        return a
    def tmul(self):
        a = self.tpow()
        while self.at('*'):
            self.eat(); a = ('bin', '*', a, self.tpow())
        return a
    def tpow(self):
        a = self.tapp()
        if self.at('^'):
            self.eat(); return ('bin', '^', a, self.tpow())
        return a
    def tapp(self):
        tk = self.peek()
        if tk == ('id', self.cv + '.l'):
            self.eat(); return ('loc', self.eat('str')[1])
        if tk == ('id', 'g') or (tk[0] == 'id' and tk[1].endswith('.g')):
            self.eat(); w = self.eat('str')[1]; return ('g', tk[1], w, self.tatom())
        return self.tatom()
    def tatom(self):
        tk = self.eat()
        if tk[0] == 'num': return ('num', tk[1])
        if tk == ('id', self.cv + '.pc'): return ('pc',)
        if tk == ('id', self.cv + '.id'): return ('cid',)
        if tk == ('id', self.cv + '.l'): return ('loc', self.eat('str')[1])
        if tk[0] == 'id': return ('var', tk[1])
        if tk == ('sym', '('):
            a = self.term(); self.eat('sym', ')'); return ('tpar', a)
        raise SyntaxError(f'term at {tk}')

def parse_prop(text, roles, cv='c'):
    p = P(tokens(text), roles, cv)
    a = p.prop()
    if p.peek()[0] != 'eof': raise SyntaxError(f'trailing {p.t[p.i:p.i+8]} in {text[:60]}')
    return a

# printing, with the CPU's pc as `pc` and the CPU as `cv`
def pt(t, pc, cv):
    k = t[0]
    if k == 'num': return str(t[1])
    if k == 'pc': return pc
    if k == 'cid': return cv + '.id'
    if k == 'loc': return f'{cv}.l "{t[1]}"'
    if k == 'var': return t[1]
    if k == 'g': return f'{t[1]} "{t[2]}" {pt(t[3], pc, cv)}'
    if k == 'tpar': return '(' + pt(t[1], pc, cv) + ')'
    if k == 'bin': return f'{pt(t[2], pc, cv)} {t[1]} {pt(t[3], pc, cv)}'
    raise ValueError(t)

def pp(a, pc='c.pc', cv='c'):
    k = a[0]
    if k in ('and', 'or', 'imp'):
        s = {'and': '∧', 'or': '∨', 'imp': '→'}[k]
        return f'{pp(a[1], pc, cv)} {s} {pp(a[2], pc, cv)}'
    if k == 'not': return '¬ ' + pp(a[1], pc, cv)
    if k == 'par': return '(' + pp(a[1], pc, cv) + ')'
    if k == 'forall': return f'∀ {" ".join(a[1])}, {pp(a[2], pc, cv)}'
    if k == 'role': return ' '.join([a[1], cv] + [pt(x, pc, cv) for x in a[2]])
    if k == 'cmp': return f'{pt(a[2], pc, cv)} {a[1]} {pt(a[3], pc, cv)}'
    if k == 'true': return 'True'
    raise ValueError(a)

def tuses(t, what):
    """Does the term mention the pc / a local / the store?"""
    k = t[0]
    if k == 'pc': return what == 'pc'
    if k == 'loc': return what == 'loc'
    if k == 'g': return what == 'g' or tuses(t[3], what)
    if k == 'tpar': return tuses(t[1], what)
    if k == 'bin': return tuses(t[2], what) or tuses(t[3], what)
    return False

def tlocals(t, acc):
    k = t[0]
    if k == 'loc': acc.add(t[1])
    elif k == 'g': tlocals(t[3], acc)
    elif k == 'tpar': tlocals(t[1], acc)
    elif k == 'bin': tlocals(t[2], acc); tlocals(t[3], acc)
    return acc

def uses(a, what, roledefs):
    k = a[0]
    if k in ('and', 'or', 'imp'): return uses(a[1], what, roledefs) or uses(a[2], what, roledefs)
    if k in ('not', 'par'): return uses(a[1], what, roledefs)
    if k == 'forall': return uses(a[2], what, roledefs)
    if k == 'role': return True if what in ('pc', 'loc') else False
    if k == 'cmp': return tuses(a[2], what) or tuses(a[3], what)
    if k == 'true': return what == 'pc'
    raise ValueError(a)

def locals_of(a, acc=None):
    acc = set() if acc is None else acc
    k = a[0]
    if k in ('and', 'or', 'imp'): locals_of(a[1], acc); locals_of(a[2], acc)
    elif k in ('not', 'par'): locals_of(a[1], acc)
    elif k == 'forall': locals_of(a[2], acc)
    elif k == 'cmp': tlocals(a[2], acc); tlocals(a[3], acc)
    elif k == 'role': raise ValueError('role in a leaf: ' + a[1])
    return acc

# evaluation of a pure-pc proposition at a numeral
def tev(t, p, env):
    k = t[0]
    if k == 'num': return t[1]
    if k == 'pc': return p
    if k == 'tpar': return tev(t[1], p, env)
    if k == 'var': return env[t[1]]
    if k == 'bin':
        a, b = tev(t[2], p, env), tev(t[3], p, env)
        return {'+': a + b, '*': a * b, '-': max(a - b, 0), '^': a ** b}[t[1]]
    raise ValueError(t)

def ev(a, p, env):
    k = a[0]
    if k == 'and': return ev(a[1], p, env) and ev(a[2], p, env)
    if k == 'or': return ev(a[1], p, env) or ev(a[2], p, env)
    if k == 'imp': return (not ev(a[1], p, env)) or ev(a[2], p, env)
    if k == 'not': return not ev(a[1], p, env)
    if k == 'par': return ev(a[1], p, env)
    if k == 'true': return True
    if k == 'cmp':
        x, y = tev(a[2], p, env), tev(a[3], p, env)
        return {'=': x == y, '≠': x != y, '≤': x <= y, '<': x < y}[a[1]]
    raise ValueError(a)

# The formula: ('P', ast) a test of the pc alone; ('L', ast, rd) a
# test of locals; ('A', f, g), ('O', f, g); ('R', name, args) a role.
def fm(a, roledefs):
    k = a[0]
    if k == 'role': return ('R', a[1], a[2])
    haspc, hasloc = uses(a, 'pc', roledefs), uses(a, 'loc', roledefs)
    if not haspc:
        return ('L', a, sorted(locals_of(a)))
    if not hasloc and not has_role(a):
        return ('P', a)
    if k == 'par': return ('G', fm(a[1], roledefs))
    if k == 'and': return ('A', fm(a[1], roledefs), fm(a[2], roledefs))
    if k == 'or': return ('O', fm(a[1], roledefs), fm(a[2], roledefs))
    raise SyntaxError('not a positive formula of pc tests and local tests: ' + pp(a))

def has_role(a):
    k = a[0]
    if k == 'role': return True
    if k in ('and', 'or', 'imp'): return has_role(a[1]) or has_role(a[2])
    if k in ('not', 'par', 'forall'): return has_role(a[1] if k != 'forall' else a[2])
    return False

class Inv:
    """The roles' formulas and the checks over them."""
    def __init__(self, consts=None):
        self.roles = {}     # name -> (params, formula)
        self.arity = {}
        self.consts = consts or {}
    def add_role(self, name, params, body):
        self.arity[name] = len(params)
        self.roles[name] = (params, fm(parse_prop(body, self.arity), self.roles))
    def formula(self, text):
        return fm(parse_prop(text, self.arity), self.roles)
    def may(self, f, q, env=None):
        env = env if env is not None else self.consts
        k = f[0]
        if k == 'P': return ev(f[1], q, env)
        if k == 'L': return True
        if k == 'G': return self.may(f[1], q, env)
        if k == 'A': return self.may(f[1], q, env) and self.may(f[2], q, env)
        if k == 'O': return self.may(f[1], q, env) or self.may(f[2], q, env)
        if k == 'R':
            ps, body = self.roles[f[1]]
            e2 = dict(self.consts); e2.update({x: tev(t, q, env) for x, t in zip(ps, f[2])})
            return self.may(body, q, e2)
    def must(self, f, p, env=None):
        env = env if env is not None else self.consts
        k = f[0]
        if k == 'P': return ev(f[1], p, env)
        if k == 'L': return False
        if k == 'G': return self.must(f[1], p, env)
        if k == 'A': return self.must(f[1], p, env) and self.must(f[2], p, env)
        if k == 'O': return self.must(f[1], p, env) or self.must(f[2], p, env)
        if k == 'R':
            ps, body = self.roles[f[1]]
            e2 = dict(self.consts); e2.update({x: tev(t, p, env) for x, t in zip(ps, f[2])})
            return self.must(body, p, e2)
    def imp(self, f, p, q, x, env=None):
        """The formula at q with the new locals gives it at p with the
        old, x being the local written (or None)."""
        env = env if env is not None else self.consts
        if not self.may(f, q, env) or self.must(f, p, env): return True
        k = f[0]
        if k == 'P': return False
        if k == 'L': return x not in f[2]
        if k == 'G': return self.imp(f[1], p, q, x, env)
        if k in 'AO': return self.imp(f[1], p, q, x, env) and self.imp(f[2], p, q, x, env)
        if k == 'R':
            ps, body = self.roles[f[1]]
            e2 = dict(self.consts); e2.update({y: tev(t, q, env) for y, t in zip(ps, f[2])})
            return self.imp(body, p, q, x, e2)
    def same(self, f, p, q, x):
        return self.imp(f, p, q, x) and self.imp(f, q, p, x)

# ---- Lean text of the data (model/Clause.lean's types) ----

def uses_cid(a):
    k = a[0]
    if k in ('and', 'or', 'imp'): return uses_cid(a[1]) or uses_cid(a[2])
    if k in ('not', 'par'): return uses_cid(a[1])
    if k == 'forall': return uses_cid(a[2])
    if k == 'cmp': return tcid(a[2]) or tcid(a[3])
    return False

def tcid(t):
    k = t[0]
    if k == 'cid': return True
    if k in ('g',): return tcid(t[3])
    if k == 'tpar': return tcid(t[1])
    if k == 'bin': return tcid(t[2]) or tcid(t[3])
    return False

def twords(t, acc):
    k = t[0]
    if k == 'g': acc.add(t[2]); twords(t[3], acc)
    elif k == 'tpar': twords(t[1], acc)
    elif k == 'bin': twords(t[2], acc); twords(t[3], acc)
    return acc

def words_of(a, acc=None):
    """The shared words a proposition reads."""
    acc = set() if acc is None else acc
    k = a[0]
    if k in ('and', 'or', 'imp'): words_of(a[1], acc); words_of(a[2], acc)
    elif k in ('not', 'par'): words_of(a[1], acc)
    elif k == 'forall': words_of(a[2], acc)
    elif k == 'cmp': twords(a[2], acc); twords(a[3], acc)
    return acc

def rw_list(rd, cid):
    return ', '.join([f'hl "{y}" (by simp)' for y in rd] + (['hid'] if cid else []))

def lean_fm(f, tv='_'):
    """The formula as a term of type `Fm`; `tv` binds the parameter
    in tests of locals."""
    k = f[0]
    if k == 'P':
        return f'.pc (fun p => {pp(f[1], "p")}) (fun _ => inferInstance)'
    if k == 'L':
        rws = rw_list(f[2], uses_cid(f[1]))
        rd = ', '.join(f'"{y}"' for y in f[2])
        return (f'.loc [{rd}] (fun {tv} c => {pp(f[1])}) '
                f'(fun _ c c\' hl hid => by simp only [{rws}, iff_self])')
    if k == 'G': return lean_fm(f[1], tv)
    if k in 'AO':
        return f'.{"and" if k == "A" else "or"} ({lean_fm(f[1], tv)}) ({lean_fm(f[2], tv)})'
    if k == 'R':
        if f[2]: return f'{f[1]}F ' + ' '.join(pt(x, 'p', 'c') for x in f[2])
        return f[1] + 'F'
    raise ValueError(f)

# ---- reading a module ----

def strip_docs(t):
    t = re.sub(r'/--.*?-/', '', t, flags=re.S)
    return re.sub(r'--[^\n]*', '', t)

def read_role(src, name):
    m = re.search(r'^def ' + name + r' \(c : Cpu\)((?: \(\w+ : Nat\))*) : (?:Prop|List Nat) :=(.*?)\n(?=\n|def |/--|instance |theorem )', src, re.S | re.M)
    params = re.findall(r'\((\w+) : Nat\)', m.group(1))
    return params, strip_docs(m.group(2))

def read_struct(src, name):
    m = re.search(r'^structure ' + name + r' .*? where\n(.*?)\n\n', src, re.S | re.M)
    body = strip_docs(m.group(1))
    fields = re.split(r'^  (\w+) : ', body, flags=re.M)
    return [(fields[i], fields[i + 1].strip()) for i in range(1, len(fields), 2)]

def read_prog(src, name):
    m = re.search(r'^def ' + name + r' : List Instr :=\n\s*\[\n(.*?)\n\s*\]', src, re.S | re.M)
    out = []
    for l in m.group(1).split('\n'):
        l = l.strip()
        mm = re.match(r'\.(\w+) (.*?),?\s*-- (\d+)$', l)
        assert mm and int(mm.group(3)) == len(out), l
        out.append((mm.group(1), mm.group(2)))
    return out

def instr_info(p, ins):
    kind, rest = ins
    d = None
    if kind in ('assign', 'load', 'fetchAdd', 'cas', 'xchg', 'choose'):
        d = re.match(r'"([^"]*)"', rest).group(1)
    if kind == 'br': nxt = [p + 1, int(rest.split()[-1])]
    elif kind == 'jmp': nxt = [int(rest)]
    else: nxt = [p + 1]
    writes = kind in ('store', 'fetchAdd', 'cas', 'xchg')
    return d, nxt, writes

def split_top(text, sep):
    out, depth, cur, i = [], 0, '', 0
    while i < len(text):
        ch = text[i]
        if ch in '([': depth += 1
        if ch in ')]': depth -= 1
        if depth == 0 and text.startswith(sep, i):
            out.append(cur); cur = ''; i += len(sep); continue
        cur += ch; i += 1
    out.append(cur)
    return [o.strip() for o in out]

def read_held(body, src=None, names=None):
    """The entries of a held list: `(if cond then [v] else [])`, the
    reverse, `[v]` with no test, or another list by name (`heldW1 c`),
    whose entries are taken in place and whose name is noted."""
    es = []
    for e in split_top(body, '++'):
        e = e.strip()
        m = re.match(r'(\w+) c$', e)
        if m:
            names.append(m.group(1))
            es += read_held(read_role(src, m.group(1))[1], src, names)
            continue
        if e[0] == '[':
            assert e[-1] == ']', e
            es.append(('True', e[1:-1], True, e))
            continue
        assert e[0] == '(' and e[-1] == ')', e
        m = re.match(r'if (.*) then \[(.*?)\] else \[(.*?)\]$', e[1:-1].strip(), re.S)
        cond, a, b = m.group(1), m.group(2), m.group(3)
        assert (a == '') != (b == '')
        es.append((cond, a or b, a != '', None))
    return es

def wword(ins):
    """The shared word an instruction stores to, if any."""
    kind, rest = ins
    if kind not in ('store', 'fetchAdd', 'cas', 'xchg'): return None
    return re.search(r'Ref\.\w+ "(\w+)"', rest).group(1)

# ---- the data module's text ----

def lean_role(inv, r):
    ps, f = inv.roles[r]
    par = ''.join(f' ({x} : Nat)' for x in ps)
    args = ''.join(f' {x}' for x in ps)
    lhs = f'({r}F{args})' if ps else f'{r}F'
    return (f'def {r}F{par} : Fm :=\n  {lean_fm(f)}\n'
            f'theorem {r}_fm (c : Cpu) (t : Nat){par} : {lhs}.eval t c = {r} c{args} := rfl\n')
Inv.lean_role = lean_role

TRUE = ('P', ('true',))

class Clause:
    """A field of a per-CPU structure, `range → fact`; `neg` for a
    fact of the pc alone, read as `¬ fact → False`; a field with no
    range is `True → fact`; one with a second test of the pc before
    its fact, `range → test → fact`, is read as `range ∧ test →
    fact` (the fact must not read the pc: its frame proof says so)."""
    def __init__(self, inv, pre, name, text, neg=False):
        self.name, self.cname = name, pre + '_' + name
        a = parse_prop(text, inv.arity)
        self.kind = 'neg' if neg else ('imp' if a[0] == 'imp' else 'all')
        if neg:
            self.ante, self.fact = ('P', ('not', ('par', a))), None
            self.stmt = f'¬ ({pp(a)}) → False'
        elif a[0] != 'imp':
            self.ante, self.fact = TRUE, a
            self.stmt = f'True → {pp(a)}'
        else:
            self.ante, self.fact = fm(a[1], inv.roles), a[2]
            self.stmt = pp(a)
            if self.fact[0] == 'imp' and uses(self.fact[1], 'pc', inv.roles):
                self.kind = 'imp2'
                self.ante = ('A', self.ante, fm(self.fact[1], inv.roles))
                self.stmt = f'({pp(a[1])}) ∧ ({pp(self.fact[1])}) → {pp(self.fact[2])}'
                self.fact = self.fact[2]
        self.rd = sorted(locals_of(self.fact)) if self.fact else []
        self.rw = sorted(words_of(self.fact)) if self.fact else []
    def ok(self, inv, p, q, x, w=None):
        return (not inv.may(self.ante, q)) or (inv.imp(self.ante, p, q, x) and x not in self.rd
                                               and w not in self.rw)
    def lean(self, gv):
        rd = ', '.join(f'"{y}"' for y in self.rd)
        rw = ', '.join(f'"{y}"' for y in self.rw)
        if self.fact is None:
            fact, fr = 'fun _ _ => False', 'fun _ _ _ _ _ _ _ h => h'
        else:
            fact = f'fun {gv} c => {pp(self.fact)}'
            rws = [f'hg "{w}" (by simp)' for w in self.rw] + [f'hl "{y}" (by simp)' for y in self.rd]
            if uses_cid(self.fact): rws.append('hid')
            fr = (f"fun g g' c c' hg hl hid h => by simpa only [{', '.join(rws)}] using h" if rws
                  else 'fun _ _ _ _ _ _ _ h => h')
        return (f'def {self.cname} : Cl :=\n  ⟨{lean_fm(self.ante)},\n   [{rd}], [{rw}], {fact},\n   {fr}⟩\n')
    def fwd(self, h):
        return {'neg': f'fun hn => hn {h}.{self.name}', 'all': f'fun _ => {h}.{self.name}',
                'imp': f'{h}.{self.name}', 'imp2': f'fun ha => {h}.{self.name} ha.1 ha.2'}[self.kind]
    def bwd(self, a):
        return {'neg': f'Classical.not_not.1 {a}', 'all': f'{a} trivial', 'imp': a,
                'imp2': f'fun ha hb => {a} ⟨ha, hb⟩'}[self.kind]

def ex_of(inv, L, p, q, x, w=None):
    """The indices of the clauses a step from p to q, assigning the
    local x and storing to the word w, is not known to carry."""
    return [i for i, cl in enumerate(L) if not cl.ok(inv, p, q, x, w)]

def lean_clause_list(nm, L):
    out = [f'def {nm} : List Cl :=\n  [' + ', '.join(cl.cname for cl in L) + ']\n']
    for i, cl in enumerate(L):
        out.append(f'theorem {cl.cname}_at (g : Store) (c : Cpu) :\n    OblAt g c {nm} {i} = ({cl.stmt}) := rfl')
    return '\n'.join(out) + '\n'

def lean_agreement(st, nm, L, bind_all, bind_of, concl):
    """The structure is its list of clauses, both ways."""
    chain = 'trivial'
    for cl in reversed(L): chain = f'⟨{cl.fwd("h")}, {chain}⟩'
    names = ', '.join(f'a{i}' for i in range(len(L)))
    back = ', '.join(cl.bwd(f'a{i}') for i, cl in enumerate(L))
    g = 'g' if 'g : Store' in bind_all else '_'
    return (f'theorem {st}.all {bind_all} : AllCl g c {nm} :=\n  {chain}\n\n'
            f'theorem {st}.of_all {bind_of} (h : AllCl g c {nm}) : {concl} := by\n'
            f'  obtain ⟨{names}, _⟩ := h\n  exact ⟨{back}⟩\n')

def lean_open_macro(name, L):
    return (f'macro "{name}" : tactic =>\n  `(tactic| simp only ['
            + ', '.join(cl.cname + '_at' for cl in L) + '])\n')

class Held:
    """A list of what a CPU holds: `(if cond then [v] else []) ++ ...`,
    some entries the other way round."""
    def __init__(self, inv, name, body, src=None):
        self.name, self.es, self.parts, self.bare = name, [], [name], []
        for cond, v, pos, bare in read_held(body, src, self.parts):
            vt = P(tokens(v), {}).term()
            self.es.append((inv.formula(cond), sorted(tlocals(vt, set())), pos, pt(vt, 'c.pc', 'c'),
                            pp(parse_prop(cond, inv.arity))))
            self.bare.append(bare is not None)
    def ex(self, inv, p, q, x):
        """The indices of the entries a step is not known to keep."""
        out = []
        for i, (f, rd, pos, _, _) in enumerate(self.es):
            decided = (not inv.may(f, q)) if pos else inv.must(f, q)
            if not (inv.imp(f, p, q, x) and inv.imp(f, q, p, x) and (decided or x not in rd)):
                out.append(i)
        return out
    def lean(self, bound=None):
        H, o = self.name, []
        bound = (H != 'heldR') if bound is None else bound
        for i, (f, rd, pos, v, cond) in enumerate(self.es):
            rds = ', '.join(f'"{y}"' for y in rd)
            rws = ', '.join(f'hl "{y}" (by simp)' for y in rd)
            o.append(f"def {H}_{i} : HE :=\n  ⟨{lean_fm(f)},\n   [{rds}], {'true' if pos else 'false'}, "
                     f"fun c => [{v}],\n   fun c c' hl hid => by simp only [{rws}],\n"
                     f"   fun c => (inferInstance : Decidable ({cond}))⟩")
        o.append(f'def {H}E : List HE := [' + ', '.join(f'{H}_{i}' for i in range(len(self.es))) + ']\n')
        for i, (f, rd, pos, v, cond) in enumerate(self.es):
            body = f'if {cond} then [{v}] else []' if pos else f'if {cond} then [] else [{v}]'
            if self.bare[i]: body = f'[{v}]'
            o.append(f'theorem {H}_{i}_at (c : Cpu) (a : Nat) :\n    HAt {H}E c a {i} = List.count a ({body}) := rfl')
        b1, b2 = ('1 ≤ a → ', '_ ') if bound else ('', '')
        o.append(f'''
/-- `{H}` is its entries. -/
theorem {H}_flat (c : Cpu) : {H} c = flat c {H}E := by
  unfold {' '.join(self.parts)}
  simp only [List.append_assoc]
  rfl

/-- A count in `{H}`: the entries a check excepts and the others
(`hk` only names them). -/
theorem {H}_split {{p q : Nat}} {{x : Option String}} {{ex : List Nat}}
    (_ : keepOK p q x ex 0 {H}E = true) (c : Cpu) (a : Nat) :
    ({H} c).count a = hrest c a ex 0 {H}E + hsum c a ex 0 {H}E := by
  rw [{H}_flat]; exact flat_split c a ex {H}E 0

/-- The count after a step: the others' is what it was (model/
Clause.lean, `hrest_keep`). -/
theorem {H}_sub {{c c' : Cpu}} {{p q : Nat}} {{x : Option String}} {{ex : List Nat}}
    (hk : keepOK p q x ex 0 {H}E = true) (hp : c.pc = p) (hq : c'.pc = q)
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id) (a : Nat) :
    ({H} c').count a = hrest c a ex 0 {H}E + hsum c' a ex 0 {H}E := by
  subst hp; subst hq
  rw [{H}_split hk c', hrest_keep hl hid a {H}E 0 hk]

/-- With none excepted, the same count. -/
theorem {H}_cnt {{c c' : Cpu}} {{p q : Nat}} {{x : Option String}}
    (hk : keepOK p q x [] 0 {H}E = true) (hp : c.pc = p) (hq : c'.pc = q)
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id) :
    ∀ a, {b1}({H} c').count a = ({H} c).count a :=
  fun a {b2}=> by rw [{H}_sub hk hp hq hl hid, {H}_split hk c, hsum_nil, hsum_nil]
''')
        return '\n'.join(o)
    def lean_open(self):
        return (f'macro "{self.name}_open" : tactic =>\n  `(tactic| simp only ['
                + ', '.join(f'{self.name}_{i}_at' for i in range(len(self.es))) + '])')

# ---- a family's windows ----

def back(inv, nm, f, lean, reads=()):
    """A role a step must not begin: after the step gives before it,
    and the step assigns none of `reads`."""
    rd = ', '.join(f'"{y}"' for y in reads)
    return (nm, lambda p, q, x: inv.imp(f, p, q, x) and x not in reads,
            (lambda p, q, xs: f'({lean}.imp {p} {q} {xs} && notIn {xs} [{rd}])') if reads
            else (lambda p, q, xs: f'{lean}.imp {p} {q} {xs}'))

def fwd(inv, nm, f, lean):
    """A role a step must not end: before the step gives after it."""
    return (nm, lambda p, q, x: inv.imp(f, q, p, x), lambda p, q, xs: f'{lean}.imp {q} {p} {xs}')

class Family:
    """A program with a per-pc invariant read from its module, and the
    windows of its step theorem. A script sets the fields and calls
    `windows`; `neutral`, `opens` and `checks` are the text of a pc.

      inv, loc, glob   the roles, the clauses of the two structures
      stakes           [(check's name, ok, prop)]: a role a step must
                       not begin, or must not end (`back`, `fwd`
                       below make the triple); `ok p q x` says the
                       step passes, `prop p q xs` is the check's
                       statement in Lean
      held             [(Held, check's name, its letter in `moves`)]
      prog             the program's listing, from `read_prog`
      kind, dead       the macro of a pc; the pcs no CPU is at
      local            the macro of a pc that writes no shared word
      moves            macro -> letters of the lists whose count its
                       lemma states with a term beside it
    """
    def __init__(self, **kw):
        self.stakes, self.moves, self.dead = [], {}, set()
        self.__dict__.update(kw)
    def succ(self, p):
        kind, rest = self.prog[p]
        x, nxt, w = instr_info(p, self.prog[p])
        if kind == 'br' and rest.startswith('.tt '): nxt = [p + 1]
        return x, nxt, w
    def neutral(self, p):
        x, nxt, w = instr_info(p, self.prog[p])
        if w: return False
        inv = self.inv
        return all(not ex_of(inv, self.loc, p, q, x) and not ex_of(inv, self.glob, p, q, x)
                   and all(ok(p, q, x) for _, ok, _ in self.stakes)
                   and not any(H.ex(inv, p, q, x) for H, _, _ in self.held)
                   for q in nxt)
    def opens(self, p):
        """The old clauses in force at p, by name, and their cut."""
        ls = [cl.name for cl in self.loc if self.inv.may(cl.ante, p)]
        gs = [cl.name for cl in self.glob if self.inv.may(cl.ante, p)]
        haves = '; '.join([f'have l_{x} := (h.loc k).{x}' for x in ls] +
                          [f'have g_{x} := (h.glob k).{x}' for x in gs])
        names = ' '.join([f'l_{x}' for x in ls] + [f'g_{x}' for x in gs])
        return [haves, f'cut_at hp {names}']
    def checks(self, p):
        """The kernel's checks of the instruction at p against the
        invariant's text, one set a successor."""
        inv = self.inv
        x, nxt, _ = self.succ(p)
        w = wword(self.prog[p])
        xs = f'(some "{x}")' if x else 'none'
        ws = f'(some "{w}")' if w else 'none'
        macro = self.kind.get(p, self.local).split()[0]
        out = []
        for q, sfx in zip(nxt, ('', '2')):
            exL = ', '.join(map(str, ex_of(inv, self.loc, p, q, x)))
            exG = ', '.join(map(str, ex_of(inv, self.glob, p, q, x, w)))
            out.append(f'have hLC{sfx} : carryOK {p} {q} {xs} none [{exL}] 0 locCl = true := by decide +kernel')
            out.append(f'have hGC{sfx} : carryOK {p} {q} {xs} {ws} [{exG}] 0 globCl = true := by decide +kernel')
            for nm, ok, prop in self.stakes:
                if ok(p, q, x):
                    out.append(f'have {nm}{sfx} : {prop(p, q, xs)} = true := by decide +kernel')
            for H, nm, letter in self.held:
                ex = H.ex(inv, p, q, x)
                exs = ', '.join(map(str, ex))
                if not ex and letter not in self.moves.get(macro, ''):
                    # the list is the same and the macro's goal says no more
                    out.append(f'have {nm}0{sfx} : keepOK {p} {q} {xs} [] 0 {H.name}E = true := by decide +kernel')
                    continue
                out.append(f'have {nm}{sfx} : keepOK {p} {q} {xs} [{exs}] 0 {H.name}E = true := by decide +kernel')
                if ex:
                    # as `hsum` unfolds: the sum nested to the right
                    tot = f'HAt {H.name}E c a {ex[-1]}'
                    for i in reversed(ex[:-1]): tot = f'HAt {H.name}E c a {i} + ({tot})'
                    if len(ex) == 2: tot = tot.replace('(', '').replace(')', '')
                    out.append(f'have {nm}s{sfx} : ∀ c a, hsum c a [{exs}] 0 {H.name}E = {tot} := fun _ _ => rfl')
        return out
    def close(self, pc):
        if pc in self.dead:
            return [f'  · (exfalso; have := (h.loc k).dead; omega)   -- {pc}']
        if self.neutral(pc):
            return [f'  · exact neutral_pc h hp (by decide +kernel)   -- {pc}']
        ls = self.opens(pc) + self.checks(pc) + [self.kind.get(pc, self.local)]
        return [f'  · {ls[0]}   -- {pc}'] + ['    ' + l for l in ls[1:]]
    def window(self, w, lo, hi, prog_name='progA', lit='progAL', eq='progA_eq'):
        N = len(self.prog)
        out = ['set_option maxHeartbeats 4000000 in', 'set_option maxRecDepth 100000 in']
        if lo == 0:
            out.append(f'theorem inv_step_w{w} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hhi : (s.cpu k).pc < {hi}) :')
            out.append(f'    Inv (step {prog_name} s k v) := by')
            out.append(f'  pc_cases (s.cpu k).pc : {hi} with hp')
        else:
            last = hi == N
            hyp = f'(hlo : {lo} ≤ (s.cpu k).pc)' + ('' if last else f' (hhi : (s.cpu k).pc < {hi})')
            out.append(f'theorem inv_step_w{w} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) {hyp} :')
            out.append(f'    Inv (step {prog_name} s k v) := by')
            out.append(f'  pc_cases (s.cpu k).pc : {lo} .. {hi} with hp')
            out.append('  · omega')
        for pc in range(lo, hi):
            out += self.close(pc)
        if hi == N:
            out.append(f'  · have hnone : {prog_name}[(s.cpu k).pc]? = none := by')
            out.append(f'      rw [{eq}, {lit}]; apply List.getElem?_eq_none; simp; omega')
            out.append('    simp only [step, hnone]; exact h')
        else:
            out.append('  · omega')
        return '\n'.join(out) + '\n'
