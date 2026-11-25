# Copyright 2026 Pebblebed Management Company, LLC.
# The pc map of files/calls_vn.lean's joined program onto
# files/vnode.lean's, which files/calls_vn_tab.lean has as the literal
# `phiT`, with that file's program literal and its lists of named
# places (as files/calls_fdg_phi.py computes the descriptor side's).
#
# The two listings are walked together from pc 0, by the joined
# program's control flow. Where the joined program stands at `p` and
# vnode.lean's at `a`:
#   - the ghost `op = j` (files/calls_vn.lean's `go`): vnode.lean's
#     program chooses operation `j` and walks its chain of tests, so
#     the next place is that operation's first instruction (GO);
#   - the ghost `h_ = 0` (`hm`): vnode.lean's jump, or its loop's
#     test, at `a`, and the next place is where that goes;
#   - the ghost `lk = 0` at vnode.lean's `choose "lk"` (PICK), and
#     the ghost `t_ = 0` at its test for a start (NOSTART): the next
#     place is past the choice, and where that test goes with no start;
#   - an instruction equal to vnode.lean's at `a`, jump targets
#     aside: a match, and its successors go to that instruction's;
#   - anything else stays where it is, and must write no word and no
#     local vnode.lean's program has.
# A pc the walk does not reach (a jump after a return, in each copy of
# the walk) is given its target's place, where it is a stutter.
# Nothing here is trusted: files/calls_vn_tab.lean checks every
# instruction against the map by evaluation.
#
# From the repository root, with files/calls_vn.lean built:
#   python3 files/calls_vn_phi.py
# rewrites the literals of files/calls_vn_tab.lean between their
# markers (the program is printed by `lake env lean` from a scratch
# file that imports files.calls_vn).
import os, re, subprocess, sys, tempfile, textwrap

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TAB = os.path.join(ROOT, 'files', 'calls_vn_tab.lean')

def listing(text):
    out = []
    for ln in text.split('\n'):
        m = re.match(r'\s*(\..*?),?\s+-- (\d+)\s*$', ln)
        if m:
            assert int(m.group(2)) == len(out), ln
            out.append(m.group(1))
    return out

def vn_prog():
    s = open(os.path.join(ROOT, 'files', 'vnode.lean')).read()
    a = s.index('def progL : List Instr :=')
    return listing(s[a:s.index('\n    ]\n', a)])

def joined_prog(lean_path=None):
    src = 'import files.calls_vn\nopen Model\n#eval IO.println (progEqSource Files.CallsVn.prog)\n'
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write(src)
    env = dict(os.environ)
    if lean_path:
        cmd = [os.path.expanduser('~/.elan/bin/lean'), f.name]
        env['LEAN_PATH'] = lean_path
    else:
        cmd = [os.path.expanduser('~/.elan/bin/lake'), 'env', 'lean', f.name]
    out = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
    os.unlink(f.name)
    assert out.returncode == 0, out.stdout + out.stderr
    return listing(out.stdout)

def kind(i): return i.split()[0]
def tgt(i): return int(i.split()[-1])
def body(i): return i[:i.rindex(' ')] if kind(i) in ('.br', '.jmp') else i

KEPT = set('op hv hf mv ok v e nf r ov sn x f mf at nm root m c w dir sk cur start wk nd ls lk nl fol lnk sq stk _'.split())
WORDS = set('vcnt frefs fv flive mroot mcov mlive ext fext'.split())

def effect_free(i):
    m = re.match(r'\.(assign|load|choose) "([^"]*)"', i)
    if m: return m.group(2) not in KEPT
    m = re.match(r'\.(fetchAdd|xchg|cas) "([^"]*)" \(Ref\.\w+ "(\w+)"', i)
    if m: return m.group(2) not in KEPT and m.group(3) not in WORDS
    m = re.match(r'\.store \(Ref\.\w+ "(\w+)"', i)
    if m: return m.group(1) not in WORDS
    return kind(i) in ('.br', '.jmp', '.prim', '.label', '.fence')

def walk_to(absp, j, a):
    """Where vnode.lean's program stands after it chooses operation
    `j` from `a`: through jumps and the loop's test to the choice,
    then down the chain of tests."""
    for _ in range(80):
        x = absp[a]
        if kind(x) == '.jmp': a = tgt(x)
        elif x.startswith('.br .tt '): a += 1
        elif x.startswith('.choose "op"'): a += 1
        else:
            m = re.match(r'\.br \(\.eq \(\.var "op"\) \(\.lit (\d+)\)\) (\d+)$', x)
            if not m: return a
            if int(m.group(1)) == j: return a + 1
            a = int(m.group(2))
    raise AssertionError('walk_to')

def run(conc, absp):
    n = len(conc)
    phi = {0: 0}
    named = {'go': {}, 'pick': [], 'nostart': []}
    work = [0]
    def put(q, a, why):
        if q in phi:
            assert phi[q] == a, (q, phi[q], a, why)
            return
        phi[q] = a
        work.append(q)
    while work:
        p = work.pop()
        if p >= n: continue
        a, c = phi[p], conc[p]
        x = absp[a] if a < len(absp) else ''
        m = re.match(r'\.assign "op" \(\.lit (\d+)\)$', c)
        if m:
            j = int(m.group(1))
            assert a == 1, (p, a)
            named['go'].setdefault(j, []).append(p)
            put(p + 1, walk_to(absp, j, a), c)
        elif c == '.assign "h_" (.lit 0)':
            if kind(x) == '.jmp': put(p + 1, tgt(x), c)
            else:
                assert x.startswith('.br .tt '), (p, a, x)
                put(p + 1, a + 1, c)
        elif c == '.assign "lk" (.lit 0)':
            assert x == '.choose "lk" (.lit 2)', (p, a, x)
            named['pick'].append(p); put(p + 1, a + 1, c)
        elif c == '.assign "t_" (.lit 0)':
            assert x.startswith('.br (.ne (.var "ls") (.sym "NULL" 0)) '), (p, a, x)
            named['nostart'].append(p); put(p + 1, tgt(x), c)
        elif kind(c) == '.br':
            if kind(x) == '.br' and body(c) == body(x):
                put(p + 1, a + 1, c); put(tgt(c), tgt(x), c)
            else:
                put(p + 1, a, c); put(tgt(c), a, c)
        elif kind(c) == '.jmp':
            put(tgt(c), tgt(x) if kind(x) == '.jmp' else a, c)
        elif c == x:
            put(p + 1, a + 1, c)
        else:
            assert effect_free(c), (p, a, c, x)
            put(p + 1, a, c)
    phi.setdefault(n, len(absp))
    dead = [p for p in range(n) if p not in phi]
    for p in reversed(dead):
        assert kind(conc[p]) == '.jmp', (p, conc[p])
        phi[p] = phi[tgt(conc[p])]
    return [phi[p] for p in range(n)], named, dead

def trie(L):
    """model/Trie.lean's `Tr.ofList`, as its source text."""
    def go(i, step):
        if i >= len(L): return '.nil'
        l, r = go(i + step, 2 * step), go(i + 2 * step, 2 * step)
        return f'(.node (some {L[i]}) {l} {r})'
    return go(0, 1)

def preds(conc):
    n = len(conc)
    pr = {p: [] for p in range(n + 1)}
    for p, c in enumerate(conc):
        if kind(c) == '.jmp': ss = [tgt(c)]
        elif kind(c) == '.br': ss = [p + 1, tgt(c)]
        else: ss = [p + 1]
        for q in ss:
            if q <= n: pr[q].append(p)
    return pr

ARM = '.br (.and (.eq (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) '

def writes(c, xs):
    m = re.match(r'\.(assign|load|choose|cas|xchg|fetchAdd) "([^"]*)"', c)
    return m is not None and m.group(2) in xs

def region(conc, entry, xs):
    """The largest set of places entered only by an edge `entry`
    admits, or from one another by an instruction that assigns none
    of `xs`; as a set and as ranges. A place nothing leads to (a jump
    after a return) stays in: the check is of every instruction's
    text."""
    n = len(conc)
    pr = preds(conc)
    R = set(range(1, n))
    changed = True
    while changed:
        changed = False
        for p in sorted(R):
            if any(not entry(q, p) and (q not in R or writes(conc[q], xs)) for q in pr[p]):
                R.discard(p); changed = True
    out, lo = [], None
    for p in range(n + 1):
        if p in R and lo is None: lo = p
        if p not in R and lo is not None:
            out.append((lo, p - 1)); lo = None
    return R, out

def handless(conc):
    """Entered only by an arm's test that the hands are empty,
    falling through; `hv` not assigned."""
    return region(conc, lambda q, p: conc[q].startswith(ARM) and p == q + 1 and tgt(conc[q]) != q + 1, ['hv'])

def cv_hand(conc):
    """Entered only by the assignment `cv = hv`; neither assigned."""
    return region(conc, lambda q, p: conc[q] == '.assign "cv" (.var "hv")', ['cv', 'hv'])

NE_CV, EQ_CV = '.br (.ne (.var "cv") (.sym "NULL" 0)) ', '.br (.eq (.var "cv") (.sym "NULL" 0)) '

def in_use(conc, CV):
    """Entered only from a place where `cv` is the hand, by the
    caller's test that `cv` is not NULL; neither assigned."""
    def entry(q, p):
        c = conc[q]
        if q not in CV: return False
        if c.startswith(NE_CV): return p == q + 1 and tgt(c) != q + 1
        if c.startswith(EQ_CV): return p == tgt(c) and tgt(c) != q + 1
        return False
    return region(conc, entry, ['cv', 'hv'])

USE = '.choose "cr" (.lit 18446744073709551616)'
PATH = '.choose "cp" (.lit 18446744073709551616)'

def cwd_hand(conc):
    """Entered only by the assignment `cwd = hv`; neither assigned."""
    return region(conc, lambda q, p: conc[q] == '.assign "cwd" (.var "hv")', ['cwd', 'hv'])

def ranges_def(name, rs):
    return (f'def {name} : List (Nat × Nat) :=\n  ['
            + textwrap.fill(', '.join(f'({a}, {b})' for a, b in rs), width=94, subsequent_indent='   ') + ']\n')

def chunks(name, tac, n):
    o = []
    for k, lo in enumerate(range(0, n, 100)):
        o.append('set_option maxRecDepth 100000 in\n'
                 f"theorem {name}{k} : (List.range' {lo} {min(100, n - lo)}).all {tac[0]} = true := by {tac[1]}\n")
    o.append(f'\ntheorem {name}_all (p : Nat) (hp : p < {n}) : {tac[0]} p = true := by\n'
             "  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>\n"
             "    List.mem_range'_1.2 ⟨h1, h2⟩\n")
    los = list(range(0, n, 100))
    for k, lo in enumerate(los):
        ln = min(100, n - lo)
        if k + 1 < len(los):
            o.append(f'  by_cases h{k} : p < {lo + ln}\n'
                     f'  · exact List.all_eq_true.1 {name}{k} p (hmem {lo} {ln} (by omega) (by omega))\n')
        else:
            o.append(f'  exact List.all_eq_true.1 {name}{k} p (hmem {lo} {ln} (by omega) (by omega))\n')
    return ''.join(o)

def nat_list(xs, indent='  '):
    return textwrap.fill(', '.join(map(str, xs)), width=96, initial_indent=indent + '[',
                         subsequent_indent=indent + ' ') + ']'

def between(text, name, new):
    a, b = f'-- BEGIN {name}\n', f'-- END {name}\n'
    i, j = text.index(a) + len(a), text.index(b)
    return text[:i] + new + text[j:]

if __name__ == '__main__':
    lean_path = sys.argv[1] if len(sys.argv) > 1 else None
    conc, absp = joined_prog(lean_path), vn_prog()
    phi, named, dead = run(conc, absp)
    n = len(conc)
    lines = [f'      {ins},   -- {i}' if i + 1 < n else f'      {ins}   -- {i}' for i, ins in enumerate(conc)]
    t = open(TAB).read()
    t = between(t, 'prog', 'def progL : List Instr :=\n    [\n' + '\n'.join(lines) + '\n    ]\n')
    # (the option first: a docstring before `set_option .. in` does not
    # parse; a literal of six thousand numerals passes the default depth)
    t = between(t, 'phi', 'set_option maxRecDepth 100000 in\n'
                '/-- Where vnode.lean\'s program stands while the joined one is at each\n'
                'of its instructions. -/\ndef phiT : List Nat :=\n' + nat_list(phi) + '\n')
    t = between(t, 'trie', 'def phiTr : Tr Nat :=\n' + textwrap.fill(trie(phi), width=96, initial_indent='  ',
                                                                subsequent_indent='  ') + '\n')
    t = between(t, 'chunks', chunks('cls_chunk', ('cls', 'cls_chunk'), n))
    R, ranges = handless(conc)
    assert all(p in R for p in named['nostart']), 'a lookup with no start outside the empty-hand places'
    t = between(t, 'handless', ranges_def('handless', ranges))
    t = between(t, 'handchunks', chunks('hand_chunk', ('handAt', 'hand_chunk'), n))
    CV, cvr = cv_hand(conc)
    U, ur = in_use(conc, CV)
    uses = [p for p, c in enumerate(conc) if c == USE]
    assert all(p in U and phi[p] == 1 for p in uses), 'a use outside the places where its vnode is known held'
    t = between(t, 'use', ranges_def('cvR', cvr) + ranges_def('useR', ur))
    CW, cwr = cwd_hand(conc)
    paths = [p for p, c in enumerate(conc) if c == PATH]
    assert paths and all(p in CW and phi[p] == 1 for p in paths), "getcwd's use outside the places where cwd is the hand"
    t = between(t, 'cwd', ranges_def('cwdR', cwr))
    t = between(t, 'cwdchunks', chunks('cwd_chunk', ('cwdAt', 'cwd_chunk'), n))
    t = between(t, 'usechunks', chunks('cv_chunk', ('cvAt', 'cv_chunk'), n)
                + '\n' + chunks('use_chunk', ('useAt', 'use_chunk'), n))
    t = re.sub(r'def progN : Nat := \d+', f'def progN : Nat := {n}', t)
    open(TAB, 'w').write(t)
    print(f'{n} instructions; go: ' + ', '.join(f'{j}: {len(ps)}' for j, ps in sorted(named['go'].items()))
          + f'; pick {len(named["pick"])}; no start {len(named["nostart"])}; unreached {len(dead)}; uses {len(uses)}; path uses {len(paths)}; plain stores {sum(1 for c in conc if kind(c) == ".store")}')
