#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""Writes files/fdg_tso_data.lean from files/fdg.lean's text.

The footprint proof of the growing descriptor table under x86-TSO
(files/fdg_tso.lean) reasons by abstract pc: the windows a CPU's
footprint is stated over, the pcs at which each protected word is
accessed and by which locals, and the ranges of the invariant's
clauses it cites. All three are facts of `progPL` and of `LocOK` and
`GlobOK` as files/fdg.lean writes them, and move when that text is
renumbered. This script reads them from the text and writes them as
Bool functions of a pc, so that a renumbering is a rerun:

    python3 files/fdg_tso_regen.py          # writes fdg_tso_data.lean
    python3 files/fdg_tso_regen.py --check  # exits 1 if it would differ

It also checks, on the abstract listing, what the kernel then checks
on the concrete one (each window is left only by a draining
instruction or at a pc the proof argues by name; every access site is
covered by the clauses files/fdg_tso.lean cites for it), so a change
of text that breaks the proof's case analysis is reported here, in a
second, before Lean is run.
"""
import re, sys, os, collections

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, 'fdg.lean')).read()
LINES = SRC.split('\n')


def listing():
    a = next(i for i, l in enumerate(LINES) if l.startswith('def progPL'))
    prog = []
    for l in LINES[a + 2:]:
        m = re.match(r'\s+(\..*?),?\s+-- (\d+)$', l)
        if not m:
            break
        assert int(m.group(2)) == len(prog)
        prog.append(m.group(1))
    return prog


PROG = listing()
N = len(PROG)


def nexts(p, ins):
    m = re.match(r'\.br .* (\d+)$', ins)
    if m:
        return [p + 1, int(m.group(1))]
    m = re.match(r'\.jmp (\d+)$', ins)
    if m:
        return [int(m.group(1))]
    return [p + 1]


def drains(ins):
    return ins.startswith(('.xchg', '.cas', '.fetchAdd', '.fence'))


def deff(ins):
    m = re.match(r'\.(assign|load|choose|cas|xchg|fetchAdd) "(\w+)"', ins)
    return m.group(2) if m else None


def role_ranges(name):
    m = re.search(r'def ' + name + r' \(c : Cpu\) : Prop :=(.*\n(?:  .*\n)*)', SRC)
    return [(int(a), int(b)) for a, b in
            re.findall(r'\((\d+) ≤ c\.pc ∧ c\.pc ≤ (\d+)\)', m.group(1))]


def clauses():
    a = next(i for i, l in enumerate(LINES) if l.startswith('structure LocOK'))
    b = next(i for i, l in enumerate(LINES) if l.startswith('def readsAt'))
    body = re.sub(r'/--.*?-/', '', '\n'.join(LINES[a:b]), flags=re.S)
    out = {}
    for f in re.split(r'\n  (?=[A-Za-z0-9_]+ :)', body)[1:]:
        m = re.match(r'([A-Za-z0-9_]+) :(.*)', f, flags=re.S)
        rest = ' '.join(m.group(2).split())
        if '→' in rest:
            out[m.group(1)] = rest.split('→', 1)[0].strip()
    return out


CL = clauses()


def ev(ante, q):
    e = (ante.replace('c.pc', 'q').replace('∧', ' and ').replace('∨', ' or ')
         .replace('≤', '<=').replace('=', '==').replace('<==', '<='))
    return eval(e, {'q': q})


def S(rs):
    return set(p for r in rs for p in range(r[0], r[1] + 1))


def rng(ps):
    ps = sorted(ps)
    out = []
    s = e = ps[0]
    for x in ps[1:]:
        if x == e + 1:
            e = x
        else:
            out.append((s, e))
            s = e = x
    out.append((s, e))
    return out


def fm(ps):
    parts = []
    for a, b in rng(ps):
        parts.append(f'p = {a}' if a == b else f'({a} ≤ p ∧ p ≤ {b})')
    return ' ∨ '.join(parts)


# ---- the access sites ----
sites = collections.defaultdict(list)
for p, ins in enumerate(PROG):
    m = re.search(r'Ref\.at "(pslot|pclx|prsv)" \(\.add \(\.mul \(\.var "(\w+)"\) '
                  r'\(\.sym "FD_MAX" 1024\)\) \(\.var "(\w+)"\)\)', ins)
    if m:
        sites[('P', m.group(2), m.group(3))].append(p)
        continue
    m = re.search(r'Ref\.at "(stor|cap|refs)" \(\.var "(\w+)"\)', ins)
    if m:
        sites[(m.group(1), m.group(2), ins.split()[0])].append(p)
        continue
    assert not re.search(r'Ref\.at "(pslot|pclx|prsv|stor|cap|refs)"', ins), ins

# ---- the windows ----
HS = ['hCp', 'hIn', 'hLu', 'hCl', 'hDp', 'hGc', 'hSc', 'hCe', 'hR1', 'hR2', 'hCm', 'hUr', 'hSz']
inL = [(h,) + r for h in HS for r in role_ranges(h)]
td = [p for p, i in enumerate(PROG) if i.startswith('.xchg "_" (Ref.at "tlive" (.var "fdt"))')]
assert len(td) == 1
tds = max(p for p in sites[('stor', 'fdt', '.load')] if p < td[0])
inF = (tds, td[0])
assert PROG[td[0] - 2].startswith('.store (Ref.at "stor" (.var "fdt")) (.lit 0)')
isTd = td[0] - 2
hS = td[0] - 1
inA = [(p - 2, p) for p in sites[('refs', 'nt', '.store')]]
hN, brs, pubs, hO, hN2 = [], [], [], [], []
for c in [p for p, i in enumerate(PROG) if i.startswith('.choose "ns"')]:
    assert PROG[c + 2].startswith('.cas "sk"') and PROG[c + 12] == '.assign "ns" (.lit 0)'
    assert PROG[c + 14].startswith('.br (.ne (.var "ns")')
    if PROG[c + 15].startswith('.choose "nt"'):
        assert PROG[c + 17].startswith('.cas "ok"')
        assert PROG[c + 16] == '.br (.ne (.var "nt") (.lit 0)) %d' % (c + 25)
        assert PROG[c + 25].startswith('.br (.eq (.var "nt") (.lit 0))')
        assert PROG[c + 26].startswith('.xchg "_" (Ref.at "slive" (.var "ns"))')
        hN += [(c + 4, c + 11), (c + 13, c + 17), (c + 26, c + 26)]
        brs += [c + 14, c + 16]
        hN2.append(c + 25)
    else:
        assert PROG[c + 15].startswith('.load "os"')
        assert PROG[c + 26] == '.store (Ref.at "stor" (.var "fdt")) (.var "ns")'
        assert PROG[c + 28].startswith('.xchg "_" (Ref.at "slive" (.var "os"))')
        hN += [(c + 4, c + 11), (c + 13, c + 26)]
        brs.append(c + 14)
        pubs.append(c + 26)
        hO.append((c + 27, c + 28))


def closed(W, y, exc=()):
    return [(p, PROG[p]) for p in sorted(W) if not drains(PROG[p]) and p not in exc and
            (not all(q in W for q in nexts(p, PROG[p])) or deff(PROG[p]) == y)]


WL = S([r[1:] for r in inL])
assert not closed(WL, 'l'), closed(WL, 'l')
assert not closed(S([inF]), 'fdt')
assert not closed(S(inA), 'nt', [r[1] for r in inA])
assert not closed(S(hN), 'ns', set(brs) | set(pubs))
assert not closed(S(hO), 'os')

# ---- every site is covered by the clauses the proof cites ----
LFD = ['lIn', 'lLu', 'lCl', 'lDp', 'lGc', 'lSc', 'lCe', 'lR1', 'lR2', 'lCm', 'lUr', 'lGr', 'lSz']
USED = LFD + ['lSrc', 'slF', 'slS', 'slNZ', 'iLtN', 'nV', 'iTd2', 'fdLtN', 'fdRa', 'raB',
              'fdRb', 'rbB', 'newLtN', 'oldLtN', 'cpNsl', 'ntNZ', 'nsNZ', 'gJ2', 'gOs',
              'fdtPt']


def R(n):
    return lambda q: ev(CL[n], q)


for n in USED:
    assert 'c.l' not in CL[n], n


def need(name, ps, f):
    bad = [q for q in ps if not f(q)]
    assert not bad, (name, bad)


inFs = S([inF])
slsites = sorted(set(sum([sites[k] for k in sites if k[0] == 'P' and k[1] == 'sl'], [])))
tfdt = sorted(set(sum([sites[k] for k in sites if k[0] in ('stor', 'cap') and k[1] == 'fdt'], [])))
zbody = S(role_ranges('zBody'))
need('sl', slsites, lambda q: R('slNZ')(q) and (
    (q in inFs and R('slF')(q)) or (q in WL and R('lSrc')(q) and R('slS')(q)) or
    (q in WL and R('slF')(q) and any(R(c)(q) for c in LFD))))
need('i', sites[('P', 'sl', 'i')] + sites[('P', 'nsl', 'i')],
     lambda q: (R('iLtN')(q) and R('nV')(q)) or R('iTd2')(q))
need('fd', sites[('P', 'sl', 'fd')], lambda q: (R('fdLtN')(q) and R('nV')(q)) or
     (R('fdRa')(q) and R('raB')(q)) or (R('fdRb')(q) and R('rbB')(q)))
need('newfd', sites[('P', 'sl', 'newfd')], lambda q: R('newLtN')(q) and R('nV')(q))
need('oldfd', sites[('P', 'sl', 'oldfd')], lambda q: R('oldLtN')(q) and R('nV')(q))
_c0 = sites[('stor', 'nt', '.load')][0]
_c1 = min(p for p, i in enumerate(PROG) if p > _c0 and i.startswith('.xchg "_" (Ref.at "owner"'))
cpL = S([(_c0, _c1)])
need('nsl', sites[('P', 'nsl', 'i')], lambda q: R('cpNsl')(q) and R('ntNZ')(q) and q in cpL)
need('ns', sites[('P', 'ns', 'j')], lambda q: q in S(hN) and R('nsNZ')(q) and
     (q in zbody or R('gJ2')(q)))
need('os', sites[('P', 'os', 'j')], lambda q: q in WL and R('lGr')(q) and R('gOs')(q) and
     R('gJ2')(q))
need('tfdt', tfdt, lambda q: q in inFs or (q in WL and any(R(c)(q) for c in LFD)))
need('tsrc', sites[('stor', 'src', '.load')] + sites[('cap', 'src', '.load')],
     lambda q: q in WL and R('lSrc')(q))
need('pub', pubs, lambda q: R('lGr')(q) and R('gOs')(q))
need('td', [isTd], R('slF'))
need('rfdt', sites[('refs', 'fdt', '.load')] + sites[('refs', 'fdt', '.cas')], R('fdtPt'))
need('rsh', sites[('refs', 'fdt', '.fetchAdd')], lambda q: ev(CL['fdtSh'], q))

# ---- the module ----
O = []
w = O.append
w('-- Copyright 2026 Pebblebed Management Company, LLC.')
w('import files.fdg_cinv')
w('')
w('/-!')
w('# files/fdg_tso_data.lean')
w('')
w('Written by files/fdg_tso_regen.py from files/fdg.lean\'s text; do not')
w('edit. The windows of the growing descriptor table\'s footprint under')
w('x86-TSO, the pcs at which each protected word is accessed, and the')
w('ranges of the invariant\'s clauses files/fdg_tso.lean cites, each a')
w('Bool of an abstract pc (a pc of `progP`). What they are for is said')
w('in files/fdg_tso.lean.')
w('-/')
w('')
w('set_option warningAsError true')
w('-- A range of forty disjuncts is past the default search for its `Decidable`.')
w('set_option synthInstance.maxSize 100000')
w('set_option synthInstance.maxHeartbeats 0')
w('')
w('namespace Files.Fdg')
w('open Model')
w('')
w('namespace T')
w('')


def bdef(name, ps, doc):
    w(f'/-- {doc} -/')
    body = fm(ps)
    lines, cur = [], ''
    for part in body.split(' ∨ '):
        if len(cur) + len(part) > 88:
            lines.append(cur + ' ∨')
            cur = part
        else:
            cur = part if not cur else cur + ' ∨ ' + part
    lines.append(cur)
    w(f'def {name} (p : Nat) : Bool :=')
    w('  decide (' + ('\n          '.join(lines)) + ')')


bdef('inL', WL, 'A section of a table\'s lock, from the acquire\'s return to the release.')
bdef('inF', inFs, 'The last put\'s teardown, from its first load to the table\'s free.')
bdef('inA', S(inA), 'The allocator\'s three stores to the table it has claimed.')
bdef('hN', S(hN), 'A storage from the allocator in `ns`: from its zeroing to the\n'
     'claim of its table, its giving back, or the growth\'s publication.')
bdef('hN2', hN2, 'The allocator\'s way out with no table: `ns` is given back.')
bdef('hO', S(hO), 'The storage a growth replaced, in `os`, to its free.')
bdef('hS', [hS], 'The storage of a table being freed, in `sl`, at its free.')
bdef('isPub', pubs, 'A growth\'s store of the new storage into the table.')
bdef('isTd', [isTd], 'The teardown\'s store that takes the storage out of the table.')
bdef('inAs', sites[('stor', 'nt', '.store')], 'The allocator\'s store of a new table\'s storage.')
bdef('newPc', [p + 1 for p in sites[('refs', 'nt', '.store')]],
     'After the allocator\'s store of a new table\'s count.')
bdef('rNt', sites[('refs', 'nt', '.store')], 'The allocator\'s store of a new table\'s count.')
bdef('rSh', sites[('refs', 'fdt', '.fetchAdd')], 'The get\'s increment of a count.')
bdef('rPt', sites[('refs', 'fdt', '.load')] + sites[('refs', 'fdt', '.cas')],
     'The put\'s load and exchanges of a count.')
bdef('sSl', slsites, 'A storage\'s word named through `sl`.')
bdef('sSlI', sites[('P', 'sl', 'i')], '`sl[i]`.')
bdef('sSlFd', sites[('P', 'sl', 'fd')], '`sl[fd]`.')
bdef('sSlNew', sites[('P', 'sl', 'newfd')], '`sl[newfd]`.')
bdef('sSlOld', sites[('P', 'sl', 'oldfd')], '`sl[oldfd]`.')
bdef('sNslI', sites[('P', 'nsl', 'i')], '`nsl[i]`, the copy\'s new table.')
bdef('sNsJ', sites[('P', 'ns', 'j')], '`ns[j]`, the zeroing and the growth\'s copy.')
bdef('sOsJ', sites[('P', 'os', 'j')], '`os[j]`, the growth\'s reads of the old storage.')
bdef('tFdt', tfdt, '`fdt`\'s storage or size.')
bdef('tSrc', sites[('stor', 'src', '.load')] + sites[('cap', 'src', '.load')],
     '`src`\'s storage or size.')
bdef('tNtL', sites[('stor', 'nt', '.load')], 'The copy\'s load of its new table\'s storage.')
bdef('cpL', cpL, 'The copy, from that load to the release of the source.')
bdef('zB', zbody, '`zBody`\'s pcs.')
w('')
w('/-! The ranges of the clauses cited, each the clause\'s own antecedent. -/')
w('')
for n in USED:
    ante = CL[n].replace('c.pc', 'p')
    lines, cur = [], ''
    for part in ante.split(' ∨ '):
        if len(cur) + len(part) > 88:
            lines.append(cur + ' ∨')
            cur = part
        else:
            cur = part if not cur else cur + ' ∨ ' + part
    lines.append(cur)
    w(f'def r_{n} (p : Nat) : Bool :=')
    w('  decide (' + ('\n          '.join(lines)) + ')')
w('')
w('end T')
w('')
w('/-- A CPU inside a section holds the lock. -/')
w('theorem inL_holds {c : Cpu} (h : T.inL c.pc = true) : holdsL c := by')
w('  simp only [T.inL, decide_eq_true_eq] at h')
w('  rcases h with ' + ' | '.join(['h'] * len(rng(WL))))
owner = {}
for h, a, b in inL:
    for q in range(a, b + 1):
        owner[q] = h
for a, b in rng(WL):
    hs = set(owner[q] for q in range(a, b + 1))
    assert len(hs) == 1, (a, b, hs)
    h = hs.pop()
    w(f'  · exact hold_{h} (by unfold {h}; omega)')
w('')
w('/-- A storage the footprint has in `ns` is in its CPU\'s hand. -/')
def top_split(t):
    out, d, cur = [], 0, ''
    i = 0
    while i < len(t):
        ch = t[i]
        if ch == '(':
            d += 1
        elif ch == ')':
            d -= 1
        if d == 0 and t.startswith(' ∨ ', i):
            out.append(cur)
            cur = ''
            i += 3
            continue
        cur += ch
        i += 1
    out.append(cur)
    return out


_m = re.search(r'def sownN \(c : Cpu\) : Prop :=(.*\n(?:  .*\n)*)', SRC)
SOWN = top_split(' '.join(_m.group(1).split()))


def inj(k, body):
    if k == len(SOWN) - 1:
        return 'Or.inr (' * k + body + ')' * k
    return 'Or.inr (' * k + 'Or.inl ' + body + ')' * k


def pure_idx(a, b):
    for k, d in enumerate(SOWN):
        if 'c.l' in d:
            continue
        if all(ev(d, q) for q in range(a, b + 1)):
            return k
    raise SystemExit(f'sownN has no disjunct over {a}..{b}')


w('theorem hN_sownN {c : Cpu} (h : T.hN c.pc = true) : sownN c := by')
w('  simp only [T.hN, decide_eq_true_eq] at h')
w('  unfold sownN')
w('  rcases h with ' + ' | '.join(['h'] * len(rng(S(hN)))))
for a, b in rng(S(hN)):
    w('  · exact ' + inj(pure_idx(a, b), '(by omega)'))
w('')
w('/-- At the allocator\'s way out with no table, the same. -/')
w('theorem hN2_sownN {c : Cpu} (h : T.hN2 c.pc = true) (h0 : c.l "nt" = 0) : sownN c := by')
w('  simp only [T.hN2, decide_eq_true_eq] at h')
w('  unfold sownN')
w('  rcases h with ' + ' | '.join(['h'] * len(hN2)))
for q in sorted(hN2):
    ks = [k for k, d in enumerate(SOWN) if 'c.l "nt" = 0' in d and re.search(r'c\.pc = %d\b' % q, d)]
    assert len(ks) == 1, (q, ks)
    w('  · exact ' + inj(ks[0], '⟨by omega, h0⟩'))
w('')
w('end Files.Fdg')
text = '\n'.join(O) + '\n'

# ---- the kernel's evaluation of the check, in chunks ----
m = re.search(r'phiTable\.length = (\d+)', open(os.path.join(HERE, 'fdg_cinv.lean')).read())
NC = int(m.group(1))
K = []
k = K.append
k('-- Copyright 2026 Pebblebed Management Company, LLC.')
k('import files.fdg_tso_chk')
k('')
k('/-!')
k('# files/fdg_tso_key.lean')
k('')
k('Written by files/fdg_tso_regen.py; do not edit. The check of')
k('files/fdg_tso_chk.lean (`insCheck`) run by the kernel over the')
k(f'{NC} instructions of `progC`, a hundred a chunk, down the list')
k('with the pc map read from its trie (model/Trie.lean), and `key`,')
k('the check at any pc.')
k('-/')
k('')
k('set_option warningAsError true')
k('')
k('namespace Files.Fdg')
k('open Model')
k('')
chunks = [(lo, min(100, NC - lo)) for lo in range(0, NC, 100)]
for i, (lo, n) in enumerate(chunks):
    k('set_option maxRecDepth 100000 in')
    k(f'theorem tchk{i} : (List.range\' {lo} {n}).all chkAt = true := by chk_chunk')
k('')
k('set_option maxRecDepth 100000 in')
k('theorem key (pc : Nat) (ins : Instr) (hins : progC[pc]? = some ins) :')
k('    insCheck rmap.φ pc ins = true := by')
k('  rw [progC_eq] at hins')
k(f'  have hp : pc < {NC} := by')
k('    have := (List.getElem?_eq_some_iff.1 hins).1')
k(f'    have e : progCL.length = {NC} := by decide +kernel')
k('    omega')
k('  have hmem : ∀ lo len, lo ≤ pc → pc < lo + len → pc ∈ List.range\' lo len := fun lo len h1 h2 =>')
k('    List.mem_range\'_1.2 ⟨h1, h2⟩')
k('  have hc : chkAt pc = true := by')
for i, (lo, n) in enumerate(chunks[:-1]):
    k(f'    by_cases h{i} : pc < {lo + n}')
    k(f'    · exact List.all_eq_true.1 tchk{i} pc (hmem {lo} {n} (by omega) (by omega))')
lo, n = chunks[-1]
k(f'    · exact List.all_eq_true.1 tchk{len(chunks) - 1} pc (hmem {lo} {n} (by omega) (by omega))')
k('  simpa [chkAt, hins] using hc')
k('')
k('end Files.Fdg')
ktext = '\n'.join(K) + '\n'

path = os.path.join(HERE, 'fdg_tso_data.lean')
kpath = os.path.join(HERE, 'fdg_tso_key.lean')
if '--check' in sys.argv:
    ok = (os.path.exists(path) and open(path).read() == text and
          os.path.exists(kpath) and open(kpath).read() == ktext)
    sys.exit(0 if ok else 1)
open(path, 'w').write(text)
open(kpath, 'w').write(ktext)
print('wrote', path, len(O), 'lines and', kpath, len(K), 'lines;', N, 'pcs,', NC, 'concrete')
