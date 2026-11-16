# Copyright 2026 Pebblebed Management Company, LLC.
# Regenerate the simulation of files/fdg.lean's physical program onto
# its logical one, pc by pc (PLAN.md, c26), from the repository root:
#   python3 files/fdg_vregen.py
# writes files/fdg_v1.lean to fdg_v7.lean: at every pc, `Inv2` is kept
# by the logical program's step and `Rel` by the two programs' steps
# together (files/fdg_vstep.lean has the lemmas, a kind of
# instruction each). The kind is found from the two texts:
#
#   the same instruction, no table's or storage's word, no successor
#     inside a scan or a copy   the kernel's check (`rel_gen_at`)
#   the same, a successor inside one       `rel_gen`, the progress by
#                                          `agr_mono`
#   a table's word against its storage's   `rel_load`, `rel_store`,
#                                          the storage and the size
#                                          from the clauses in force
#   a store to a storage in hand           `rel_pstore`
#   a table's storage, a table's size      `rel_stor`, `rel_cap`
#
# `python3 files/fdg_vregen.py --one FILE pc...` writes each pc as a
# theorem of its own, to work on one that fails.
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, '.')
from model.clause_gen import read_prog

SRC = open('files/fdg.lean').read()
A = read_prog(SRC, 'progAL')
P = read_prog(SRC, 'progPL')
N = len(A)
assert N == len(P) == 1251
W = 30

def lit(ins):
    return f'(.{ins[0]} {ins[1]})'

def guard(name):
    return re.search(r'\n  ' + name + r' : (.*?)→', SRC, re.S).group(1)

def covers(name, p):
    g = guard(name)
    rs = re.findall(r'\((\d+) ≤ c\.pc ∧ c\.pc ≤ (\d+)\)', g)
    es = re.findall(r'c\.pc = (\d+)', g)
    return any(int(a) <= p <= int(b) for a, b in rs) or str(p) in es

def role(name):
    m = re.search(r'\ndef ' + name + r' \(c : Cpu\) : Prop :=(.*?)\n(?:/--|def |\n)', SRC, re.S)
    g = m.group(1)
    rs = re.findall(r'\((\d+) ≤ c\.pc ∧ c\.pc ≤ (\d+)\)', g)
    es = re.findall(r'c\.pc = (\d+)', g)
    out = set(int(x) for x in es)
    for a, b in rs:
        out |= set(range(int(a), int(b) + 1))
    return out

ZONE = role('zFull') | role('cpyWin') | role('zLoop')
ZFULL, CPY, ZBODY = role('zFull'), role('cpyWin'), role('zBody')

def succs(p):
    k, r = A[p]
    if k == 'br':
        return [p + 1, int(r.rsplit(' ', 1)[1])]
    if k == 'jmp':
        return [int(r)]
    return [p + 1]

G = '(by simp [hp])'
def at(prog, ins):
    return f'(show {prog}[(s.cpu k).pc]? = some {lit(ins)} from by rw [{prog}_eq, hp]; decide +kernel)'

LW = {'slot': 'pslot', 'cloex': 'pclx', 'resv': 'prsv'}
CH = {'slot': '(Or.inl ⟨rfl, rfl⟩)', 'cloex': '(Or.inr (Or.inl ⟨rfl, rfl⟩))', 'resv': '(Or.inr (Or.inr ⟨rfl, rfl⟩))'}
PW = {'pslot': '(Or.inl rfl)', 'pclx': '(Or.inr (Or.inl rfl))', 'prsv': '(Or.inr (Or.inr rfl))'}

def parts(ins):
    """word, table (or storage) local, index local of a slot's ref."""
    m = re.search(r'Ref\.at "(\w+)" \(\.add \(\.mul \(\.var "(\w+)"\) \(\.sym "FD_MAX" 1024\)\) \(\.var "(\w+)"\)\)\)', ins[1])
    return m.group(1), m.group(2), m.group(3)

# whose reserved slot `fd` is, at a commit or a giving back
FDR = sorted(p for p in range(N) if A[p][0] == 'assign' and A[p][1].startswith('"fd" (.var "r'))
def owner(p):
    q = max(x for x in FDR if x < p)
    return 'rb' if '"rb"' in A[q][1] else 'ra'
def fdlt(p):
    l = owner(p)
    return (f'(by have a := (h.loc k).fdR{l[1]} {G}; have b := (h.loc k).{l}B {G}; omega)')
def own(p):
    l = owner(p)
    return f'h.resv_own k (held_{l} {G} ((h.loc k).{l}B {G}) ((h.loc k).fdR{l[1]} {G}))'

def facts(p):
    """For a table's word at p: (t, j, x, hj, hst, hx, hcap, stake)."""
    lw, T, I = parts(A[p])
    _, X, _ = parts(P[p])
    c = lambda y: f'((s.cpu k).l "{y}")'
    if T == 'src':
        return (c(T), c(I), c(X),
                f'(by have a := (h.loc k).iLtN {G}; have b := (h.loc k).nV {G}; omega)',
                f'((h.glob k).slS {G})', f'((h.loc k).slNZ {G})',
                f'(by rw [(h.glob k).capS {G}]; exact (h.loc k).iLtN {G})',
                f'(st_slS (h.loc k) {G})')
    if T == 'nt':
        cp = f'((h.glob k).cpCap ⟨by simp [hp], (h.loc k).ntNZ {G}⟩)'
        return (c(T), c(I), c(X),
                f'(by have a := (h.loc k).iLtN {G}; have b := (h.loc k).nV {G}; omega)',
                f'((h.glob k).cpNsl {G}).1', f'((h.glob k).cpNsl {G}).2',
                f'(by have a := {cp}.1; have b := (h.loc k).iLtN {G}; omega)',
                f'(stake_copy ⟨by simp [hp], (h.loc k).ntNZ {G}⟩)')
    assert T == 'fdt', (p, T)
    st = f'(st_slF (h.loc k) {G})'
    if X == 'os':
        return (c(T), c(I), c(X), f'(by have a := (h.loc k).gJ2 {G}; omega)',
                f'((h.glob k).gOs {G}).1', f'((h.glob k).gOs {G}).2',
                f'(by rw [(h.glob k).gCap {G}]; exact (h.loc k).gJ2 {G})', st)
    assert X == 'sl', (p, X)
    hst, hx = f'((h.glob k).slF {G})', f'((h.loc k).slNZ {G})'
    lt = {'i': 'iLtN', 'fd': 'fdLtN', 'newfd': 'newLtN', 'oldfd': 'oldLtN'}[I]
    if covers('capF', p) and covers(lt, p):
        return (c(T), c(I), c(X),
                f'(by have a := (h.loc k).{lt} {G}; have b := (h.loc k).nV {G}; omega)', hst, hx,
                f'(by rw [(h.glob k).capF {G}]; exact (h.loc k).{lt} {G})', st)
    assert I == 'fd', p
    if covers('cmCap', p):
        return (c(T), c(I), c(X), fdlt(p), hst, hx, f'((h.glob k).cmCap {G})', st)
    if covers('cmCap2', p):
        return (c(T), c(I), c(X), fdlt(p), hst, hx, f'((h.glob k).cmCap2 {G})', st)
    # a reserved slot's mark, cleared: the slot is below the size
    return (c(T), c(I), c(X), fdlt(p), hst, hx, f'(h.resv_cap {fdlt(p)} (by rw [{own(p)}]; decide))', st)

def inv2(p):
    k, r = A[p]
    if k == 'store' and r.startswith('(Ref.at "cloex"'):
        t, j, x, hj, hst, hx, hcap, _ = facts(p)
        zero = r.endswith('(.lit 0)')
        hv = '(Or.inl rfl)' if zero else f'(Or.inr ⟨by rw [{hst}]; exact {hx}, {hcap}⟩)'
        return f'exact inv2_clx h2 {at("progA", A[p])} (t := {t}) (j := {j}) rfl {hj} {hv}'
    if k == 'store' and r.startswith('(Ref.at "stor"'):
        if r.endswith('(.lit 0)'):
            hv = (f'(fun _ => tear_clx h2 (t := (s.cpu k).l "fdt") (i := (s.cpu k).l "i") (by rw [(h.glob k).capF {G}]; exact (h.loc k).iTd3 {G}) '
                  f'((h.glob k).tdZeroC {G}))')
        else:
            hv = f'(fun e => absurd e ((h.loc k).nsNZ {G}))'
        return f'exact inv2_stor h2 {at("progA", A[p])} {hv}'
    if k == 'store' and r.startswith('(Ref.at "cap"'):
        if '"nt"' in r:
            hv = f'(fun j _ hj => h2.storZc _ j ((h.glob k).alStor0 {G}) hj)'
        else:
            hv = '(fun j h1 h3 => absurd h3 (Nat.not_lt.2 h1))'
        return f'exact inv2_cap h2 {at("progA", A[p])} {hv}'
    return 'exact inv2_gen_at h2 k v hp (by decide +kernel)'

def rel(p):
    k, r = A[p]
    a, b = at('progA', A[p]), at('progP', P[p])
    if A[p] != P[p]:
        lw = parts(A[p])[0]
        t, j, x, hj, hst, hx, hcap, st = facts(p)
        if k == 'load':
            return [f'refine rel_load r {a} {b} (r.rd {CH[lw]} (t := {t}) (j := {j}) (x := {x}) {hj} {hst} {hx} {hcap}) ?_',
                    'agr_mono hp']
        assert k == 'store'
        return [f'refine rel_store h r {a} {b} {CH[lw]} (t := {t}) (j := {j}) (x := {x}) rfl rfl {hj} {hst} {hx} '
                f'(Or.inl {hcap}) {st} ?_',
                'agr_none hp']
    m = k == 'store' and re.match(r'\(Ref\.at "(pslot|pclx|prsv)"', r)
    if m:
        hj = (f'((h.loc k).zJ2 (by simp [zBody, hp]))' if p in ZBODY else f'(by have a := (h.loc k).gJ2 {G}; omega)')
        hso = f'⟨(h.loc k).nsNZ {G}, Or.inl ⟨by simp [sownN, hp], rfl⟩⟩'
        return [f'refine rel_pstore h r {a} {b} {PW[m.group(1)]} (j := (s.cpu k).l "j") rfl {hj} {hso} ?_',
                'agr_step hp']
    if k == 'store' and r.startswith('(Ref.at "stor"'):
        if r.endswith('(.lit 0)'):
            hT = (f'(hT_tear h h2 k (by simp [tearing, hp]) (by simp [heldR, hp]) '
                  f'(by have a := (h.loc k).fdtPt {G}; have b := (h.loc k).ptNZ {G}; omega) '
                  f'(by rw [(h.glob k).capF {G}]; exact (h.loc k).iTd3 {G}) ((h.glob k).tdZero {G}) ((h.glob k).tdZeroC {G}))')
        elif '"nt"' in r:
            hT = (f'(hT_alloc h h2 r k (by simp [allocWin, hp]) ((h.glob k).alStor0 {G}) (by simp [heldR, hp]) '
                  f'(by simp [zFull, hp]) ((h.loc k).nsNZ {G}))')
        else:
            hT = (f'(hT_grow h h2 r k (by simp [cpyWin, hp]) ((h.loc k).nsNZ {G}) ((h.glob k).gCap {G}) '
                  f'(fun x hx => (h.glob k).cAll {G} x (by rw [(h.loc k).gJ3 {G}]; exact hx)))')
        return [f'refine rel_stor r {a} {b} {hT} ?_', 'agr_keep hp']
    if k == 'store' and r.startswith('(Ref.at "cap"'):
        if '"nt"' in r:
            hT = (f'(hT_alloc_cap h h2 k (by simp [allocWin, hp]) ((h.glob k).alStor0 {G}) (by simp [heldR, hp]) _)')
        else:
            hT = (f'(hT_grow_cap h h2 r k (by simp [cpyWin, hp]) ((h.loc k).nsNZ {G}) '
                  f'((h.glob k).pbNs (by simp [pubWin, hp])) ((h.glob k).gCap {G}))')
        return [f'refine rel_cap r {a} {b} {hT} ?_', 'agr_keep hp']
    if not any(q in ZONE for q in succs(p)):
        return ['exact rel_gen_at r hp (by decide +kernel)']
    return [f'refine rel_gen r {a} {b} (by decide) ?_', 'agr_mono hp']

def close(p):
    rl = rel(p)
    return [f'  · refine ⟨?_, ?_⟩   -- {p}', f'    · {inv2(p)}', f'    · {rl[0]}'] + ['      ' + l for l in rl[1:]]

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/fdg_vregen.py; edit the script, not this file.
import files.fdg_vstep

/-! The physical program's step against the logical's, pcs {a} to {b}. -/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- A window of pcs the kernel's check closes names no clause.
set_option linter.unusedVariables false

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {{n : Nat}}

'''

STMT = ('    Inv2 (step progA s k v) ∧ Rel (step progP (withG s gp) k v) (step progA s k v) := by')

def window(w):
    lo, hi = W * w, min(W * w + W, N)
    out = ['set_option maxHeartbeats 4000000 in', 'set_option maxRecDepth 100000 in']
    hyp = ('' if lo == 0 else f' (hlo : {lo} ≤ (s.cpu k).pc)') + ('' if hi == N else f' (hhi : (s.cpu k).pc < {hi})')
    out.append(f'theorem vstep_w{w} (gp : Store) (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (h2 : Inv2 s) '
               f'(r : RG gp s){hyp} :')
    out.append(STMT)
    if lo == 0:
        out.append(f'  pc_cases (s.cpu k).pc : {hi} with hp')
    else:
        out.append(f'  pc_cases (s.cpu k).pc : {lo} .. {hi} with hp')
        out.append('  · omega')
    for p in range(lo, hi):
        out += close(p)
    if hi != N:
        out.append('  · omega')
    else:
        out.append('  · refine vstep_none h2 r ?_ ?_')
        out.append('    · rw [progA_eq, progAL]; apply List.getElem?_eq_none; simp; omega')
        out.append('    · rw [progP_eq, progPL]; apply List.getElem?_eq_none; simp; omega')
    return '\n'.join(out) + '\n'

def one(p):
    ls = close(p)
    body = ['  ' + ls[0][4:]] + [l[2:] for l in ls[1:]]
    return ('set_option maxHeartbeats 4000000 in\nset_option linter.unusedVariables false in\n'
            f'theorem one_{p} (gp : Store) (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (h2 : Inv2 s) '
            f'(r : RG gp s) (hp : (s.cpu k).pc = {p}) :\n' + STMT + '\n' + '\n'.join(body) + '\n')

NW = (N + W - 1) // W
MODS = [(m + 1, range(6 * m, min(6 * m + 6, NW))) for m in range((NW + 5) // 6)]

if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[1] == '--one':
        open(sys.argv[2], 'w').write(HEAD.format(a=0, b=0) + '\n'.join(one(int(p)) for p in sys.argv[3:])
                                     + '\nend Files.Fdg\n')
        sys.exit(0)
    for m, ws in MODS:
        text = (HEAD.format(a=W * ws[0], b=min(W * ws[-1] + W, N) - 1) + '\n'.join(window(w) for w in ws)
                + '\nend Files.Fdg\n')
        open(f'files/fdg_v{m}.lean', 'w').write(text)
