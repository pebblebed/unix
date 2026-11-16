# Copyright 2026 Pebblebed Management Company, LLC.
# The first invariant of concurrency/lendlock.lean's listing as data
# (concurrency/lendlock_inv.lean; PLAN.md, "G8a"; HACKING.md, "Slow
# step theorems": the clauses carried).
#
# Two uses.
#
# 1. From the repository root, `python3 concurrency/lendlock_regen.py`
#    reads the clauses of `CpuOK` out of lendlock_inv.lean's text and
#    the listing out of lendlock.lean's, and writes
#    concurrency/lendlock_data.lean: each clause a `Cl` of
#    model/Clause.lean (its range a test of the pc, the locals and
#    the words its fact reads, the proof that it reads no more), the
#    structure tied to the list both ways, the roles as formulas, and
#    for every step the table does not take (`neutral`, below) the
#    kernel's check of which clauses it carries, the others excepted
#    by index. Lean proves each datum is the definition it was read
#    from, so this script is trusted for nothing: a clause misread
#    does not compile. `check` as an argument writes nothing and
#    fails if the file on disk is not what would be written.
#
# 2. concurrency/lendlock_sim.py with `inv` imports this module and
#    runs every clause, by its name here, after every step of its
#    runs (`check_inv`): the per-CPU clauses by `PY`, a Python
#    reading of each fact kept beside the Lean one, and the chain
#    locks' clauses. A clause is run there before it is proved.
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
INV = os.path.join(HERE, 'lendlock_inv.lean')
SRC = os.path.join(HERE, 'lendlock.lean')
OUT = os.path.join(HERE, 'lendlock_data.lean')
NLOCKS = 3
NPRIO = 4

# ---- the listing ----------------------------------------------------

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        head = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        return (head,) + tuple(args), i + 1
    if t.startswith('"'): return t[1:-1], i + 1
    if t.isdigit(): return int(t), i + 1
    return (t,), i + 1

def load_prog():
    text = open(SRC).read()
    text = text[text.index('theorem prog_eq'):text.index('theorem prog_storeKinds')]
    prog = []
    for line in text.splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = tokenize(m.group(1)); head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((head,) + tuple(args))
    return prog

def idef(ins):
    return ins[1] if ins[0] in ('.assign', '.load', '.fetchAdd', '.cas', '.xchg', '.choose') else None

def iwref(ins):
    if ins[0] == '.store': return ins[1][1]
    if ins[0] in ('.fetchAdd', '.cas', '.xchg'): return ins[2][1]
    return None

def succs(pc, ins):
    if ins[0] == '.br': return [pc + 1, ins[2]]
    if ins[0] == '.jmp': return [ins[1]]
    return [pc + 1]

# ---- the clauses, read from lendlock_inv.lean -----------------------

def split_arrow(t):
    """The text before and after the first `→` outside parentheses."""
    d = 0
    for i, ch in enumerate(t):
        if ch == '(': d += 1
        elif ch == ')': d -= 1
        elif ch == '→' and d == 0: return t[:i].strip(), t[i + 1:].strip()
    return None, t

def py_range(r):
    """A range of the pc, Lean's text, as a Python function."""
    e = r.replace('c.pc', 'p').replace('∧', ' and ').replace('∨', ' or ').replace('≤', '<=')
    e = re.sub(r'(?<![<>=!])=(?!=)', '==', e)
    return eval('lambda p: ' + e)

def load_clauses():
    text = open(INV).read()
    text = text[text.index('structure CpuOK'):text.index('/-- The chain locks')]
    text = re.sub(r'/--.*?-/', '', text, flags=re.S)
    body = text.split('where', 1)[1]
    fields = re.split(r'\n  (?=\w+ : )', '\n' + body.rstrip())
    out = []
    for f in fields:
        f = ' '.join(f.split())
        if not f: continue
        name, t = f.split(' : ', 1)
        rng, fact = split_arrow(t)
        if rng is None or not re.fullmatch(r'[\sc.p0-9≤∧∨=()]+', rng):
            rng, fact = None, t
        rd = sorted(set(re.findall(r'c\.l "(\w+)"', fact)))
        rw = sorted(set(re.findall(r'g "(\w+)"', fact)))
        out.append({'name': name, 'range': rng, 'fact': fact, 'rd': rd, 'rw': rw,
                    'R': py_range(rng) if rng else (lambda p: True)})
    return out

# ---- the facts again, for executions --------------------------------
# g(w, i) is the word, c the CPU's locals (c('x')), me its thread.

def _all(f): return all(f(y) for y in range(0, NLOCKS + 2))

def _stack(g, c, me, y):
    b = g('below', y)
    return (b < y and (b == 0 or g('owner', b) == me)
            and _all(lambda z: not (g('owner', z) == me and z < y) or z <= b))

PY = {
    'dead':     lambda g, c, me: False,
    'cur':      lambda g, c, me: g('current', me - 1) == me,
    'meId':     lambda g, c, me: c('me') == me - 1,
    'selfId':   lambda g, c, me: c('self') == me,
    'lChosen':  lambda g, c, me: c('l') < NLOCKS,
    'lRange':   lambda g, c, me: 1 <= c('l') <= NLOCKS,
    'lAbove':   lambda g, c, me: c('top') < c('l'),
    'topB':     lambda g, c, me: c('top') <= NLOCKS,
    'topOwned': lambda g, c, me: c('top') == 0 or g('owner', c('top')) == me,
    'topPos':   lambda g, c, me: c('top') != 0,
    'wonA':     lambda g, c, me: g('owner', c('l')) == me,
    'wonB':     lambda g, c, me: c('old') != 0 or g('owner', c('l')) == me,
    'pushed':   lambda g, c, me: g('below', c('l')) == c('top'),
    'gave':     lambda g, c, me: g('owner', c('l')) != me,
    'relL':     lambda g, c, me: c('l') == c('top') and c('l') != 0,
    'ownsA':    lambda g, c, me: _all(lambda y: g('owner', y) != me or y <= c('top')),
    'ownsB':    lambda g, c, me: _all(lambda y: g('owner', y) != me or y <= c('top') or y == c('l')),
    'ownsC':    lambda g, c, me: c('old') == 0 or _all(lambda y: g('owner', y) != me or y <= c('top')),
    'stackOK':  lambda g, c, me: _all(lambda y: not (g('owner', y) == me and y <= c('top'))
                                      or _stack(g, c, me, y)),
    'nbOK':     lambda g, c, me: (c('nb') < c('l') and (c('nb') == 0 or g('owner', c('nb')) == me)
                                  and _all(lambda z: not (g('owner', z) == me and z < c('l'))
                                           or z <= c('nb'))),
    'chB':      lambda g, c, me: c('b') == c('l'),
    'chHop':    lambda g, c, me: c('ch') == c('l2'),
    'hopNe':    lambda g, c, me: c('l2') != c('l'),
    'xNe':      lambda g, c, me: c('x') != c('l'),
    'chDrop':   lambda g, c, me: c('ch') == c('x'),
    'chOwn':    lambda g, c, me: c('ch') == c('l'),
    'flagOuter': lambda g, c, me: g('waiters', c('l')) == 1,
    'pChosen':  lambda g, c, me: c('p') < NPRIO,
    'baseB':    lambda g, c, me: g('base', me) < NPRIO,
    'bB':       lambda g, c, me: c('b') < NPRIO,
    'qB':       lambda g, c, me: c('q') < c('b'),
    'rB':       lambda g, c, me: c('r') < NPRIO,
    'pB':       lambda g, c, me: c('p') < NPRIO,
    'qP':       lambda g, c, me: c('q') < c('p'),
    'onB':      lambda g, c, me: all(g('on', t) <= NLOCKS for t in range(0, 10)),
    'l2B':      lambda g, c, me: c('l2') <= NLOCKS,
    'l2Pos':    lambda g, c, me: c('l2') != 0,
    'xB':       lambda g, c, me: 1 <= c('x') <= NLOCKS,
    'selfOff':  lambda g, c, me: c('self') == me,
}

# ---- the roles (lendlock_inv.lean's, by hand; `roles_text` checks) ---

outerP = lambda p: 30 <= p <= 33 or 37 <= p <= 218
relP = lambda p: 248 <= p <= 343
hopNewP = lambda p: 176 <= p <= 179 or 183 <= p <= 186 or 189 <= p <= 213
hopOldP = lambda p: p == 214 or 82 <= p <= 90 or 95 <= p <= 162
waitP = lambda p: 25 <= p <= 29 or 171 <= p <= 175 or 243 <= p <= 247
freshP = lambda p: p in (26, 29, 172, 175, 244, 247)
hopP = lambda p: 168 <= p <= 188
ROLES = {'outerP': outerP, 'relP': relP, 'hopNewP': hopNewP, 'hopOldP': hopOldP,
         'waitP': waitP, 'freshP': freshP, 'hopP': hopP}

def roles_text():
    """The ranges above are the abbreviations of lendlock_inv.lean."""
    text = open(INV).read()
    for name, f in ROLES.items():
        m = re.search(r'abbrev ' + name + r' \(p : Nat\) : Prop :=\s*(.*?)\n\n', text, re.S)
        assert m, name
        h = py_range(' '.join(m.group(1).split()).replace('p', 'c.pc'))
        for p in range(360): assert bool(h(p)) == bool(f(p)), (name, p)

def holds(c):
    """The chains CPU `c` (a simulator's record) holds."""
    p, l = c['pc'], c['l']
    out = set()
    if outerP(p) or relP(p): out.add(l.get('l', 0))
    if hopNewP(p): out.add(l.get('l2', 0))
    if hopOldP(p) and l.get('x', 0) != l.get('l', 0): out.add(l.get('x', 0))
    return out

def wch(c): return c['l'].get('ch' if hopP(c['pc']) else 'b', 0)

def check_inv(s, n, CL, stats=None):
    """Every clause of the invariant, of a simulator's state; the name
    of the first that fails, or None."""
    gd = s['g']; g = lambda w, i: gd.get((w, i), 0)
    for k in range(n):
        c = s['cpu'][k]; loc = c['l']; cl = lambda x: loc.get(x, 0)
        if c['id'] != k: return 'ids'
        for d in CL:
            if d['R'](c['pc']) and not PY[d['name']](g, cl, k + 1):
                return f'{d["name"]} (cpu {k}, pc {c["pc"]})'
    H = [holds(c) for c in s['cpu'][:n]]
    for b in range(0, NLOCKS + 2):
        if g('lk_owner', b) > g('lk_next', b): return 'Chains.le'
        hs = [k for k in range(n) if b in H[k]]
        if len(hs) > 1: return f'Chains.one (chain {b}: {hs})'
        if hs and not g('lk_owner', b) < g('lk_next', b): return 'Chains.held'
    W = [k for k in range(n) if waitP(s['cpu'][k]['pc'])]
    for k in W:
        c = s['cpu'][k]; b = wch(c); tk = c['l'].get('tk', 0)
        if not (g('lk_owner', b) <= tk < g('lk_next', b)): return f'Chains.tk (cpu {k})'
        for k2 in W:
            c2 = s['cpu'][k2]
            if k2 != k and wch(c2) == b and c2['l'].get('tk', 0) == tk: return 'Chains.tkU'
        if any(b in H[j] for j in range(n)) and tk == g('lk_owner', b): return f'Chains.tkNot (cpu {k})'
    for k in range(n):
        c = s['cpu'][k]
        if freshP(c['pc']) and c['l'].get('sv', 0) > g('lk_owner', wch(c)): return 'Chains.sv'
    return None

# ---- which clauses a step carries -----------------------------------

SIX = ('owner', 'below', 'current', 'waiters', 'lk_owner', 'lk_next', 'base', 'on')

def excepted(CL, p, q, x, w):
    """Indices of the clauses `Cl.ok p q x w` refuses."""
    out = []
    for i, d in enumerate(CL):
        R = d['R']
        ok = (not R(q)) or (R(p) and x not in d['rd'] and w not in d['rw'])
        if not ok: out.append(i)
    return out

def roles_ok(p, q, x):
    """The Python reading of `rolesOK`, below."""
    def part(P, rd): return (not P(q)) or (P(p) and x not in rd)
    h = part(lambda r: outerP(r) or relP(r), ['l']) and part(hopNewP, ['l2']) and \
        part(hopOldP, ['x', 'l'])
    w = (not waitP(q)) or (waitP(p) and hopP(p) == hopP(q) and x not in ('tk', 'ch', 'b'))
    f = (not freshP(q)) or (freshP(p) and hopP(p) == hopP(q) and x not in ('sv', 'ch', 'b'))
    return h and w and f

def neutral(CL, p, ins):
    x, w = idef(ins), iwref(ins)
    if w in SIX: return False
    return all(not excepted(CL, p, q, x, None) and roles_ok(p, q, x) for q in succs(p, ins))

# ---- the Lean ---------------------------------------------------------

def lean_range(r, v):
    return r.replace('c.pc', v)

def opt(x): return 'none' if x is None else f'(some "{x}")'

def emit():
    CL = load_clauses(); PROG = load_prog()
    assert [d['name'] for d in CL] == list(PY), 'PY and CpuOK differ'
    roles_text()
    o = []
    o.append('''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by concurrency/lendlock_regen.py from
-- concurrency/lendlock_inv.lean's text; edit the script, not this
-- file.
import concurrency.lendlock_inv
import model.Clause

/-!
# concurrency/lendlock_data.lean

concurrency/lendlock_inv.lean's `CpuOK` as data (model/Clause.lean):
each clause a `Cl`, the list `cpuCl`, the structure tied to it both
ways (`CpuOK.all`, `CpuOK.of_all`), the carry lemma of this
invariant, `Holds` as a formula, and the kernel's check of every
step the table of concurrency/lendlock_step.lean does not take:
`ck_p_q` says which clauses the step from `p` to `q` carries, the
others excepted by index, and the step's case proves those; `rk_p_q`,
where there is one, that the step gains its CPU no role (`rolesOK`).
-/

set_option warningAsError true
-- The frame proofs carry one simp set whatever the fact reads.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

/-! ## The clauses -/
''')
    for i, d in enumerate(CL):
        rng = f'fun p => {lean_range(d["range"], "p")}' if d['range'] else 'fun _ => True'
        rd = ', '.join(f'"{x}"' for x in d['rd']); rw = ', '.join(f'"{x}"' for x in d['rw'])
        simps = [f'hg "{w}" (by simp)' for w in d['rw']] + [f'hl "{x}" (by simp)' for x in d['rd']] + ['hid']
        prf = (f'by\n     simpa only [{", ".join(simps)}] using h'
               if d['rd'] or d['rw'] or 'c.id' in d['fact'] else 'h')
        o.append(f'def C_{d["name"]} : Cl :=\n'
                 f'  ⟨.pc ({rng}) (fun _ => inferInstance), [{rd}], [{rw}],\n'
                 f'   fun g c => {d["fact"]},\n'
                 f'   fun g g\' c c\' hg hl hid h => {prf}⟩\n')
    o.append('def cpuCl : List Cl :=\n  [' + ',\n   '.join(
        ', '.join('C_' + d['name'] for d in CL[j:j + 6]) for j in range(0, len(CL), 6)) + ']\n')
    for i, d in enumerate(CL):
        a = lean_range(d['range'], 'c.pc') if d['range'] else 'True'
        o.append(f'theorem ob_{d["name"]} (g : Store) (c : Cpu) :\n'
                 f'    OblAt g c cpuCl {i} = (({a}) → {d["fact"]}) := rfl\n')
    al = ', '.join((f'h.{d["name"]}' if d['range'] else f'fun _ => h.{d["name"]}') for d in CL)
    o.append('theorem CpuOK.all {g : Store} {c : Cpu} (h : CpuOK g c) : AllCl g c cpuCl :=\n'
             f'  ⟨{al}, trivial⟩\n'.replace(', ', ',\n   '))
    names = ', '.join(f'a{i}' for i in range(len(CL)))
    back = ', '.join((f'a{i}' if d['range'] else f'a{i} trivial') for i, d in enumerate(CL))
    o.append('theorem CpuOK.of_all {g : Store} {c : Cpu} (h : AllCl g c cpuCl) : CpuOK g c := by\n'
             f'  obtain ⟨{names}, _⟩ := h\n'.replace(', a', ',\n    a') +
             f'  exact ⟨{back}⟩\n'.replace(', a', ',\n    a'))
    o.append('''/-- The clauses a step cannot change are carried; the ones excepted
are what is left to prove. -/
theorem CpuOK.carry {g g' : Store} {c c' : Cpu} {p q : Nat} {x w : Option String}
    {ex : List Nat} (hk : carryOK p q x w ex 0 cpuCl = true) (h : CpuOK g c)
    (hp : c.pc = p) (hq : c'.pc = q) (hg : ∀ u, w ≠ some u → g' u = g u)
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (hex : Obls g' c' cpuCl ex) : CpuOK g' c' :=
  CpuOK.of_all (AllCl.carry ex cpuCl h.all hp hq hg hl hid hk hex)

/-! ## `Holds`, a formula (the parameter is the chain) -/

def HoldsF : Fm :=
  .or (.and (.or (.pc (fun p => outerP p) (fun _ => inferInstance))
                 (.pc (fun p => relP p) (fun _ => inferInstance)))
            (.loc ["l"] (fun t c => t = c.l "l")
              (fun _ c c' hl hid => by simp only [hl "l" (by simp)])))
      (.or (.and (.pc (fun p => hopNewP p) (fun _ => inferInstance))
                 (.loc ["l2"] (fun t c => t = c.l "l2")
                   (fun _ c c' hl hid => by simp only [hl "l2" (by simp)])))
           (.and (.pc (fun p => hopOldP p) (fun _ => inferInstance))
                 (.loc ["x", "l"] (fun t c => c.l "x" ≠ c.l "l" ∧ t = c.l "x")
                   (fun _ c c' hl hid => by
                     simp only [hl "x" (by simp), hl "l" (by simp)]))))

theorem Holds_fm (c : Cpu) (b : Nat) : HoldsF.eval b c = Holds c b := rfl

/-- The step from `p` to `q`, assigning `x`, gains its CPU no chain,
no ticket and no fresh read: what it holds at `q` it held at `p`
with the locals that name it unassigned, and likewise what it waits
for and what it has read. -/
def rolesOK (p q : Nat) (x : Option String) : Bool :=
  HoldsF.imp p q x &&
  (!decide (waitP q) ||
    (decide (waitP p) && (decide (hopP p) == decide (hopP q)) && notIn x ["tk", "ch", "b"])) &&
  (!decide (freshP q) ||
    (decide (freshP p) && (decide (hopP p) == decide (hopP q)) && notIn x ["sv", "ch", "b"]))

/-! ## The steps the table does not take, checked -/
''')
    npc = 0
    for p, ins in enumerate(PROG):
        if neutral(CL, p, ins): continue
        npc += 1
        x, w = idef(ins), iwref(ins)
        for q in dict.fromkeys(succs(p, ins)):
            ex = excepted(CL, p, q, x, w)
            names = ', '.join(CL[i]['name'] for i in ex) or 'none'
            o.append(f'/-- {p} to {q}; excepted: {names}. -/\n'
                     f'theorem ck_{p}_{q} : carryOK {p} {q} {opt(x)} {opt(w)} {ex} 0 cpuCl = true := by\n'
                     f'  decide +kernel\n')
            if roles_ok(p, q, x):
                o.append(f'theorem rk_{p}_{q} : rolesOK {p} {q} {opt(x)} = true := by decide +kernel\n')
    named = [p for p, ins in enumerate(PROG) if not neutral(CL, p, ins)]
    o.append('/-- The pcs the table does not take: a case each in\n'
             'concurrency/lendlock_step.lean. -/\n'
             'def namedPcs : List Nat :=\n  [' + ',\n   '.join(
                 ', '.join(str(p) for p in named[j:j + 14]) for j in range(0, len(named), 14)) + ']\n')
    o.append('end Concurrency.LendLock\n')
    return '\n'.join(o), named, CL, PROG

if __name__ == '__main__':
    text, named, CL, PROG = emit()
    if 'check' in sys.argv[1:]:
        if open(OUT).read() != text:
            print('concurrency/lendlock_data.lean is not what lendlock_regen.py writes'); sys.exit(1)
        print('concurrency/lendlock_data.lean matches lendlock_inv.lean')
    else:
        open(OUT, 'w').write(text)
        print(f'{len(CL)} clauses, {len(PROG)} instructions, {len(named)} by name: {named}')
        if 'show' in sys.argv[1:]:
            for p in named:
                ins = PROG[p]; x, w = idef(ins), iwref(ins)
                for q in dict.fromkeys(succs(p, ins)):
                    ex = [CL[i]['name'] for i in excepted(CL, p, q, x, w)]
                    print(f'  {p} -> {q}  {ins}\n      ex {ex} roles {roles_ok(p, q, x)}')
