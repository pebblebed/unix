# Copyright 2026 Pebblebed Management Company, LLC.
"""scheduler/runqueue3_mkstep.py: the mechanical text of the run
queue's third family (scheduler/runqueue3.lean; PLAN.md, G8o).

    python3 scheduler/runqueue3_mkstep.py map       the map of pcs
    python3 scheduler/runqueue3_mkstep.py clauses   CpuOK and cpuOK_iff
    python3 scheduler/runqueue3_mkstep.py eq PC     a step's equation
    python3 scheduler/runqueue3_mkstep.py loc       runqueue3_loc.lean

`map` prints, for each pc of runqueue2.lean's listing, the pc of the
same instruction in runqueue3.lean's (`O2N`), and the pcs that are
new. The second family's 5 and 116 (the test's choice of a level),
45, 58 and 137 (the stores of qof in the removal and the insert) have
no image. `clauses` prints the structure `CpuOK` of
runqueue3_inv.lean and the lemma `cpuOK_iff` of runqueue3_lem.lean
from one list, so the two cannot drift. `eq` prints the equation
`step prog s k v = ...` of one pc, as the step modules write it,
and `loc` the module of the steps that write no global word, read
from the listing: a pc in `HAND` is left to the module's hand-written
part.
"""
import os, re, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

def o2n(o):
    if o <= 4: return o
    if o in (5, 45, 58, 116, 137): return None
    if 6 <= o <= 9: return o + 68
    if o == 10: return 78
    if 11 <= o <= 25: return o + 68
    if 26 <= o <= 44: return o + 80
    if 46 <= o <= 57: return o + 79
    if 59 <= o <= 63: return o + 78
    if 64 <= o <= 68: return o - 57
    if 69 <= o <= 72: return o - 55
    if 73 <= o <= 110: return o - 55
    if o in (111, 112): return o - 54
    if o == 113: return 61
    if o == 114: return 62
    if o == 115: return 142
    if 117 <= o <= 124: return o + 26
    if 125 <= o <= 136: return o + 39
    if 138 <= o <= 143: return o + 38
    raise ValueError(o)

def shift(pc):
    "the listing before the count and the mark (PEB-1099's S6) to this one"
    if pc is None or pc <= 136: return pc
    return pc + 6 if pc <= 139 else pc + 9

O2N = {o: shift(o2n(o)) for o in range(144)}

# (name, when, what); `l x` is `c.l "x"`, `G w i` is `g "w" (i)`.
def R(a, b): return f'({a} ≤ c.pc ∧ c.pc ≤ {b})'
def P(*xs): return ' ∨ '.join(f'c.pc = {x}' for x in xs)
t, q, p, i_, lv, nx, pv = ('c.l "t"', 'c.l "q"', 'c.l "p"', 'c.l "i"', 'c.l "lv"', 'c.l "nx"', 'c.l "pv"')
CLAUSES = [
  ('t4', P(4, 9), f'{t} < NTHREADS'),
  ('t5', f'c.pc = 5 ∨ c.pc = 6 ∨ {R(10, 17)} ∨ {R(64, 150)}', f'1 ≤ {t}'),
  ('t63', 'c.pc = 63 ∧ 1 < c.l "mode"', f'1 ≤ {t}'),
  ('mode3', f'{P(6, 15, 17, 55, 59, 61, 63)} ∨ {R(64, 70)}', 'c.l "mode" ≤ 3'),
  ('m17', P(15, 17), 'c.l "mode" ≤ 1'),
  ('m6', 'c.pc = 6', 'c.l "mode" = 2'),
  ('m55', 'c.pc = 55', 'c.l "mode" = 1'),
  ('m59', 'c.pc = 59', 'c.l "mode" = 0'),
  ('m64', R(64, 70), '2 ≤ c.l "mode"'),
  ('selfM', 'c.pc = 71', 'c.l "self" + 2 = c.l "mode" ∧ c.l "mode" ≤ 3'),
  ('self1', P(72, 73), 'c.l "self" = 1'),
  ('self0', R(74, 148), 'c.l "self" = 0'),
  ('selfB', 'c.pc = 149', 'c.l "self" ≤ 1'),
  ('mode150', 'c.pc = 150', 'c.l "mode" ≤ 1'),
  ('bp13', 'c.pc = 13', 'c.l "bp" < NPRIO'),
  ('plB', P(66, 67, 69), 'c.l "pl" < NPRIO'),
  ('pRq', f'c.pc = 101 ∨ {R(106, 145)}', f'{p} < NPRIO'),
  ('t151', f'({P(63, 151)}) ∧ c.l "mode" = 1', f'{t} ≠ 0'),
  ('tEnq', R(152, 185), f'{t} ≠ 0'),
  ('tRun', R(51, 61), f'{t} ≠ 0'),
  ('on88', f'c.pc = 88 ∧ c.l "on" = {q} + 1', f'g "qof" ({t}) = {q} + 1'),
  ('ofRq', f'{R(94, 108)} ∨ {R(113, 143)}', f'g "qof" ({t}) = {q} + 1'),
  ('ofEnq', R(161, 185), f'g "qof" ({t}) = {q} + 1'),
  ('bsB', f'{R(95, 105)} ∨ {R(162, 172)}', 'c.l "bs" < NPRIO'),
  ('sqB', f'{R(97, 100)} ∨ c.pc = 103 ∨ {R(164, 167)} ∨ c.pc = 170', 'c.l "sq" < c.l "bs"'),
  ('lv107', P(107, 114), f'{lv} = g "qlv" ({t})'),
  ('same', 'c.pc = 108', f'g "qlv" ({t}) = {p}'),
  ('iRm', R(115, 124), f'{i_} = {q} * NPRIO + {lv} ∧ {lv} < NPRIO'),
  ('inRm', f'{R(115, 118)} ∨ c.pc = 120', f'{t} ∈ Q ({i_})'),
  ('pvRm', f'{R(116, 118)} ∨ c.pc = 120', f'{pv} = g "qprev" ({t})'),
  ('nxRm', P(117, 118, 120), f'{nx} = g "qnext" ({t})'),
  ('pv118', 'c.pc = 118', f'{pv} = 0'),
  ('pv120', 'c.pc = 120', f'{pv} ≠ 0'),
  ('gap', P(119, 121, 122, 124), f'Gap (Q ({i_})) ({pv}) ({nx})'),
  ('nx122', 'c.pc = 122', f'{nx} = 0'),
  ('nx124', 'c.pc = 124', f'{nx} ≠ 0'),
  ('p27', 'c.pc = 27', f'{p} = 0'),
  ('s21', P(28, 36), 'notFound g c ∨ found g c'),
  ('s22', 'c.pc = 29', f'notFound g c ∧ {p} < NPRIO'),
  ('s23', 'c.pc = 30', f'notFound g c ∧ {p} < NPRIO ∧ {i_} = {q} * NPRIO + {p}'),
  ('s24', P(31, 32), f'{p} < NPRIO ∧ {i_} = {q} * NPRIO + {p} ∧ g "qhead" ({i_}) = {t} ∧ emptyBelow g ({q}) ({p})'),
  ('s25', 'c.pc = 32', f'{t} ≠ 0'),
  ('s26', 'c.pc = 33', f'{t} ≠ 0 ∧ c.l "lvl" = {p} ∧ {p} < NPRIO ∧ {i_} = {q} * NPRIO + c.l "lvl" ∧ g "qhead" ({i_}) = {t} ∧ emptyBelow g ({q}) (c.l "lvl")'),
  ('s27', 'c.pc = 34', 'found g c'),
  ('s28', 'c.pc = 35', f'{t} = 0 ∧ {p} < NPRIO ∧ emptyBelow g ({q}) ({p} + 1)'),
  ('s30', 'c.pc = 37', f'{t} = 0 ∨ found g c'),
  ('s31', 'c.pc = 38', 'found g c'),
  ('s32', 'c.pc = 39', f'found g c ∧ {nx} = g "qnext" ({t})'),
  ('nx40', P(40, 41), f'g "qhead" ({i_}) = {nx}'),
  ('nx41', 'c.pc = 41', f'{nx} ≠ 0'),
  ('iPop', P(40, 41), f'{i_} = {q} * NPRIO + c.l "lvl" ∧ c.l "lvl" < NPRIO'),
  ('ofPop', R(40, 43), f'g "qof" ({t}) = {q} + 1'),
  ('tPop', f'{R(40, 44)} ∨ c.pc = 46', f'{t} ≠ 0'),
  ('old47', 'c.pc = 47', 'c.l "old" = RUNNABLE'),
  ('pIns', f'c.pc = 168 ∨ {R(173, 185)}', f'{p} < NPRIO'),
  ('iIns', f'{R(174, 185)} ∨ {R(126, 143)}', f'{i_} = {q} * NPRIO + {p}'),
  ('next0', f'{R(175, 185)} ∨ {R(127, 136)}', f'g "qnext" ({t}) = 0'),
  ('hh', P(176, 128), f'c.l "hh" = g "qhead" ({i_})'),
  ('head0', P(177, 178, 129, 130), f'g "qhead" ({i_}) = 0'),
  ('prev0', P(178, 130), f'g "qprev" ({t}) = 0'),
  ('headNe', f'{R(180, 182)} ∨ {R(132, 134)}', f'g "qhead" ({i_}) ≠ 0'),
  ('tl', P(181, 182, 133, 134), f'c.l "tl" = g "qtail" ({i_})'),
  ('prevTl', P(182, 134), f'g "qprev" ({t}) = c.l "tl"'),
  ('last', f'c.pc = 179 ∨ {R(183, 185)} ∨ c.pc = 131 ∨ {R(135, 143)}', f'(Q ({i_})).getLast? = some ({t})'),
  ('lvIns', f'c.pc = 185 ∨ {R(137, 143)}', f'g "qlv" ({t}) = {p}'),
]
DEAD = 'c.pc ≠ 78 ∧ c.pc ≠ 93 ∧ c.pc ≠ 102 ∧ c.pc ≠ 112 ∧ c.pc ≠ 169'

def paren(w):
    return w if (w.startswith('(') and w.endswith(')') and w.count('(') == 1) else f'({w})'

def clauses():
    out = ['structure CpuOK (g : Store) (Q : Nat → List Nat) (c : Cpu) : Prop where',
           '  /-- The pcs after a jump that no branch targets are never reached. -/',
           f'  dead : {DEAD}']
    for n, w, c in CLAUSES:
        out.append(f'  {n} : {paren(w)} → {c}')
    out.append('')
    out.append('theorem cpuOK_iff {g : Store} {Q : Nat → List Nat} {c : Cpu} : CpuOK g Q c ↔')
    out.append(f'    ({DEAD}) ∧')
    for k, (n, w, c) in enumerate(CLAUSES):
        out.append(f'    ({paren(w)} → {c})' + (' ∧' if k + 1 < len(CLAUSES) else ' := by'))
    names = ', '.join(n for n, _, _ in CLAUSES)
    out.append('  constructor')
    out.append('  · intro h')
    out.append('    exact ⟨h.dead, ' + ', '.join(f'h.{n}' for n, _, _ in CLAUSES) + '⟩')
    out.append('  · rintro ⟨hd, ' + ', '.join(f'h{k}' for k in range(len(CLAUSES))) + '⟩')
    out.append('    exact ⟨hd, ' + ', '.join(f'h{k}' for k in range(len(CLAUSES))) + '⟩')
    return '\n'.join(out)

# ---- a step's equation, from the listing ----

import runqueue3_sim as S
PROG = S.NEW

def ex(e):
    h = e[0]
    if h == '.lit': return str(e[1])
    if h == '.var': return f'(s.cpu k).l "{e[1]}"'
    if h == '.add': return f'{ex(e[1])} + {ex(e[2])}'
    if h == '.mul': return f'{ex(e[1])} * {ex(e[2])}'
    if h == '.sub': return f'{ex(e[1])} - {ex(e[2])}'
    if h == '.sym': return str(e[2])
    if h == '.cpu': return '(s.cpu k).id'
    raise ValueError(e)

def cond(k):
    h = k[0]
    op = {'.eq': '=', '.ne': '≠', '.lt': '<'}[h]
    return f'{ex(k[1])} {op} {ex(k[2])}'

def cpu(pc, upd=None):
    if upd is None: return f'{{ s.cpu k with pc := {pc} }}'
    x, v = upd
    return f'{{ s.cpu k with pc := {pc}, l := upd (s.cpu k).l "{x}" ({v}) }}'

def eq(pc):
    """[(hypothesis or None, state, closer)] for the instruction at pc"""
    ins = PROG[pc]; h = ins[0]
    loc = lambda c: f'{{ s with cpu := upd s.cpu k {c} }}'
    if h == '.assign': return [(None, loc(cpu(pc + 1, (ins[1], ex(ins[2])))), 'step_simp hp')]
    if h == '.load':
        r = ins[2]
        return [(None, loc(cpu(pc + 1, (ins[1], f's.g "{r[1]}" ({ex(r[2])})'))), 'step_simp hp')]
    if h == '.choose':
        b = ex(ins[2])
        return [(None, loc(cpu(pc + 1, (ins[1], f'if v < {b} then v else 0'))), 'step_simp hp <;> rfl')]
    if h == '.jmp': return [(None, loc(cpu(ins[1])), 'step_simp hp')]
    if h in ('.prim', '.label'): return [(None, loc(cpu(pc + 1)), 'step_simp hp')]
    if h == '.br':
        if ins[1][0] == '.tt': return [(None, loc(cpu(pc + 1)), 'step_simp hp')]
        if ins[1][0] == '.ne':      # split on the equality: equal is the jump
            return [(f'{ex(ins[1][1])} = {ex(ins[1][2])}', loc(cpu(ins[2])), 'step_simp hp <;> simp [hc]'),
                    (None, loc(cpu(pc + 1)), 'step_simp hp <;> simp [hc]')]
        return [(cond(ins[1]), loc(cpu(pc + 1)), 'step_simp hp <;> simp [hc]'),
                (None, loc(cpu(ins[2])), 'step_simp hp <;> simp [hc]')]
    glob = lambda r, val, c: (f'{{ s with g := s.g.set "{r[1]}" ({ex(r[2])}) ({val}),\n'
                              f'               cpu := upd s.cpu k\n                 {c} }}')
    if h == '.store':
        return [(None, glob(ins[1], ex(ins[2]), cpu(pc + 1)), 'step_simp hp')]
    if h == '.fetchAdd':
        r = ins[2]; old = f's.g "{r[1]}" ({ex(r[2])})'
        return [(None, glob(r, f'{old} + {ex(ins[3])}', cpu(pc + 1, (ins[1], old))), 'step_simp hp')]
    if h == '.xchg':
        r = ins[2]; old = f's.g "{r[1]}" ({ex(r[2])})'
        return [(None, glob(r, ex(ins[3]), cpu(pc + 1, (ins[1], old))), 'step_simp hp')]
    if h == '.cas':
        return [('CAS', None, None)]
    raise ValueError(ins)

def thm(pc, tac=None):
    cases = eq(pc)
    out = [f'theorem inv_pc{pc} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)',
           f'    (hp : (s.cpu k).pc = {pc}) : Inv (step prog s k v) := by']
    if len(cases) == 1:
        _, st, cl = cases[0]
        out += ['  have e : step prog s k v =', f'      {st} := by', f'    {cl}',
                f'  rw [e]; {tac or "local_step k h hp"}']
    else:
        out.append(f'  by_cases hc : {cases[0][0]}')
        for _, st, cl in cases:
            out += ['  · have e : step prog s k v =', f'        {st} := by', f'      {cl}',
                    f"    rw [e]; {tac or chr(108) + 'ocal_step' + chr(39) + ' k h hp hc'}"]
    return '\n'.join(out)

# The pcs that write a global word, the dead pcs, and the local steps
# proved by hand.
WRITES = {pc for pc, ins in enumerate(PROG) if ins[0] in ('.store', '.fetchAdd', '.cas', '.xchg')}
DEADPC = {78, 93, 102, 112, 169}

def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'map'
    if cmd == 'map':
        for o in range(144): print(o, O2N[o])
        new = sorted(set(range(191)) - {v for v in O2N.values() if v is not None})
        print('new:', new)
    elif cmd == 'clauses': print(clauses())
    elif cmd == 'eq': print(thm(int(sys.argv[2])))
    elif cmd == 'loc':
        hand = {int(x) for x in sys.argv[2:]}
        for pc in range(len(PROG)):
            if pc in WRITES or pc in DEADPC or pc in hand: continue
            print(thm(pc)); print()

if __name__ == '__main__':
    main()

# ---- porting a module of the second family ----

RENAME = {'pv38': 'pv118', 'pv40': 'pv120', 'nx42': 'nx122', 'nx44': 'nx124', 'on20': 'on88',
          'lv27': 'lv107', 't49': 't151', 'nx95': 'nx40', 'nx96': 'nx41', 'old102': 'old47',
          'mode63': 'mode150', 'p82': 'p27'}
KEEPID = re.compile(r'\b(s2[1-8]|s3[0-2]|h[0-9]+|hp[0-9]*|l[12]|c[12]|e[0-9]|a[0-9])\b')

def map_ints(line):
    "every integer of 6 to 143 that stands alone, mapped; a pc with no image is marked"
    def f(m):
        v = int(m.group(0))
        if v < 6 or v > 143: return m.group(0)
        n = O2N[v]
        return str(n) if n is not None else f'GONE{v}'
    return re.sub(r'(?<![\w.])\d+(?![\w.])', f, line)

def port(src):
    """the text of a module of runqueue2_*, at this family's pcs: each
    `inv_pcN`'s equation printed afresh from the listing, every other
    integer of 6 to 143 mapped. Read the result: the map is
    mechanical."""
    s = open(os.path.join(HERE, src)).read()
    s = s.replace('runqueue2', 'runqueue3').replace('RunQueue2', 'RunQueue3')
    out = []
    lines = s.split('\n'); i = 0
    while i < len(lines):
        L = lines[i]
        m = re.match(r'theorem inv_pc(\d+) ', L)
        if m:
            o = int(m.group(1)); nw = O2N[o]
            j = i
            while not lines[j].lstrip().startswith('rw [e]'): j += 1
            if nw is None:
                out.append(f'-- GONE: inv_pc{o}')
                i = j; continue
            if PROG[nw][0] == '.cas':
                out.append(f'-- CAS inv_pc{o} -> {nw}: by hand')
                out.append(map_ints(L).replace(f'inv_pc{o}', f'inv_pc{nw}'))
                i += 1; continue
            head = thm(nw, tac='@@').split('\n')
            if any('by_cases' in h for h in head):
                out.append(f'-- BRANCH inv_pc{o} -> {nw}: by hand')
                out.append(map_ints(L).replace(f'inv_pc{o}', f'inv_pc{nw}'))
                i += 1; continue
            # what stands between the statement and the equation is kept
            a = i + 2
            while not lines[a].lstrip().startswith('have e :'): a += 1
            pre = []
            for P_ in lines[i + 2:a]:
                for x, y in RENAME.items():
                    P_ = re.sub(rf'\b{x}\b', y, P_)
                pre.append(map_ints(P_))
            out += head[:2] + pre + head[2:-1]
            out.append(lines[j])
            i = j + 1; continue
        for a, b in RENAME.items():
            L = re.sub(rf'\b{a}\b', b, L)
        out.append(map_ints(L))
        i += 1
    return '\n'.join(out)

# ---- the level's layer: a step theorem a pc (runqueue3_lent_step.lean) ----

PHASE = set(range(94, 108)) | set(range(113, 137)) | set(range(161, 185))
OWE = {68, 70, 71, 74, 75, 79} | set(range(80, 89))
WR5 = {13, 43, 67, 69, 136, 160, 184}

def succs(pc):
    ins = PROG[pc]
    if ins[0] == '.jmp': return [ins[1]]
    if ins[0] == '.br' and ins[1][0] != '.tt': return [pc + 1, ins[2]]
    return [pc + 1]

def lthm(pc, hand):
    """`lent_pcN`: the layer across the step at pc; `hand` maps a pc to
    the tactic text of each of its cases"""
    cases = eq(pc)
    out = [f'theorem lent_pc{pc} (s : Sys n) (k : Fin n) (v : Nat) (hi : Inv s) (hL : LL s)',
           f'    (hp : (s.cpu k).pc = {pc}) : LL (step prog s k v) := by',
           '  have hi\' := inv_step s k v hi']
    def tac(nxt, j):
        if pc in hand: return hand[pc][j]
        if pc in PHASE: return 'lent_carry k hi hi\' hL hp'
        if pc in OWE: return 'lent_owe k hi hi\' hL hp'
        return 'lent_skip k hi hi\' hL hp'
    if len(cases) == 1:
        _, st, cl = cases[0]
        out += ['  have e : step prog s k v =', f'      {st} := by', f'    {cl}',
                '  rw [e] at hi\' ⊢']
        out += ['  ' + x for x in tac(succs(pc)[0], 0).split('\n')]
    else:
        out.append(f'  by_cases hc : {cases[0][0]}')
        for j, (_, st, cl) in enumerate(cases):
            out += ['  · have e : step prog s k v =', f'        {st} := by', f'      {cl}',
                    '    rw [e] at hi\' ⊢']
            out += ['    ' + x for x in tac(None, j).split('\n')]
    return '\n'.join(out)
