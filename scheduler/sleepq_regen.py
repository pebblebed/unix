# Copyright 2026 Pebblebed Management Company, LLC.
# Regenerate the step theorem's windows over scheduler/sleepq.lean's
# program (HACKING.md, traps: generate the mechanical parts of a large
# module; "Slow step theorems": the clauses carried), from the
# repository root:
#   python3 scheduler/sleepq_regen.py
#
# It reads LocOK and GlobOK out of scheduler/sleepq.lean's text (the
# reader is model/clause_gen.py) and writes
#
#   scheduler/sleepq_data.lean  the two structures as lists of clauses
#                               (model/Clause.lean), each piece proved
#                               to be its definition, with their carry
#                               lemmas;
#   scheduler/sleepq_w1.lean to sleepq_w3.lean
#                               windows of 30 pcs, every pc closed by
#                               the macro of its instruction's kind
#                               from scheduler/sleepq_step.lean.
#
# At every pc the window gives the macro the old clauses in force
# there, by name, and the kernel's checks of which clauses of LocOK
# and GlobOK the step cannot change (`hLC`, `hGC`; a branch's second
# target `hLC2`, `hGC2`), the rest listed by index; the macro's
# `loc_close` and `glob_close` carry the others and prove those. The
# lock holder's clauses (HoldOK, over a witness) and the view's
# equation are proved by the macros as they were.
#
# Three things in the structures are outside the reader's fragment,
# and are brought into it here, the structures left as they are:
#   - `%` (`c.l "c.a" % 2 + 1`, wI, kI, rI, rJ): the reader's
#     tokenizer and its products are extended below by the one
#     operator;
#   - `lk1 c`, the lock of ticket slot 1, which reads the pc (tk1, cr1,
#     fr1): each is two clauses, its range split by lk1's own (`lo`
#     inside 163..281, `i` outside), tied to the field by `lk1_lo`
#     and `lk1_i`;
#   - sqiZ, a conjunction of two clauses whose fact reads the pc: two
#     clauses.
# The kinds are listed here by pc; a pc not listed writes no shared
# word, leaves its CPU's view alone and is closed by sq_local. When the
# program changes, renumber the lists from the new prog_eq and run this
# again: the checks and the lists of clauses follow from the text.
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, '.')
import model.clause_gen as CG
from model.clause_gen import *

N = 350
KIND = {}
def put(pcs, m):
    for p in pcs:
        KIND[p] = m

put([68, 344], 'sq_dead hp')
put([0], 'sq_cur hp')
put([1, 87], 'sq_ownst hp')
put([80], 'sq_block hp')
put([81], 'sq_serve hp')
put([45, 46, 79, 292, 293], 'sq_irr hp')
put([141, 218, 263, 339], 'sq_wake hp')
put([14], 'sq_markZ hp')
put([139, 216, 261], 'sq_markNZ hp')
put([310], 'sq_kcas hp')
put([19, 97, 164, 314], 'sq_take1 hp')
put([172], 'sq_take2 hp')
put([62, 147, 303, 341, 345], 'sq_rel1 hp')
put([300], 'sq_rel2 hp')
put([48], 'sq_v48 hp')
put([53], 'sq_v53 hp')
put([83], 'sq_v83 hp')
put([311, 347], 'sq_vki hp')
put([322], 'sq_vkm hp')
put([82, 85], 'sq_lf hp with (have hst0 := st_asleep h hc k (by view_fact hp); '
               'have hst : s.g "state" ((s.cpu k).l "t") = 0 ∨ s.g "state" ((s.cpu k).l "t") = 3 := by '
               'rw [l_wT]; simpa only [BLOCKED, WAKING] using hst0)')
put([110, 187, 229], 'sq_lf hp with have hsc := scan_head hc ((s.cpu k).l "i") (by omega) (by simp only [NQ]; omega)')
put([118, 195, 237], 'sq_lf hp with (have hsc0 := (hh k).scan (by unfold scanning; omega); '
                     'have hsc := chain_next (hc.ls.chain ((s.cpu k).l "i") (by omega) (by simp only [NQ]; omega)) '
                     '(hsc0.resolve_left l_scanNZ))')
put([321], 'sq_lf hp with have hko := kick_on h hc k hp')
put([47], 'sq_sqiW hp')
put([54], 'sq_sqiWc hp')
put([140, 217, 262, 338], 'sq_sqiOff hp')
put([290], 'sq_sqiMv hp')
put([130, 132, 207, 209, 252, 254, 271, 273, 329, 331], 'sq_relink hp')
put([71, 73, 282, 284], 'sq_offE hp')
put([137, 138, 214, 215, 259, 260, 278, 279, 336, 337], 'sq_offU hp')
put([134, 211, 256, 275, 333], 'sq_tailU hp')
put([78, 289], 'sq_tailE hp')
put([136, 213, 258, 277, 335], 'sq_prvfix hp')
put([75, 77], 'sq_linkW hp')
put([286, 288], 'sq_linkM hp')
DEAD = {68, 344}

# ---- the reader, with `%` ----

CG.TOK = re.compile(CG.TOK.pattern.replace(r'+*\-^∀↔', r'+*%\-^∀↔'), re.S)

def _tmul(self):
    a = self.tpow()
    while self.peek() in (('sym', '*'), ('sym', '%')):
        op = self.eat()[1]; a = ('bin', op, a, self.tpow())
    return a
CG.P.tmul = _tmul

# ---- the listing's reader, with an instruction of no argument ----
# (`.fence`, the requeue's before its read of the mark: the reader's
# pattern wants a space after the instruction's name.)

def read_prog(src, name):
    m = re.search(r'^def ' + name + r' : List Instr :=\n\s*\[\n(.*?)\n\s*\]', src, re.S | re.M)
    out = []
    for l in m.group(1).split('\n'):
        l = l.strip()
        mm = re.match(r'\.(\w+)(?: (.*?))?,?\s*-- (\d+)$', l)
        assert mm and int(mm.group(3)) == len(out), l
        out.append((mm.group(1), mm.group(2) or ''))
    return out

# ---- the invariant, read from the text ----

SRC = open('scheduler/sleepq.lean').read()
inv = Inv({'NQ': 2, 'NTH': 4})
ROLES = ['unlAt', 'enqAt', 'unlPre', 'unlMid', 'unlDone', 'enqPre', 'enqPost', 'held1', 'crit1', 'fresh1',
         'held2', 'crit2', 'fresh2', 'sqWin']
for r in ROLES:
    inv.add_role(r, *read_role(SRC, r))

LK1 = '163 ≤ c.pc ∧ c.pc ≤ 305'   # lk1's own range: `lo` inside, `i` outside

class Part(Clause):
    """One clause of a field the reader takes as two: `fwd` the term
    that gives it from the structure `h`."""
    def __init__(self, pre, name, text, fwd):
        Clause.__init__(self, inv, pre, name, text)
        self.fwdt = fwd
    def fwd(self, h):
        return self.fwdt.replace('{h}', h)

def fields(st):
    """The structure's fields: (field, its clauses, the term that
    gives the field back from the clauses' names)."""
    out = []
    for n, t in read_struct(SRC, st):
        if 'lk1 c' in t:
            ante, fact = t.split(' → ', 1)
            lo = Part(st[0], n + '_lo', f'{ante} ∧ ({LK1}) → ' + fact.replace('lk1 c', '(c.l "lo")'),
                      f'fun ha => {{h}}.{n}_lo ha')
            i = Part(st[0], n + '_i', f'{ante} ∧ ¬ ({LK1}) → ' + fact.replace('lk1 c', '(c.l "i")'),
                     f'fun ha => {{h}}.{n}_i ha')
            out.append((n, [lo, i], lambda a, n=n: f'{st}.{n}_of {a[0]} {a[1]}', (ante, fact)))
        elif n == 'sqiZ':
            a = parse_prop(t, inv.arity)
            assert a[0] == 'and' and a[1][0] == 'par' and a[2][0] == 'par'
            ps = [Part(st[0], n + x, pp(b[1]), f'{{h}}.{n}.{j}')
                  for x, b, j in (('a', a[1], 1), ('b', a[2], 2))]
            out.append((n, ps, lambda a: f'⟨{a[0]}, {a[1]}⟩', None))
        else:
            cl = Clause(inv, st[0], n, t, neg=n in ('pcMax', 'dead'))
            out.append((n, [cl], lambda a, cl=cl: cl.bwd(a[0]), None))
    return out

LOCF = fields('LocOK')
GLOBF = fields('GlobOK')
LOC = [cl for _, cs, _, _ in LOCF for cl in cs]
GLOB = [cl for _, cs, _, _ in GLOBF for cl in cs]
prog = read_prog(SRC, 'progL')
assert len(prog) == N

# ---- scheduler/sleepq_data.lean ----

DATA_HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by scheduler/sleepq_regen.py from scheduler/sleepq.lean's
-- text; edit the script, not this file.
import scheduler.sleepq
import model.Clause

/-!
# scheduler/sleepq_data.lean

The per-CPU structures of scheduler/sleepq.lean's invariant as data
(model/Clause.lean): the roles they read as formulas, the clauses of
`LocOK` and `GlobOK` as lists, each tied to its definition by a
theorem (`*_fm` and `*_at` by `rfl`, `LocOK.all` and `LocOK.of_all`),
so nothing here is taken on the script's word. Three fields are two
clauses each in the list, `tk1`, `cr1` and `fr1`, whose lock `lk1`
reads the pc: one clause inside lk1's range and one outside
(`GlobOK.tk1_lo`, `GlobOK.tk1_i`, `GlobOK.tk1_of`); and `sqiZ`, a
conjunction of two. Then what the step theorem uses: `LocOK.carry`
and `GlobOK.carry`, the clauses a step cannot change carried by a
check the kernel runs on the text, the ones it excepts left to
prove. The lock holder's clauses (`HoldOK`) and the views are not
here: the windows prove them as before.
-/

set_option warningAsError true
-- The generated lambdas bind what some bodies do not use, and the
-- frame proofs carry one simp set whatever the fact reads.
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scheduler.Sleepq
open Model

/-! ## The roles -/
'''

LK1_LEMMAS = '''/-! ## The lock of slot 1, by its range -/

theorem lk1_lo (c : Cpu) (h : 163 ≤ c.pc ∧ c.pc ≤ 305) : lk1 c = c.l "lo" := by
  unfold lk1; split
  · rfl
  · contradiction
theorem lk1_i (c : Cpu) (h : ¬ (163 ≤ c.pc ∧ c.pc ≤ 305)) : lk1 c = c.l "i" := by
  unfold lk1; split
  · contradiction
  · rfl
'''

def lk1_field(n, ante, fact):
    """The field read through lk1, as its two clauses and back."""
    flo = fact.replace('lk1 c', '(c.l "lo")')
    fi = fact.replace('lk1 c', '(c.l "i")')
    return f'''theorem GlobOK.{n}_lo {{g : Store}} {{c : Cpu}} (h : GlobOK g c) (ha : {ante} ∧ ({LK1})) :
    {flo} := by
  have e := h.{n} ha.1; rw [lk1_lo c ha.2] at e; exact e
theorem GlobOK.{n}_i {{g : Store}} {{c : Cpu}} (h : GlobOK g c) (ha : {ante} ∧ ¬ ({LK1})) :
    {fi} := by
  have e := h.{n} ha.1; rw [lk1_i c ha.2] at e; exact e
theorem GlobOK.{n}_of {{g : Store}} {{c : Cpu}} (a : {ante} ∧ ({LK1}) → {flo})
    (b : {ante} ∧ ¬ ({LK1}) → {fi}) : {ante} → {fact} := by
  intro hh
  by_cases hr : {LK1}
  · rw [lk1_lo c hr]; exact a ⟨hh, hr⟩
  · rw [lk1_i c hr]; exact b ⟨hh, hr⟩
'''

def agreement(st, nm, F, bind_all, bind_of, concl):
    """The structure is its list of clauses, both ways."""
    cls = [cl for _, cs, _, _ in F for cl in cs]
    chain = 'trivial'
    for cl in reversed(cls): chain = f'⟨{cl.fwd("h")}, {chain}⟩'
    names = ', '.join(f'a{i}' for i in range(len(cls)))
    back, i = [], 0
    for _, cs, bwd, _ in F:
        back.append(bwd([f'a{j}' for j in range(i, i + len(cs))]))
        i += len(cs)
    return (f'theorem {st}.all {bind_all} : AllCl g c {nm} :=\n  {chain}\n\n'
            f'theorem {st}.of_all {bind_of} (h : AllCl g c {nm}) : {concl} := by\n'
            f'  obtain ⟨{names}, _⟩ := h\n  exact ⟨{", ".join(back)}⟩\n')

CARRY = '''/-! ## The clauses carried -/

/-- The clauses of `LocOK` a step cannot change are carried; the
ones excepted are what is left to prove. The check comes first, so
that it fixes the pcs before they are compared. -/
theorem LocOK.carry {c c' : Cpu} {p q : Nat} {x : Option String} {ex : List Nat}
    (hk : carryOK p q x none ex 0 locCl = true) (h : LocOK c)
    (hp : c.pc = p) (hq : c'.pc = q) (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (hex : Obls (fun _ _ => 0) c' locCl ex) : LocOK c' :=
  LocOK.of_all (AllCl.carry ex locCl (h.all _) hp hq (fun _ _ => rfl) hl hid hk hex)

/-- The same of `GlobOK`, the step storing to at most the word `w`. -/
theorem GlobOK.carry {g g' : Store} {c c' : Cpu} {p q : Nat} {x w : Option String} {ex : List Nat}
    (hk : carryOK p q x w ex 0 globCl = true) (h : GlobOK g c)
    (hp : c.pc = p) (hq : c'.pc = q) (hg : ∀ u, w ≠ some u → g' u = g u)
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (hex : Obls g' c' globCl ex) : GlobOK g' c' :=
  GlobOK.of_all (AllCl.carry ex globCl h.all hp hq hg hl hid hk hex)

/-! ## The clauses in their own words

What a pc is left to prove of a clause the check excepts is stated
by index (`OblAt`); these open it. -/
'''

def gen_data():
    o = [DATA_HEAD]
    for r in ROLES:
        o.append(inv.lean_role(r))
    for title, L, gv in (('`LocOK`', LOC, '_'), ('`GlobOK`', GLOB, 'g')):
        o.append(f'/-! ## The clauses of {title} -/\n')
        o += [cl.lean(gv) for cl in L]
    o.append(lean_clause_list('locCl', LOC))
    o.append(lean_clause_list('globCl', GLOB))
    o.append(LK1_LEMMAS)
    o += [lk1_field(n, *af) for n, _, _, af in GLOBF if af]
    o.append(agreement('LocOK', 'locCl', LOCF, '{c : Cpu} (h : LocOK c) (g : Store)',
                       '{c : Cpu} {g : Store}', 'LocOK c'))
    o.append(agreement('GlobOK', 'globCl', GLOBF, '{g : Store} {c : Cpu} (h : GlobOK g c)',
                       '{g : Store} {c : Cpu}', 'GlobOK g c'))
    o.append(CARRY)
    o.append(lean_open_macro('loc_open', LOC) + lean_open_macro('glob_open', GLOB))
    o.append('end Scheduler.Sleepq\n')
    return '\n'.join(o)

# ---- the windows ----

def succ(p):
    kind, rest = prog[p]
    x, nxt, _ = instr_info(p, prog[p])
    if kind == 'br' and rest.startswith('.tt '): nxt = [p + 1]
    return x, nxt

def opens(p):
    """The old clauses in force at p, by their fields' names, and
    their cut."""
    ls = [n for n, cs, _, _ in LOCF if any(inv.may(cl.ante, p) for cl in cs)]
    gs = [n for n, cs, _, _ in GLOBF if any(inv.may(cl.ante, p) for cl in cs)]
    haves = '; '.join([f'have l_{x} := (h.loc k).{x}' for x in ls] +
                      [f'have g_{x} := (h.glob k).{x}' for x in gs])
    names = ' '.join([f'l_{x}' for x in ls] + [f'g_{x}' for x in gs])
    return [haves, f'cut_at hp {names}']

CHECKS = []   # the checks of the module being written, as theorems

def checks(p):
    """The kernel's checks of the instruction at p against the
    structures' text, one pair a successor. Each is a theorem of its
    own ahead of the windows (`CHECKS`), cited here: a `decide +kernel`
    inside a window adds a lemma to the environment and waits for the
    windows before it, so the windows would no longer run side by
    side."""
    x, nxt = succ(p)
    w = wword(prog[p])
    xs = f'(some "{x}")' if x else 'none'
    ws = f'(some "{w}")' if w else 'none'
    out = []
    for q, sfx in zip(nxt, ('', '2')):
        exL = ', '.join(map(str, ex_of(inv, LOC, p, q, x)))
        exG = ', '.join(map(str, ex_of(inv, GLOB, p, q, x, w)))
        CHECKS.append(f'theorem ckL_{p}_{q} : carryOK {p} {q} {xs} none [{exL}] 0 locCl = true := by decide +kernel')
        CHECKS.append(f'theorem ckG_{p}_{q} : carryOK {p} {q} {xs} {ws} [{exG}] 0 globCl = true := by decide +kernel')
        out.append(f'have hLC{sfx} := ckL_{p}_{q}')
        out.append(f'have hGC{sfx} := ckG_{p}_{q}')
    return out

def close(pc):
    m = KIND.get(pc, 'sq_local hp')
    if pc in DEAD:
        return [f'  · {m}   -- {pc}']
    ls = opens(pc) + checks(pc) + [m]
    return [f'  · {ls[0]}   -- {pc}'] + ['    ' + l for l in ls[1:]]

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by scheduler/sleepq_regen.py; edit the script, not this file.
import scheduler.sleepq_step

/-! The step theorem over scheduler/sleepq.lean's invariant, windows {a} to {b}. -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Sleepq
open Model

variable {{n : Nat}}

'''

def window(w):
    lo, hi = 30 * w, min(30 * w + 30, N)
    out = ['set_option maxHeartbeats 4000000 in', 'set_option maxRecDepth 100000 in']
    if lo == 0:
        out.append(f'theorem inv_step_w{w} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hhi : (s.cpu k).pc < {hi}) :')
        out.append('    Inv (step prog s k v) := by')
        out.append(f'  pc_cases (s.cpu k).pc : {hi} with hp')
    else:
        last = hi == N
        hyp = f'(hlo : {lo} ≤ (s.cpu k).pc)' + ('' if last else f' (hhi : (s.cpu k).pc < {hi})')
        out.append(f'theorem inv_step_w{w} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) {hyp} :')
        out.append('    Inv (step prog s k v) := by')
        out.append(f'  pc_cases (s.cpu k).pc : {lo} .. {hi} with hp')
        out.append('  · omega')
    for pc in range(lo, hi):
        out += close(pc)
    if hi == N:
        out.append('  · have hnone : prog[(s.cpu k).pc]? = none := by')
        out.append('      rw [prog_eq, progL]; apply List.getElem?_eq_none; simp; omega')
        out.append('    simp only [step, hnone]; exact h')
    else:
        out.append('  · omega')
    return '\n'.join(out) + '\n'

if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else 'scheduler'
    open(f'{out}/sleepq_data.lean', 'w').write(gen_data())
    for m, ws in [(1, range(0, 4)), (2, range(4, 8)), (3, range(8, 12))]:
        CHECKS.clear()
        body = '\n'.join(window(w) for w in ws)
        text = (HEAD.format(a=ws[0], b=ws[-1]) + '/-! The kernel\'s checks of the steps, cited by the windows. -/\n\n'
                + '\n'.join(CHECKS) + '\n\n' + body + '\nend Scheduler.Sleepq\n')
        open(f'{out}/sleepq_w{m}.lean', 'w').write(text)
