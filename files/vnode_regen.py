# Copyright 2026 Pebblebed Management Company, LLC.
# Regenerate the step theorem's windows over files/vnode.lean's
# program (HACKING.md, traps: generate the mechanical parts of a large
# module; "Slow step theorems": the clauses carried), from the
# repository root:
#   python3 files/vnode_regen.py
#
# As files/fdg_regen.py does for the descriptor tables: the invariant
# is read out of files/vnode.lean's text (model/clause_gen.py) and
# written as data in files/vnode_data.lean, each piece proved to be
# its definition; files/vnode_w1.lean to vnode_w8.lean are windows of
# 30 pcs. A pc whose instruction changes nothing the invariant reads
# is closed by the kernel's check of its text (`neutral_pc`); every
# other pc gets the old clauses in force, the kernel's checks of what
# its step cannot change, and the macro of its instruction's kind from
# files/vnode_step.lean. The kinds are listed here by pc; a pc not
# listed writes no shared word and is closed by vn_local. When the
# program changes, renumber the lists from the new progL and run this
# again.
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, '.')
from model.clause_gen import *

N = 698
KIND = {}
def put(pcs, m):
    for p in pcs:
        KIND[p] = m
put([15, 61, 162, 180, 217, 227, 238, 243, 247, 253, 258, 275, 344, 369, 390, 410, 477, 545, 549, 553, 578, 599, 619], 'vn_vget hp')
put([37, 40, 78, 81, 145, 148, 196, 199, 267, 270, 292, 295, 308, 311, 319, 322, 332, 335, 348, 351, 374, 377, 395, 398, 415, 418, 428, 431, 443, 446, 452, 455, 469, 472, 482, 485, 504, 507, 514, 517, 528, 531,
     557, 560, 583, 586, 604, 607, 624, 627, 641, 644, 654, 657, 666, 669, 677, 680, 686, 689],
    'vn_vput hp')
put([6, 184], 'vn_vmake hp')
put([0, 278, 492], 'vn_tt hp')
KIND[261] = 'vn_stk0 hp'
KIND[501] = 'vn_stkout hp'
put([287, 499], 'vn_pop hp')
KIND[465] = 'vn_push hp'
put([16], 'vn_extadd hp')
put([25], 'vn_extsub hp')
put([112], 'vn_fextadd hp')
put([121], 'vn_fextsub hp')
put([111], 'vn_fget hp')
put([66, 69], 'vn_fput hp "nf"')
put([133, 136], 'vn_fput hp "f"')
put([54, 101], 'vn_frefs1 hp')
put([52, 99], 'vn_fclaim hp')
KIND[87] = 'vn_ffree hp (stake_tearA (Or.inr (Or.inr (by omega)))) ⟨g_tdTopA.1, g_tdZA⟩'
KIND[154] = 'vn_ffree hp (stake_tearB (Or.inr (Or.inr (by omega)))) ⟨g_tdTopB.1, g_tdZB⟩'
KIND[62] = 'vn_fvset hp (stake_fill ⟨by omega, by omega⟩) (g_fr0 (by omega))'
KIND[75] = 'vn_fvtake hp (stake_tearA (Or.inr (Or.inr (by omega))))'
KIND[142] = 'vn_fvtake hp (stake_tearB (Or.inr (Or.inr (by omega))))'
put([171], 'vn_mclaim hp')
put([205], 'vn_mfree hp')
put([209], 'vn_mcov hp')
put([210], 'vn_mroot hp')
DEAD = {60, 73, 89, 140, 178, 208, 302, 306, 329, 342, 358, 363, 405, 437, 462, 502, 567, 572, 614, 637, 650, 664}

# The kinds whose step moves a reference: the list (V or F) whose
# count the macro's lemma states with a term beside it.
MOVES = {'vn_vget': 'V', 'vn_vput': 'V', 'vn_vmake': 'V', 'vn_extadd': 'V', 'vn_extsub': 'V',
         'vn_fvset': 'V', 'vn_fvtake': 'V', 'vn_mcov': 'V', 'vn_mroot': 'V',
         'vn_fextadd': 'F', 'vn_fextsub': 'F', 'vn_fget': 'F', 'vn_fput': 'F', 'vn_frefs1': 'F'}

# ---- the invariant, read from the text ----

# `heldS`, the links of the walk's open frames, is one entry whose
# list is no `[x]` but `stackList (c.l "stk")`. It is read as the
# local it is a function of (so a step that assigns `stk`, or enters
# or leaves its range, excepts it and no other does), and written
# back as the function in the data module.
import model.clause_gen as CG
_read_held = CG.read_held
def read_held_s(body, src=None, names=None):
    m = re.match(r'\(if (.*) then stackList \(c\.l "stk"\) else \[\]\)$', body.strip())
    if m:
        return [(m.group(1), 'c.l "stk"', True, None)]
    return _read_held(body, src, names)
CG.read_held = read_held_s
def stack_entry(text):
    assert text.count('fun c => [c.l "stk"]') == 1 and text.count('then [c.l "stk"] else []') == 1
    return (text.replace('fun c => [c.l "stk"]', 'fun c => stackList (c.l "stk")')
                .replace('then [c.l "stk"] else []', 'then stackList (c.l "stk") else []'))

SRC = open('files/vnode.lean').read()
inv = Inv({'NV': 3, 'NF': 3, 'NM': 2, 'FB': 4, 'MB': 3})
ROLES = ['allocWin', 'fillLive', 'tearA', 'tearB', 'mfill', 'rdRoot', 'rdCov', 'putHeld']
for r in ROLES:
    inv.add_role(r, *read_role(SRC, r))
fstakeF = inv.formula(read_role(SRC, 'fstake')[1])
mfillF = ('R', 'mfill', [])
LOC = [Clause(inv, 'L', n, t, neg=n in ('pcMax', 'dead')) for n, t in read_struct(SRC, 'LocOK')]
GLOB = [Clause(inv, 'G', n, t) for n, t in read_struct(SRC, 'GlobOK')]
HELD = [Held(inv, h, read_role(SRC, h)[1], SRC) for h in ('heldV', 'heldF')]
prog = read_prog(SRC, 'progL')
assert len(prog) == N

VN = Family(inv=inv, loc=LOC, glob=GLOB, prog=prog, kind=KIND, dead=DEAD, local='vn_local hp', moves=MOVES,
            stakes=[back(inv, 'hSC', fstakeF, 'fstakeF'), back(inv, 'hMC', mfillF, 'mfillF', ('nm',))],
            held=[(HELD[0], 'hHV', 'V'), (HELD[1], 'hHF', 'F')])

# ---- files/vnode_data.lean ----

DATA_HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/vnode_regen.py from files/vnode.lean's text;
-- edit the script, not this file.
import files.vnode
import model.Clause

/-!
# files/vnode_data.lean

files/vnode.lean's invariant as data (model/Clause.lean), as
files/fdg_data.lean is fdg.lean's: the roles as formulas, the clauses
of `LocOK` and `GlobOK` as lists, the stakes in files and the filling
of a mount, the two lists of what a CPU holds as entries, each tied
to its definition by a theorem; the carry lemmas of this invariant;
and `neutral_pc`, the instructions that change nothing the invariant
reads.
-/

set_option warningAsError true
-- The generated lambdas bind what some bodies do not use, and the
-- frame proofs carry one simp set whatever the fact reads.
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Files.Vn
open Model

variable {n : Nat}

/-! ## The roles -/
'''

CARRY = '''/-- The clauses of `LocOK` a step cannot change are carried; the
ones excepted are what is left to prove. -/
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

/-- A step that begins no stake in a file. -/
theorem fstake_carry {c c' : Cpu} {p q : Nat} {x : Option String} (hk : fstakeF.imp p q x = true)
    (hp : c.pc = p) (hq : c'.pc = q) (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id) :
    ∀ t, fstake c' t → fstake c t := by
  subst hp; subst hq
  exact fun t => Fm.imp_sound hl hid hk

/-- A step that begins no filling of a mount and leaves `nm`. -/
theorem mfill_carry {c c' : Cpu} {p q : Nat} {x : Option String}
    (hk : (mfillF.imp p q x && notIn x ["nm"]) = true)
    (hp : c.pc = p) (hq : c'.pc = q) (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id) :
    mfill c' → mfill c ∧ c'.l "nm" = c.l "nm" := by
  subst hp; subst hq
  simp only [Bool.and_eq_true] at hk
  exact fun hm => ⟨Fm.imp_sound (t := 0) hl hid hk.1 hm, notIn_frame hk.2 hl "nm" (by simp)⟩

/-! ## What a CPU holds -/
'''

NEUTRAL = '''/-! ## The instructions that change nothing the invariant reads -/

/-- The instruction at `p` writes no word, and wherever it goes every
clause, every stake and every held list is carried. -/
def okN (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.noW && (ins.nextPcs p).all fun q =>
    carryOK p q ins.def? none [] 0 locCl && carryOK p q ins.def? none [] 0 globCl &&
    fstakeF.imp p q ins.def? && (mfillF.imp p q ins.def? && notIn ins.def? ["nm"]) &&
    keepOK p q ins.def? [] 0 heldVE && keepOK p q ins.def? [] 0 heldFE

/-- An instruction that passes keeps the invariant. -/
theorem neutral_step {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr} (h : Inv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hk : okN (s.cpu k).pc ins = true) :
    Inv (step prog s k v) := by
  simp only [okN, Bool.and_eq_true] at hk
  obtain ⟨⟨hpl, hnw⟩, hq⟩ := hk
  have hq := List.all_eq_true.1 hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  simp only [Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hq
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  rw [step_plain hi hpl, exec_noW hnw]
  refine Inv.step_local h k _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact LocOK.carry k1 (h.loc k) rfl rfl hl hid trivial
  · exact GlobOK.carry k2 (h.glob k) rfl rfl (fun _ _ => rfl) hl hid trivial
  · exact fstake_carry k3 rfl rfl hl hid
  · exact mfill_carry (by simp only [Bool.and_eq_true]; exact k4) rfl rfl hl hid
  · exact heldV_cnt k5 rfl rfl hl hid
  · exact heldF_cnt k6 rfl rfl hl hid

/-- The check at a numeral pc, for the kernel. -/
def okAt (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => okN p ins
  | none => false

/-- **The neutral instructions.** A CPU at a pc that passes the
check keeps the invariant: {neutral} of the {N} pcs, each by `decide` in
its window. -/
theorem neutral_pc {s : Sys n} {k : Fin n} {v : Nat} (h : Inv s) {p : Nat} (hp : (s.cpu k).pc = p)
    (hx : okAt p = true) : Inv (step prog s k v) := by
  unfold okAt at hx
  cases hi : progL[p]? with
  | none => rw [hi] at hx; exact absurd hx (by simp)
  | some ins =>
    rw [hi] at hx
    rw [← prog_eq, ← hp] at hi
    rw [← hp] at hx
    exact neutral_step h hi hx

/-! ## The clauses and the entries in their own words -/
'''

def gen_data():
    o = [DATA_HEAD]
    for r in ROLES:
        o.append(inv.lean_role(r))
    o.append(f'def fstakeF : Fm :=\n  {lean_fm(fstakeF, "t")}\n'
             'theorem fstake_fm (c : Cpu) (t : Nat) : fstakeF.eval t c = fstake c t := rfl\n')
    for title, L, gv in (('`LocOK`', LOC, '_'), ('`GlobOK`', GLOB, 'g')):
        o.append(f'/-! ## The clauses of {title} -/\n')
        o += [cl.lean(gv) for cl in L]
    o.append(lean_clause_list('locCl', LOC))
    o.append(lean_clause_list('globCl', GLOB))
    o.append(lean_agreement('LocOK', 'locCl', LOC, '{c : Cpu} (h : LocOK c) (g : Store)',
                            '{c : Cpu} {g : Store}', 'LocOK c'))
    o.append(lean_agreement('GlobOK', 'globCl', GLOB, '{g : Store} {c : Cpu} (h : GlobOK g c)',
                            '{g : Store} {c : Cpu}', 'GlobOK g c'))
    o.append(CARRY)
    o += [stack_entry(HELD[0].lean(bound=True)), HELD[1].lean(bound=True)]
    xn = [p for p in range(N) if not VN.neutral(p)]
    o.append(NEUTRAL.replace('{neutral}', str(N - len(xn))).replace('{N}', str(N)))
    o += [H.lean_open() for H in HELD]
    o.append(lean_open_macro('loc_open', LOC) + lean_open_macro('glob_open', GLOB))
    o.append('end Files.Vn\n')
    return '\n'.join(o)

# ---- the windows ----

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/vnode_regen.py; edit the script, not this file.
import files.vnode_step

/-! The step theorem over files/vnode.lean's invariant, windows {a} to {b}. -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Vn
open Model

variable {{n : Nat}}

'''

def window(w):
    return VN.window(w, 30 * w, min(30 * w + 30, N), 'prog', 'progL', 'prog_eq')

if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else 'files'
    open(f'{out}/vnode_data.lean', 'w').write(gen_data())
    for m, ws in [(1, range(0, 3)), (2, range(3, 6)), (3, range(6, 9)), (4, range(9, 12)), (5, range(12, 15)),
                  (6, range(15, 18)), (7, range(18, 21)), (8, range(21, 24))]:
        text = HEAD.format(a=ws[0], b=ws[-1]) + '\n'.join(window(w) for w in ws) + '\nend Files.Vn\n'
        open(f'{out}/vnode_w{m}.lean', 'w').write(text)
