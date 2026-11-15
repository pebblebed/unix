# Copyright 2026 Pebblebed Management Company, LLC.
# Regenerate the step theorem's windows over files/fd.lean's program
# (HACKING.md, traps: generate the mechanical parts of a large module;
# "Slow step theorems": the clauses carried), from the repository root:
#   python3 files/fd_regen.py
#
# It reads the invariant out of files/fd.lean's text (the roles, the
# clauses of LocOK and GlobOK, the stakes, the three held lists; the
# reader is model/clause_gen.py) and writes
#
#   files/fd_data.lean   the invariant as data (model/Clause.lean),
#                        each piece proved to be its definition, with
#                        the carry lemmas of this invariant;
#   files/fd_w1.lean to fd_w9.lean
#                        twenty-seven windows of 30 pcs, three to a
#                        module.
#
# A pc whose instruction changes nothing the invariant reads is closed
# by the kernel's check of its text alone (`neutral_pc`). Every other
# pc gets: the old clauses in force at it, by name; the kernel's
# checks of which clauses, stakes and held entries its step cannot
# change (`hLC`, `hGC`, `hSC`, `hHF`, `hHT`, `hHR`, or `hHF0` and its
# like where a list is unchanged; a branch's second target `...2`),
# the rest listed by index; and the macro of its
# instruction's kind from files/fd_step.lean, which proves what the
# checks except. The kinds are listed here by pc; a pc not listed
# writes no shared word and is closed by fd_local. When the program
# changes, renumber the lists from the new prog_eq and run this again:
# the checks and the lists of clauses follow from the text.
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, '.')
from model.clause_gen import *

N = 806
W = 30
KIND = {}
def put(pcs, m):
    for p in pcs:
        KIND[p] = m
put([0], 'fd_cur hp')
put([1], 'fd_irr hp')
put([8, 22], 'fd_tlive hp')
put([10, 24], 'fd_refs1 hp')
put([35, 97, 134, 158, 191, 237, 261, 286, 317, 357, 371, 392,
     474, 504, 541, 560, 622, 651, 685, 733, 745, 778, 794], 'fd_acq hp')
put([44, 141, 209, 481], 'fd_fget hp')
NULLV = '(fun hv => absurd rfl hv)'
KIND[45] = ('fd_slot hp (g_cpFreshA _ (Nat.le_refl _) (by omega)) '
            '(fun _ => h.copy_resv k ⟨by omega, l_ntNZ⟩ (by omega) (by simp [heldR, hp]))')
put([107, 514], 'fd_slot hp g_inZ (fun _ => g_inRZ)')
KIND[164] = 'fd_slot hp g_clF ' + NULLV
KIND[210] = 'fd_slot hp g_dpO (fun _ => g_dpRZ)'
put([363, 784, 800], 'fd_slot hp g_cmSZ (fun _ => g_cmRZ)')
KIND[403] = 'fd_slot hp g_ceS ' + NULLV
KIND[434] = 'fd_slot hp g_tdF ' + NULLV
put([296, 632, 661], 'fd_resv hp g_r1RZ (fun _ => g_r1SZ) trivial')
KIND[327] = 'fd_resv hp g_r2RZ (fun _ => g_r2SZ) trivial'
def own(l):
    return f'(h.resv_own k (held_{l} (by omega) (by omega) (by omega)))'
def empty(l):
    return ('(h.rempty ((s.cpu k).l "fdt" * 1024 + (s.cpu k).l "fd") (by rw [' + own(l)[1:-1] + ']; decide))')
put([362, 783], 'fd_resv hp ' + own('ra') + ' ' + NULLV + ' ' + empty('ra'))
put([799], 'fd_resv hp ' + own('rb') + ' ' + NULLV + ' ' + empty('rb'))
put([376, 690, 738], 'fd_resv hp ' + own('ra') + ' ' + NULLV + ' trivial')
put([750], 'fd_resv hp ' + own('rb') + ' ' + NULLV + ' trivial')
put([48, 108, 165, 213, 268, 364, 404, 442, 515, 567, 785, 801], 'fd_irr hp')
put([51, 109, 115, 143, 166, 198, 203, 214, 246, 271, 297, 303, 328, 334, 365, 377, 408,
     483, 516, 522, 550, 570, 633, 639, 662, 668, 691, 739, 751, 786, 802], 'fd_rel hp')
put([53, 64], 'fd_box hp')
put([63], 'fd_get hp')
put([72], 'fd_take hp')
put([85, 346, 595, 600], 'fd_falloc hp')
PUTS = [168, 216, 410, 435, 450, 490, 526, 577, 605, 692, 698, 706, 712, 752, 758]
put([b + 1 for b in PUTS] + [b + 4 for b in PUTS], 'fd_fput hp')
put([422, 425], 'fd_tput hp')
put([445], 'fd_free hp')
DEAD = {30, 38, 100, 112, 137, 161, 194, 200, 206, 240, 264, 289, 300, 320, 331, 360, 374, 395, 429,
        477, 507, 519, 544, 563,
        625, 636, 654, 665, 688, 736, 748, 781, 797}

# The kinds whose step moves a reference: the list (F, T or R) whose
# count the macro's lemma states with a term beside it. Elsewhere a
# list the step cannot change is closed as an equation of counts
# (`hHF0`), which must not be offered to a goal of another shape.
MOVES = {'fd_slot': 'F', 'fd_fget': 'F', 'fd_fput': 'F', 'fd_falloc': 'F', 'fd_box': 'T',
         'fd_take': 'T', 'fd_get': 'T', 'fd_tput': 'T', 'fd_refs1': 'T', 'fd_resv': 'R'}

# ---- the invariant, read from the text ----

SRC = open('files/fd.lean').read()
inv = Inv({'NT': 3, 'NF': 3})
ROLES = ['hCp', 'hIn', 'hLu', 'hCl', 'hDp', 'hGc', 'hSc', 'hCe', 'hR1', 'hR2', 'hCm', 'hUr', 'holdsL',
         'copyLive', 'allocWin', 'tearing', 'putHeld', 'pfDropped', 'ptDropped']
for r in ROLES:
    inv.add_role(r, *read_role(SRC, r))
stakeF = inv.formula(read_role(SRC, 'stake')[1])
# LocOK's two facts of the pc alone are clauses `¬ fact → False`.
LOC = [Clause(inv, 'L', n, t, neg=n in ('pcMax', 'dead')) for n, t in read_struct(SRC, 'LocOK')]
GLOB = [Clause(inv, 'G', n, t) for n, t in read_struct(SRC, 'GlobOK')]
HELD = [Held(inv, h, read_role(SRC, h)[1]) for h in ('heldF', 'heldT', 'heldR')]
prog = read_prog(SRC, 'progAL')
assert len(prog) == N

FD = Family(inv=inv, loc=LOC, glob=GLOB, prog=prog, kind=KIND, dead=DEAD, local='fd_local hp', moves=MOVES,
            stakes=[back(inv, 'hSC', stakeF, 'stakeF')],
            held=[(HELD[0], 'hHF', 'F'), (HELD[1], 'hHT', 'T'), (HELD[2], 'hHR', 'R')])

# ---- files/fd_data.lean ----

DATA_HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/fd_regen.py from files/fd.lean's text; edit the
-- script, not this file.
import files.fd
import model.Clause

/-!
# files/fd_data.lean

files/fd.lean's invariant as data (model/Clause.lean): the roles as
formulas, the clauses of `LocOK` and `GlobOK` as lists, the stakes,
and the three lists of what a CPU holds as entries; each tied to its
definition by a theorem (`*_fm`, `*_at` and `*_flat` by `rfl`,
`LocOK.all` and `LocOK.of_all`), so nothing here is taken on the
script's word. Then what the step theorem uses:

* `LocOK.carry`, `GlobOK.carry`: the clauses a step cannot change
  are carried, by a check the kernel runs on the text; the clauses
  the check excepts are what a pc proves;
* `stake_carry`; `heldF_cnt` and its like (a held list the step
  cannot change), `heldF_sub` and `heldF_split` (the count's change
  is the excepted entries' alone);
* `neutral_pc`: an instruction that changes nothing the invariant
  reads keeps it, by the kernel's check of its text and no tactic.
-/

set_option warningAsError true
-- The generated lambdas bind what some bodies do not use, and the
-- frame proofs carry one simp set whatever the fact reads.
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Files.Fd
open Model

variable {n : Nat}

/-! ## The roles -/
'''

CARRY = '''/-- The clauses of `LocOK` a step cannot change are carried; the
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

/-- A step that begins no stake. -/
theorem stake_carry {c c' : Cpu} {p q : Nat} {x : Option String} (hk : stakeF.imp p q x = true)
    (hp : c.pc = p) (hq : c'.pc = q) (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id) :
    ∀ t, stake c' t → stake c t := by
  subst hp; subst hq
  exact fun t => Fm.imp_sound hl hid hk

/-! ## What a CPU holds -/
'''

NEUTRAL = '''/-! ## The instructions that change nothing the invariant reads -/

/-- The instruction at `p` writes no word, and wherever it goes every
clause, every stake and every held list is carried. -/
def okN (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.noW && (ins.nextPcs p).all fun q =>
    carryOK p q ins.def? none [] 0 locCl && carryOK p q ins.def? none [] 0 globCl &&
    stakeF.imp p q ins.def? &&
    keepOK p q ins.def? [] 0 heldFE && keepOK p q ins.def? [] 0 heldTE &&
    keepOK p q ins.def? [] 0 heldRE

/-- An instruction that passes keeps the invariant. -/
theorem neutral_step {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr} (h : Inv s)
    (hi : progA[(s.cpu k).pc]? = some ins) (hk : okN (s.cpu k).pc ins = true) :
    Inv (step progA s k v) := by
  simp only [okN, Bool.and_eq_true] at hk
  obtain ⟨⟨hpl, hnw⟩, hq⟩ := hk
  have hq := List.all_eq_true.1 hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  simp only [Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hq
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  rw [step_plain hi hpl, exec_noW hnw]
  refine Inv.step_local h k _ hid ?_ ?_ ?_ ?_ ?_ ?_
  · exact LocOK.carry k1 (h.loc k) rfl rfl hl hid trivial
  · exact GlobOK.carry k2 (h.glob k) rfl rfl (fun _ _ => rfl) hl hid trivial
  · exact stake_carry k3 rfl rfl hl hid
  · exact heldF_cnt k4 rfl rfl hl hid
  · exact heldT_cnt k5 rfl rfl hl hid
  · exact heldR_cnt k6 rfl rfl hl hid

/-- The check at a numeral pc, for the kernel. -/
def okAt (p : Nat) : Bool :=
  match progAL[p]? with
  | some ins => okN p ins
  | none => false

/-- **The neutral instructions.** A CPU at a pc that passes the
check keeps the invariant: {neutral} of the {N} pcs, each by `decide` in
its window. -/
theorem neutral_pc {s : Sys n} {k : Fin n} {v : Nat} (h : Inv s) {p : Nat} (hp : (s.cpu k).pc = p)
    (hx : okAt p = true) : Inv (step progA s k v) := by
  unfold okAt at hx
  cases hi : progAL[p]? with
  | none => rw [hi] at hx; exact absurd hx (by simp)
  | some ins =>
    rw [hi] at hx
    rw [← progA_eq, ← hp] at hi
    rw [← hp] at hx
    exact neutral_step h hi hx

/-! ## The clauses and the entries in their own words

What a pc is left to prove of a clause the check excepts, or to
count of an entry, is stated by index (`OblAt`, `HAt`); these open
it. -/
'''

def gen_data():
    o = [DATA_HEAD]
    for r in ROLES:
        o.append(inv.lean_role(r))
    o.append(f'def stakeF : Fm :=\n  {lean_fm(stakeF, "t")}\n'
             'theorem stake_fm (c : Cpu) (t : Nat) : stakeF.eval t c = stake c t := rfl\n')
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
    o += [H.lean() for H in HELD]
    xn = [p for p in range(N) if not FD.neutral(p)]
    o.append(NEUTRAL.replace('{neutral}', str(N - len(xn))).replace('{N}', str(N)))
    o += [H.lean_open() for H in HELD]
    o.append(lean_open_macro('loc_open', LOC) + lean_open_macro('glob_open', GLOB))
    o.append('end Files.Fd\n')
    return '\n'.join(o)

# ---- the windows ----

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/fd_regen.py from files/fd.lean's text; edit the
-- script, not this file.
import files.fd
import model.Clause

/-!
# files/fd_data.lean

files/fd.lean's invariant as data (model/Clause.lean): the roles as
formulas, the clauses of `LocOK` and `GlobOK` as lists, the stakes,
and the three lists of what a CPU holds as entries; each tied to its
definition by a theorem (`*_fm`, `*_at` and `*_flat` by `rfl`,
`LocOK.all` and `LocOK.of_all`), so nothing here is taken on the
script's word. Then what the step theorem uses:

* `LocOK.carry`, `GlobOK.carry`: the clauses a step cannot change
  are carried, by a check the kernel runs on the text; the clauses
  the check excepts are what a pc proves;
* `stake_carry`; `heldF_cnt` and its like (a held list the step
  cannot change), `heldF_sub` and `heldF_split` (the count's change
  is the excepted entries' alone);
* `neutral_pc`: an instruction that changes nothing the invariant
  reads keeps it, by the kernel's check of its text and no tactic.
-/

set_option warningAsError true
-- The generated lambdas bind what some bodies do not use, and the
-- frame proofs carry one simp set whatever the fact reads.
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Files.Fd
open Model

variable {n : Nat}

/-! ## The roles -/
'''

CARRY = '''/-- The clauses of `LocOK` a step cannot change are carried; the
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

/-- A step that begins no stake. -/
theorem stake_carry {c c' : Cpu} {p q : Nat} {x : Option String} (hk : stakeF.imp p q x = true)
    (hp : c.pc = p) (hq : c'.pc = q) (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id) :
    ∀ t, stake c' t → stake c t := by
  subst hp; subst hq
  exact fun t => Fm.imp_sound hl hid hk

/-! ## What a CPU holds -/
'''

NEUTRAL = '''/-! ## The instructions that change nothing the invariant reads -/

/-- The instruction at `p` writes no word, and wherever it goes every
clause, every stake and every held list is carried. -/
def okN (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.noW && (ins.nextPcs p).all fun q =>
    carryOK p q ins.def? none [] 0 locCl && carryOK p q ins.def? none [] 0 globCl &&
    stakeF.imp p q ins.def? &&
    keepOK p q ins.def? [] 0 heldFE && keepOK p q ins.def? [] 0 heldTE &&
    keepOK p q ins.def? [] 0 heldRE

/-- An instruction that passes keeps the invariant. -/
theorem neutral_step {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr} (h : Inv s)
    (hi : progA[(s.cpu k).pc]? = some ins) (hk : okN (s.cpu k).pc ins = true) :
    Inv (step progA s k v) := by
  simp only [okN, Bool.and_eq_true] at hk
  obtain ⟨⟨hpl, hnw⟩, hq⟩ := hk
  have hq := List.all_eq_true.1 hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  simp only [Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hq
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  rw [step_plain hi hpl, exec_noW hnw]
  refine Inv.step_local h k _ hid ?_ ?_ ?_ ?_ ?_ ?_
  · exact LocOK.carry k1 (h.loc k) rfl rfl hl hid trivial
  · exact GlobOK.carry k2 (h.glob k) rfl rfl (fun _ _ => rfl) hl hid trivial
  · exact stake_carry k3 rfl rfl hl hid
  · exact heldF_cnt k4 rfl rfl hl hid
  · exact heldT_cnt k5 rfl rfl hl hid
  · exact heldR_cnt k6 rfl rfl hl hid

/-- The check at a numeral pc, for the kernel. -/
def okAt (p : Nat) : Bool :=
  match progAL[p]? with
  | some ins => okN p ins
  | none => false

/-- **The neutral instructions.** A CPU at a pc that passes the
check keeps the invariant: {neutral} of the {N} pcs, each by `decide` in
its window. -/
theorem neutral_pc {s : Sys n} {k : Fin n} {v : Nat} (h : Inv s) {p : Nat} (hp : (s.cpu k).pc = p)
    (hx : okAt p = true) : Inv (step progA s k v) := by
  unfold okAt at hx
  cases hi : progAL[p]? with
  | none => rw [hi] at hx; exact absurd hx (by simp)
  | some ins =>
    rw [hi] at hx
    rw [← progA_eq, ← hp] at hi
    rw [← hp] at hx
    exact neutral_step h hi hx

/-! ## The clauses and the entries in their own words

What a pc is left to prove of a clause the check excepts, or to
count of an entry, is stated by index (`OblAt`, `HAt`); these open
it. -/
'''

def gen_data():
    o = [DATA_HEAD]
    for r in ROLES:
        o.append(inv.lean_role(r))
    o.append(f'def stakeF : Fm :=\n  {lean_fm(stakeF, "t")}\n'
             'theorem stake_fm (c : Cpu) (t : Nat) : stakeF.eval t c = stake c t := rfl\n')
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
    o += [H.lean() for H in HELD]
    xn = [p for p in range(N) if not FD.neutral(p)]
    o.append(NEUTRAL.replace('{neutral}', str(N - len(xn))).replace('{N}', str(N)))
    o += [H.lean_open() for H in HELD]
    o.append(lean_open_macro('loc_open', LOC) + lean_open_macro('glob_open', GLOB))
    o.append('end Files.Fd\n')
    return '\n'.join(o)

# ---- the windows ----

def opens(p):
    """The old clauses in force at p, by name, and their cut."""
    ls = [cl.name for cl in LOC if inv.may(cl.ante, p)]
    gs = [cl.name for cl in GLOB if inv.may(cl.ante, p)]
    haves = '; '.join([f'have l_{x} := (h.loc k).{x}' for x in ls] +
                      [f'have g_{x} := (h.glob k).{x}' for x in gs])
    names = ' '.join([f'l_{x}' for x in ls] + [f'g_{x}' for x in gs])
    return [haves, f'cut_at hp {names}']

def checks(p):
    """The kernel's checks of the instruction at p against the
    invariant's text, one set a successor."""
    kind, rest = prog[p]
    x, nxt, _ = instr_info(p, prog[p])
    w = wword(prog[p])
    if kind == 'br' and rest.startswith('.tt '): nxt = [p + 1]
    xs = f'(some "{x}")' if x else 'none'
    ws = f'(some "{w}")' if w else 'none'
    out = []
    for q, sfx in zip(nxt, ('', '2')):
        exL = ', '.join(map(str, ex_of(inv, LOC, p, q, x)))
        exG = ', '.join(map(str, ex_of(inv, GLOB, p, q, x, w)))
        out.append(f'have hLC{sfx} : carryOK {p} {q} {xs} none [{exL}] 0 locCl = true := by decide +kernel')
        out.append(f'have hGC{sfx} : carryOK {p} {q} {xs} {ws} [{exG}] 0 globCl = true := by decide +kernel')
        if inv.imp(stakeF, p, q, x):
            out.append(f'have hSC{sfx} : stakeF.imp {p} {q} {xs} = true := by decide +kernel')
        for H, nm in zip(HELD, ('hHF', 'hHT', 'hHR')):
            ex = H.ex(inv, p, q, x)
            exs = ', '.join(map(str, ex))
            if not ex and nm[2] not in MOVES.get(KIND.get(p, 'fd_local hp').split()[0], ''):
                # the list is the same and the macro's goal says no more
                out.append(f'have {nm}0{sfx} : keepOK {p} {q} {xs} [] 0 {H.name}E = true := by decide +kernel')
                continue
            out.append(f'have {nm}{sfx} : keepOK {p} {q} {xs} [{exs}] 0 {H.name}E = true := by decide +kernel')
            if ex:
                tot = ' + '.join(f'HAt {H.name}E c a {i}' for i in ex)
                out.append(f'have {nm}s{sfx} : ∀ c a, hsum c a [{exs}] 0 {H.name}E = {tot} := fun _ _ => rfl')
    return out

def close(pc):
    if pc in DEAD:
        return [f'  · (exfalso; have := (h.loc k).dead; omega)   -- {pc}']
    if neutral(pc):
        return [f'  · exact neutral_pc h hp (by decide +kernel)   -- {pc}']
    ls = opens(pc) + checks(pc) + [KIND.get(pc, 'fd_local hp')]
    return [f'  · {ls[0]}   -- {pc}'] + ['    ' + l for l in ls[1:]]

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/fd_regen.py; edit the script, not this file.
import files.fd_step

/-! The step theorem over files/fd.lean's invariant, windows {a} to {b}. -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Fd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {{n : Nat}}

'''

def window(w):
    return FD.window(w, W * w, min(W * w + W, N))

MODS = [(m + 1, range(3 * m, 3 * m + 3)) for m in range(9)]
assert sum(len(ws) for _, ws in MODS) == (N + W - 1) // W

if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else 'files'
    open(f'{out}/fd_data.lean', 'w').write(gen_data())
    for m, ws in MODS:
        text = HEAD.format(a=ws[0], b=ws[-1]) + '\n'.join(window(w) for w in ws) + '\nend Files.Fd\n'
        open(f'{out}/fd_w{m}.lean', 'w').write(text)
