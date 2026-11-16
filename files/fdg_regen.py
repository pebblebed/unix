# Copyright 2026 Pebblebed Management Company, LLC.
# Regenerate the step theorem's windows over files/fdg.lean's program
# (PLAN.md, c26; HACKING.md, traps: generate the mechanical parts of a
# large module; "Slow step theorems": the clauses carried), from the
# repository root:
#   python3 files/fdg_regen.py
#
# files/fdg_regen.py's shape. It reads the invariant out of
# files/fdg.lean's text (the roles, the clauses of LocOK and GlobOK,
# the stakes in a table and the storages in hand, the three held
# lists; the reader is model/clause_gen.py) and writes
#
#   files/fdg_data.lean  the invariant as data (model/Clause.lean),
#                        each piece proved to be its definition, with
#                        the carry lemmas of this invariant;
#   files/fdg_w1.lean to fdg_w14.lean
#                        forty-two windows of 30 pcs, three to a
#                        module.
#
# A pc whose instruction changes nothing the invariant reads is closed
# by the kernel's check of its text alone (`neutral_pc`). Every other
# pc gets the old clauses in force at it, the kernel's checks of what
# its step cannot change, and the macro of its instruction's kind from
# files/fdg_step.lean. The kinds are found here by the instruction's
# text, so a renumbering of the program moves them with it; the few
# that take a fact of the pc's own (a slot's or a mark's store) are
# told apart by the instruction and the local it indexes with.
import re
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, '.')
from model.clause_gen import *

N = 1251
W = 30

SRC = open('files/fdg.lean').read()
prog = read_prog(SRC, 'progAL')
assert len(prog) == N
TEXT = [k + ' ' + r for k, r in prog]


def at(prefix):
    return [p for p in range(N) if TEXT[p].startswith(prefix)]


KIND = {}
def put(pcs, m):
    for p in pcs:
        assert p not in KIND, (p, KIND[p], m)
        KIND[p] = m
put([0], 'fd_cur hp')
put([1], 'fd_irr hp')
put(at('cas "old" (Ref.at "owner"'), 'fd_acq hp')
put(at('xchg "_" (Ref.at "owner"'), 'fd_rel hp')
put(at('fetchAdd "_" (Ref.at "fcnt"'), 'fd_fget hp')
put(at('cas "ok" (Ref.at "fcnt"'), 'fd_falloc hp')
put(at('cas "sn" (Ref.at "fcnt"'), 'fd_fput hp')
put(at('cas "sn" (Ref.at "refs"'), 'fd_tput hp')
put(at('fetchAdd "_" (Ref.at "refs"'), 'fd_get hp')
put(at('cas "bx" (Ref.scalar "box")'), 'fd_box hp')
put(at('xchg "tab" (Ref.scalar "box")'), 'fd_take hp')
put(at('cas "ok" (Ref.at "tlive"'), 'fd_tlive hp')
put(at('store (Ref.at "refs"'), 'fd_refs1 hp')
put(at('xchg "_" (Ref.at "tlive"'), 'fd_free hp')
put(at('store (Ref.at "cloex"'), 'fd_clx hp')
# the storages
put(at('cas "sk" (Ref.at "slive"'), 'fd_salloc hp')
put(at('xchg "_" (Ref.at "slive"'), 'fd_sfree hp')
put(at('store (Ref.at "pslot"') + at('store (Ref.at "pclx"') + at('store (Ref.at "prsv"'), 'fd_pw hp')
ALZ = ('(fun j _ hj => ⟨g_alT.2.2 j hj, h.alloc_resv k (by simp [allocWin, hp]) hj (by simp [heldR, hp])⟩) '
       '(fun h1 => absurd h1 (by rw [g_alT.2.1]; omega))')
# the copy's allocator runs inside the source's section; the first
# round's has no lock
for p in at('store (Ref.at "cap" (.var "nt"))'):
    put([p], ('fd_capc hp ' if p > 40 else 'fd_cap hp ') + ALZ)
put(at('store (Ref.at "cap" (.var "fdt"))'), 'fd_cap hp (fun j h1 h2 => absurd h2 (by omega)) (fun _ => Or.inr rfl)')
NSH = '(Or.inr ⟨l_nsNZ, Or.inl ⟨by simp [sownN, hp], rfl⟩⟩) (fun e => absurd e l_nsNZ)'
for p in at('store (Ref.at "stor" (.var "nt")) (.var "ns")'):
    put([p], ('fd_storc hp ' if p > 40 else 'fd_stor hp ') + NSH)
put(at('store (Ref.at "stor" (.var "fdt")) (.var "ns")'), 'fd_storg hp ' + NSH)
put(at('store (Ref.at "stor" (.var "fdt")) (.lit 0)'), 'fd_stort hp (Or.inl rfl) (fun _ => g_tdTop.1)')
# a section's loads of the storage and the size: after the acquire's
# loop, or after a growth
for p in at('load "sl" (Ref.at "stor"'):
    t = 'src' if '(.var "src")' in TEXT[p] else 'fdt'
    entry = TEXT[p - 1].startswith('jmp') and TEXT[int(TEXT[p - 1].split()[1])].startswith('br .tt')
    grown = TEXT[p + 1].startswith('assign "n" (.sym "FD_MAX"')
    if entry or grown:
        put([p], f'fd_ld hp "{t}"')
        if entry and TEXT[p + 1].startswith('load "n" (Ref.at "cap"'):
            put([p + 1], f'fd_ld hp "{t}"')
# fd_size's load of the size, the section's one load (c26c)
for p in at('load "r" (Ref.at "cap" (.var "fdt"))'):
    put([p], 'fd_ld hp "fdt"')
# a slot's store: the slot's value before, that a file goes to a slot
# not reserved, and that it goes below the size
NULLV = '(fun hv => absurd rfl hv)'
CAPF = '(fun _ => by rw [g_capF]; exact l_{x})'
def slot_kind(p):
    t = TEXT[p]
    idx = re.search(r'\(\.var "(\w+)"\)\)\) ', t).group(1)
    tbl = re.search(r'\(\.mul \(\.var "(\w+)"\)', t).group(1)
    val = t.rsplit(') ', 1)[1]
    back = TEXT[p - 1]
    if tbl == 'nt':
        return ('fd_slot hp (g_cpFreshA _ (Nat.le_refl _) (by omega)) '
                '(fun _ => h.copy_resv k ⟨by omega, l_ntNZ⟩ (by omega) (by simp [heldR, hp])) '
                '(fun _ => by have := ((h.glob k).cpCap ⟨by omega, l_ntNZ⟩).1; omega)')
    if val.startswith('(.sym "NULL"'):
        old = {'fd': 'g_clF', 'i': 'g_ceS' if back.startswith('assign "f"') else 'g_tdF'}[idx]
        return f'fd_slot hp {old} {NULLV} {NULLV}'
    if idx == 'i':
        return 'fd_slot hp g_inZ (fun _ => g_inRZ) ' + CAPF.format(x='iLtN')
    if idx == 'newfd':
        return 'fd_slot hp g_dpO (fun _ => g_dpRZ) ' + CAPF.format(x='newLtN')
    assert idx == 'fd', t
    return 'fd_slot hp g_cmSZ (fun _ => g_cmRZ) (fun _ => g_cmCap)'
for p in at('store (Ref.at "slot"'):
    put([p], slot_kind(p))
# a mark's store
def own(l):
    return f'(h.resv_own k (held_{l} (by omega) (by omega) (by omega)))'
def empty(l):
    return ('(h.rempty ((s.cpu k).l "fdt" * 1024 + (s.cpu k).l "fd") (by rw [' + own(l)[1:-1] + ']; decide))')
def below(l):
    return ('(h.resv_cap (t := (s.cpu k).l "fdt") (j := (s.cpu k).l "fd") (by omega) (by rw [' + own(l)[1:-1] + ']; decide))')
RB_FROM = at('assign "fd" (.var "rb")')
R2 = {int(re.search(r'r2RZ : c\.pc = (\d+)', SRC).group(1))}
def resv_kind(p):
    t = TEXT[p]
    idx = re.search(r'\(\.var "(\w+)"\)\)\) ', t).group(1)
    if idx == 'i':
        r = 'r2' if p in R2 else 'r1'
        return f'fd_resv hp g_{r}RZ (fun _ => g_{r}SZ) trivial ' + CAPF.format(x='iLtN')
    assert idx == 'fd', t
    # whose slot: the last assignment of `fd` above
    q = max(x for x in at('assign "fd" (.var "r') if x < p)
    l = 'rb' if q in RB_FROM else 'ra'
    commit = TEXT[p + 1].startswith('store (Ref.at "slot"')
    pre = f'(And.intro {empty(l)} {below(l)})' if commit else 'trivial'
    return f'fd_resv hp {own(l)} {NULLV} {pre} {NULLV}'
for p in at('store (Ref.at "resv"'):
    put([p], resv_kind(p))
DEAD = {int(x) for x in re.findall(r'c\.pc ≠ (\d+)', SRC[SRC.index('  dead : c.pc ≠'):SRC.index('  bTab :')])}

# The kinds whose step moves a reference: the list (F, T or R) whose
# count the macro's lemma states with a term beside it. Elsewhere a
# list the step cannot change is closed as an equation of counts
# (`hHF0`), which must not be offered to a goal of another shape.
MOVES = {'fd_slot': 'F', 'fd_fget': 'F', 'fd_fput': 'F', 'fd_falloc': 'F', 'fd_box': 'T',
         'fd_take': 'T', 'fd_get': 'T', 'fd_tput': 'T', 'fd_refs1': 'T', 'fd_resv': 'R'}

# ---- the invariant, read from the text ----

inv = Inv({'NT': 3, 'NF': 3, 'NS': 4})
ROLES = ['hCp', 'hIn', 'hLu', 'hCl', 'hDp', 'hGc', 'hSc', 'hCe', 'hR1', 'hR2', 'hCm', 'hUr', 'hSz', 'holdsL',
         'copyLive', 'allocWin', 'tearing', 'sownN', 'sownO', 'sownS', 'pubWin', 'zLoop', 'zBody', 'zP1', 'zP2', 'zP3',
         'zFull', 'cpyWin', 'putHeld', 'pfDropped', 'ptDropped']
for r in ROLES:
    inv.add_role(r, *read_role(SRC, r))
stakeF = inv.formula(read_role(SRC, 'stake')[1])
sownF = inv.formula(read_role(SRC, 'sown')[1])
# LocOK's two facts of the pc alone are clauses `¬ fact → False`.
LOC = [Clause(inv, 'L', n, t, neg=n in ('pcMax', 'dead')) for n, t in read_struct(SRC, 'LocOK')]
GLOB = [Clause(inv, 'G', n, t) for n, t in read_struct(SRC, 'GlobOK')]
HELD = [Held(inv, h, read_role(SRC, h)[1]) for h in ('heldF', 'heldT', 'heldR')]

FD = Family(inv=inv, loc=LOC, glob=GLOB, prog=prog, kind=KIND, dead=DEAD, local='fd_local hp', moves=MOVES,
            stakes=[back(inv, 'hSC', stakeF, 'stakeF'), back(inv, 'hSO', sownF, 'sownF')],
            held=[(HELD[0], 'hHF', 'F'), (HELD[1], 'hHT', 'T'), (HELD[2], 'hHR', 'R')])

# ---- files/fdg_data.lean ----

DATA_HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/fdg_regen.py from files/fdg.lean's text; edit the
-- script, not this file.
import files.fdg_lem
import model.Clause

/-!
# files/fdg_data.lean

files/fdg.lean's invariant as data (model/Clause.lean): the roles as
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

namespace Files.Fdg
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

/-- A step that takes no storage in hand. -/
theorem sown_carry {c c' : Cpu} {p q : Nat} {x : Option String} (hk : sownF.imp p q x = true)
    (hp : c.pc = p) (hq : c'.pc = q) (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id) :
    ∀ t, sown c' t → sown c t := by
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
    stakeF.imp p q ins.def? && sownF.imp p q ins.def? &&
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
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k3s⟩, k4⟩, k5⟩, k6⟩ := hq
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  rw [step_plain hi hpl, exec_noW hnw]
  refine Inv.step_local h k _ hid ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact LocOK.carry k1 (h.loc k) rfl rfl hl hid trivial
  · exact GlobOK.carry k2 (h.glob k) rfl rfl (fun _ _ => rfl) hl hid trivial
  · exact stake_carry k3 rfl rfl hl hid
  · exact sown_carry k3s rfl rfl hl hid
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
    o.append(f'def sownF : Fm :=\n  {lean_fm(sownF, "x")}\n'
             'theorem sown_fm (c : Cpu) (x : Nat) : sownF.eval x c = sown c x := rfl\n')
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
    o.append('end Files.Fdg\n')
    return '\n'.join(o)

# ---- the windows ----

HEAD = '''-- Copyright 2026 Pebblebed Management Company, LLC.
-- Generated by files/fdg_regen.py; edit the script, not this file.
import files.fdg_step

/-! The step theorem over files/fdg.lean's invariant, windows {a} to {b}. -/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {{n : Nat}}

'''

def window(w):
    return FD.window(w, W * w, min(W * w + W, N))

MODS = [(m + 1, range(3 * m, 3 * m + 3)) for m in range(14)]
assert sum(len(ws) for _, ws in MODS) == (N + W - 1) // W

def one(pc):
    """One pc's closer as a theorem of its own, to work on a failing pc
    without its window (`--one FILE pc...`)."""
    ls = FD.close(pc)
    body = [ls[0].replace('  · ', '  ', 1)] + [l[2:] for l in ls[1:]]
    return (f'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\n'
            f'theorem one_{pc} (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = {pc}) :\n'
            f'    Inv (step progA s k v) := by\n' + '\n'.join(body) + '\n')

if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[1] == '--one':
        open(sys.argv[2], 'w').write(HEAD.format(a=0, b=0) + '\n'.join(one(int(p)) for p in sys.argv[3:])
                                     + '\nend Files.Fdg\n')
        sys.exit(0)
    out = sys.argv[1] if len(sys.argv) > 1 else 'files'
    d = gen_data().replace('simp only [, iff_self]', 'simp only [iff_self]')
    d = d.replace('set_option warningAsError true\n',
        'set_option warningAsError true\n'
        '-- The roles of the storages are disjunctions of some thirty\n'
        '-- ranges; their decidability is past the default sizes.\n'
        'set_option synthInstance.maxSize 4096\n'
        'set_option synthInstance.maxHeartbeats 400000\n', 1)
    open(f'{out}/fdg_data.lean', 'w').write(d)
    for m, ws in MODS:
        text = HEAD.format(a=ws[0], b=ws[-1]) + '\n'.join(window(w) for w in ws) + '\nend Files.Fdg\n'
        open(f'{out}/fdg_w{m}.lean', 'w').write(text)
