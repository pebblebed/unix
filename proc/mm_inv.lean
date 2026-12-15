-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm

/-!
# proc/mm_inv.lean

The invariant of proc/mm.lean's program, stated (PLAN.md, p7 and
PEB-1121; proc/INVARIANTS.md, "One mm a space"). Definitions and the
initial state; proc/mm_step.lean proves it across a step and
proc/mm_thm.lean has the theorems.

## The shape

Everything that is said of a shared word is an equation between the
word and sums over the CPUs of what each has of it, a role read off
its pc and its locals (`cpuSum`, model/Count.lean), or follows from
such equations. A step of one CPU then moves each sum by what that
CPU's role was and is (`cpuSum_upd`), and nothing has to be proved
again of the CPUs that did not move. The roles:

* of an mm (`n`, `mm`, `pt`): a reference in the hand, complete
  (`heldM`: taken by mm_get, mm_new or mm_fork and not yet a
  group's or put; taken off a group and not yet put) or of a record
  that has no space yet (`fillM`: mm_new and mm_fork between the
  allocator and the store of the space); and the three windows in
  which a record is allocated with no reference: its allocation
  (`alM`), the last put's teardown before and after it takes the
  space out (`tdA`, `tdB`), and mm_fork's free of a copy that got no
  space (`ffM`);
* of a space (`S`, `ns`, `sp`): its reference in the hand (`heldS`),
  between vm/'s making and the store into an mm, and between the
  last put's exchange and space_put;
* of a vnode (`E`, `ex`, `ev`): a reference in the hand (`heldV`),
  between taking a reference and handing it to an mm (`mm_new`,
  `mm_fork`) or to `vext`, and between taking it off an mm (`mm_put`)
  or off `vext` and `vnode_put`;
* of a group (`g`, `cg`, `a`): a thread counted in it (`thrT`: a
  CPU that is its thread, a thread counted and not yet runnable, a
  thread taken up and not yet named), and the two windows in which a
  group's mm word is set with no thread counted (`gW`: proc_new's,
  between the word and the count; the last thread's, between the
  count and the word); and a thread past its exec's mark (`exT`:
  from the compare-and-swap that took the mark to the exchange
  that clears it, the wait for the other threads between);
* of the thread record: reserved (`rsvW`).

The clauses (`Inv`), for an mm, a space, a vnode or a group `x` that
is not zero:

    count   refs x = the groups whose mm word is x + heldM + fillM
    alive   mlive x = alM + tdA + tdB + ffM with refs x zero; else
            mlive x = 1 and the four are zero
    nosp    mspace x = 0: no group's, none complete in a hand, at
            most one hand filling it
    sp      mspace x not 0: allocated, in no window without a space
    td      in a teardown before the exchange, mspace x is not 0
    exClean mexe x not 0: allocated, in no window without an exe
    space   slive x = the mms whose space word is x + heldS, at most 1
    vnode   vcnt x = the mms whose exe word is x + heldV + vext x
    thr     gnt x = thrT + (1 if tbox names x)
    grp     with gnt x zero, gmm x is not 0 exactly if gW is 1, and
            gW is at most 1; else gmm x is not 0 and gW is 0
    box     rsvW is 1 if tbox is reserved, else 0
    ex      gex x = exT, at most 1: one thread of a group past the
            mark (PLAN.md, x-exec-two-threads)

and the per-CPU facts about words it alone keeps (`GlobOK`): its
`current`; the lock it holds; `uses`: from its read of its group's
mm word to the end of its call on that mm (a memory call, mm_get,
mm_fork), the word still names that mm; `usesE`: in mm_fork between
reading `mm->exe` and `vnode_get(ex)`, `mm->exe` still names `ex`;
`exZ`: a fresh mm being filled has `mexe = 0` until it stores `exe`;
`putExZ`: the last put's teardown has `mexe = 0` after taking `exe`
out; `sole`: from exec's read of one thread to its switch, the
group's count is one.

Every clause of `LocOK` and `GlobOK` is `range of the pc → fact` or
a fact alone, one clause a line, and every role is a sum of
`(if condition then 1 else 0)`, one term a line, so that
proc/mm_ref_sim.py reads them from this text and runs them on
executions: a clause is run before it is proved, and the two
readings are of one text.
-/

set_option warningAsError true

namespace Proc.Mm
open Model

/-! ## Roles -/

/-- A complete reference to mm `x` in the hand. -/
def heldM (c : Cpu) (x : Nat) : Nat :=
  (if c.l "n" = x ∧ ((32 ≤ c.pc ∧ c.pc ≤ 38) ∨ (46 ≤ c.pc ∧ c.pc ≤ 49) ∨ (c.pc = 50 ∧ c.l "ok" ≠ 0) ∨ c.pc = 53) then 1 else 0) +
  (if c.l "n" = x ∧ ((110 ≤ c.pc ∧ c.pc ≤ 116) ∨ (124 ≤ c.pc ∧ c.pc ≤ 132) ∨ c.pc = 134) then 1 else 0) +
  (if c.l "n" = x ∧ (c.pc = 183 ∨ c.pc = 219 ∨ c.pc = 220 ∨ ((c.pc = 221 ∨ c.pc = 222) ∧ c.l "ns" ≠ 0)) then 1 else 0) +
  (if c.l "n" = x ∧ ((227 ≤ c.pc ∧ c.pc ≤ 231) ∨ (233 ≤ c.pc ∧ c.pc ≤ 235) ∨ (c.pc = 236 ∧ c.l "ok" ≠ 0) ∨ c.pc = 239) then 1 else 0) +
  (if c.l "mm" = x ∧ c.pc = 182 then 1 else 0) +
  (if c.l "pt" = x ∧ (c.pc ≤ 247 ∨ (c.pc = 248 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 249 ∨ c.pc = 250 ∨ (c.pc = 251 ∧ c.l "sn" ≠ c.l "ov") ∨ 269 ≤ c.pc) then 1 else 0)

/-- A reference to mm `x`, a record with no space yet, in the hand. -/
def fillM (c : Cpu) (x : Nat) : Nat :=
  (if c.l "n" = x ∧ (c.pc = 26 ∨ (28 ≤ c.pc ∧ c.pc ≤ 31) ∨ c.pc = 104 ∨ (106 ≤ c.pc ∧ c.pc ≤ 109)) then 1 else 0) +
  (if c.l "n" = x ∧ (c.pc = 189 ∨ c.pc = 191 ∨ c.pc = 192 ∨ (194 ≤ c.pc ∧ c.pc ≤ 218) ∨ ((221 ≤ c.pc ∧ c.pc ≤ 223) ∧ c.l "ns" = 0)) then 1 else 0)

/-- Allocating mm `x`: between the allocator's exchange and its count. -/
def alM (c : Cpu) (x : Nat) : Nat :=
  (if c.l "n" = x ∧ ((c.pc = 24 ∧ c.l "ok" = 0) ∨ c.pc = 25 ∨ (c.pc = 102 ∧ c.l "ok" = 0) ∨ c.pc = 103 ∨ (c.pc = 187 ∧ c.l "ok" = 0) ∨ c.pc = 188) then 1 else 0)

/-- The last put of mm `x`, before its space is taken out. -/
def tdA (c : Cpu) (x : Nat) : Nat :=
  (if c.l "mm" = x ∧ (((c.pc = 248 ∨ c.pc = 251) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 252 ∧ c.l "ov" = 1) ∨ (255 ≤ c.pc ∧ c.pc ≤ 256)) then 1 else 0)

/-- The last put of mm `x`, after. -/
def tdB (c : Cpu) (x : Nat) : Nat :=
  (if c.l "mm" = x ∧ (257 ≤ c.pc ∧ c.pc ≤ 267) then 1 else 0)

/-- mm_fork's free of a copy `x` that got no space. -/
def ffM (c : Cpu) (x : Nat) : Nat :=
  (if c.l "n" = x ∧ c.pc = 224 then 1 else 0)

/-- Space `x`'s reference in the hand. -/
def heldS (c : Cpu) (x : Nat) : Nat :=
  (if c.l "S" = x ∧ ((c.pc = 13 ∧ c.l "ok" = 0) ∨ (16 ≤ c.pc ∧ c.pc ≤ 31) ∨ ((c.pc = 33 ∨ c.pc = 34) ∧ c.l "n" = 0) ∨ c.pc = 35) then 1 else 0) +
  (if c.l "S" = x ∧ ((c.pc = 91 ∧ c.l "ok" = 0) ∨ (94 ≤ c.pc ∧ c.pc ≤ 109) ∨ ((c.pc = 111 ∨ c.pc = 112) ∧ c.l "n" = 0) ∨ c.pc = 113) then 1 else 0) +
  (if c.l "ns" = x ∧ ((c.pc = 208 ∧ c.l "ok" = 0) ∨ (211 ≤ c.pc ∧ c.pc ≤ 218)) then 1 else 0) +
  (if c.l "sp" = x ∧ c.pc = 257 then 1 else 0)

/-- Vnode `x`'s reference in the hand. -/
def heldV (c : Cpu) (x : Nat) : Nat :=
  (if c.l "E" = x ∧ ((9 ≤ c.pc ∧ c.pc ≤ 30) ∨ ((33 ≤ c.pc ∧ c.pc ≤ 38) ∧ c.l "n" = 0) ∨ c.pc = 39 ∨ c.pc = 40 ∨ (c.pc = 41 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 42 ∨ c.pc = 43 ∨ (c.pc = 44 ∧ c.l "sn" ≠ c.l "ov")) then 1 else 0) +
  (if c.l "E" = x ∧ ((87 ≤ c.pc ∧ c.pc ≤ 108) ∨ ((111 ≤ c.pc ∧ c.pc ≤ 116) ∧ c.l "n" = 0) ∨ c.pc = 117 ∨ c.pc = 118 ∨ (c.pc = 119 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 120 ∨ c.pc = 121 ∨ (c.pc = 122 ∧ c.l "sn" ≠ c.l "ov")) then 1 else 0) +
  (if c.l "ev" = x ∧ (c.pc = 153 ∨ (c.pc = 162 ∧ c.l "es" = c.l "eo") ∨ c.pc = 163 ∨ c.pc = 164 ∨ (c.pc = 165 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 166 ∨ c.pc = 167 ∨ (c.pc = 168 ∧ c.l "sn" ≠ c.l "ov")) then 1 else 0) +
  (if c.l "ex" = x ∧ (c.pc = 216 ∨ c.pc = 256 ∨ c.pc = 257 ∨ c.pc = 258 ∨ c.pc = 259 ∨ c.pc = 260 ∨ (c.pc = 261 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 262 ∨ c.pc = 263 ∨ (c.pc = 264 ∧ c.l "sn" ≠ c.l "ov")) then 1 else 0)

/-- A thread counted in group `x`. -/
def thrT (c : Cpu) (x : Nat) : Nat :=
  (if c.l "g" = x ∧ (c.pc ≤ 139 ∨ (c.pc = 140 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 141 ∨ c.pc = 142 ∨ (c.pc = 143 ∧ c.l "sn" ≠ c.l "ov") ∨ 148 ≤ c.pc) then 1 else 0) +
  (if c.l "cg" = x ∧ (c.pc = 52 ∨ (55 ≤ c.pc ∧ c.pc ≤ 57) ∨ c.pc = 178 ∨ c.pc = 238 ∨ c.pc = 241 ∨ c.pc = 242) then 1 else 0) +
  (if c.l "a" = x ∧ ((c.pc = 64 ∧ c.l "bx" = c.l "a") ∨ c.pc = 65) then 1 else 0)

/-- Group `x`'s mm word set with no thread counted. -/
def gW (c : Cpu) (x : Nat) : Nat :=
  (if c.l "cg" = x ∧ ((c.pc = 50 ∧ c.l "ok" = 0) ∨ c.pc = 51 ∨ (c.pc = 236 ∧ c.l "ok" = 0) ∨ c.pc = 237) then 1 else 0) +
  (if c.l "g" = x ∧ (((c.pc = 140 ∨ c.pc = 143) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 144 ∧ c.l "ov" = 1) ∨ c.pc = 145) then 1 else 0)

/-- The thread of group `x` that holds its exec's mark: from the
compare-and-swap that took it to the exchange that clears it. -/
def exT (c : Cpu) (x : Nat) : Nat :=
  (if c.l "g" = x ∧ ((c.pc = 126 ∧ c.l "ok" = 0) ∨ (127 ≤ c.pc ∧ c.pc ≤ 131)) then 1 else 0)

/-- The thread record reserved. -/
def rsvW (c : Cpu) : Nat :=
  (if (c.pc = 174 ∧ c.l "bx" = 0) ∨ (175 ≤ c.pc ∧ c.pc ≤ 242) then 1 else 0)

/-- This CPU's thread owns the lock `l`. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 76 ∧ c.l "old" = 0) ∨ c.pc = 77 ∨ c.pc = 80 ∨ c.pc = 81 ∨ (c.pc = 200 ∧ c.l "old" = 0) ∨ c.pc = 201 ∨ (204 ≤ c.pc ∧ c.pc ≤ 221)

/-- Filling a fresh mm whose `exe` word has not yet been written. -/
def exZeroP (c : Cpu) : Prop :=
  c.pc = 26 ∨ ((c.pc = 28 ∨ c.pc = 29) ∧ c.l "n" ≠ 0) ∨ c.pc = 30 ∨ c.pc = 104 ∨ ((c.pc = 106 ∨ c.pc = 107) ∧ c.l "n" ≠ 0) ∨ c.pc = 108 ∨ c.pc = 189 ∨ ((c.pc = 191 ∨ c.pc = 192) ∧ c.l "n" ≠ 0) ∨ (195 ≤ c.pc ∧ c.pc ≤ 216) ∨ ((221 ≤ c.pc ∧ c.pc ≤ 223) ∧ c.l "ns" = 0)

/-- From the read of the group's mm word to the end of the call on
that mm: a memory call's, and clone's mm_get or mm_fork. -/
abbrev usesP (p : Nat) : Prop := (71 ≤ p ∧ p ≤ 82) ∨ (180 ≤ p ∧ p ≤ 222)

/-- In mm_fork, between reading `mm->exe` and `vnode_get(ex)`. -/
abbrev forkUsesE (p : Nat) : Prop := p = 214 ∨ p = 215

/-- In mm_put's teardown, after `mm->exe` has been exchanged for NULL
and before `mm->space` is taken out. -/
abbrev putAfterEx (p : Nat) : Prop := 256 ≤ p ∧ p ≤ 256

/-! ## The invariant -/

/-- The per-CPU facts about locals. -/
structure LocOK (c : Cpu) : Prop where
  gLe : c.l "g" ≤ NG
  gZ : ((5 ≤ c.pc ∧ c.pc ≤ 57) ∨ (61 ≤ c.pc ∧ c.pc ≤ 65)) → c.l "g" = 0
  gNZ : ((69 ≤ c.pc ∧ c.pc ≤ 147) ∨ (149 ≤ c.pc ∧ c.pc ≤ 243)) → c.l "g" ≠ 0
  ptZ : (c.pc ≤ 53 ∨ (61 ≤ c.pc ∧ c.pc ≤ 67) ∨ (69 ≤ c.pc ∧ c.pc ≤ 132) ∨ c.pc = 134 ∨ (137 ≤ c.pc ∧ c.pc ≤ 145) ∨ (149 ≤ c.pc ∧ c.pc ≤ 231) ∨ (233 ≤ c.pc ∧ c.pc ≤ 239) ∨ 269 ≤ c.pc) → c.l "pt" = 0
  ptMm : (246 ≤ c.pc ∧ c.pc ≤ 267) → c.l "mm" = c.l "pt"
  ptNZ : (245 ≤ c.pc ∧ c.pc ≤ 267) → c.l "pt" ≠ 0
  lMm : ((72 ≤ c.pc ∧ c.pc ≤ 82) ∨ (196 ≤ c.pc ∧ c.pc ≤ 222)) → c.l "l" = c.l "mm"
  me : (c.pc = 73 ∨ c.pc = 197) → c.l "me" = c.id
  self : ((74 ≤ c.pc ∧ c.pc ≤ 79) ∨ (198 ≤ c.pc ∧ c.pc ≤ 203)) → c.l "self" = c.id + 1
  aLe : c.pc = 62 → c.l "a" ≤ NG + 1
  aB : (63 ≤ c.pc ∧ c.pc ≤ 65) → 1 ≤ c.l "a" ∧ c.l "a" ≤ NG
  cgC : (c.pc = 48 ∨ c.pc = 234) → c.l "cg" < NG
  cgB : ((49 ≤ c.pc ∧ c.pc ≤ 51) ∨ (235 ≤ c.pc ∧ c.pc ≤ 237)) → 1 ≤ c.l "cg" ∧ c.l "cg" ≤ NG
  cgLe : (c.pc = 52 ∨ (55 ≤ c.pc ∧ c.pc ≤ 57) ∨ c.pc = 178 ∨ (228 ≤ c.pc ∧ c.pc ≤ 242)) → c.l "cg" ≤ NG
  cgNZ : (c.pc = 56 ∨ c.pc = 57) → c.l "cg" ≠ 0
  cgG : (c.pc = 177 ∨ c.pc = 178) → c.l "cg" = c.l "g"
  nC : (c.pc = 22 ∨ c.pc = 23 ∨ c.pc = 100 ∨ c.pc = 101 ∨ c.pc = 185 ∨ c.pc = 186) → c.l "n" ≤ NM
  nNZ : (c.pc = 23 ∨ c.pc = 24 ∨ c.pc = 25 ∨ c.pc = 26 ∨ c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 32 ∨ (47 ≤ c.pc ∧ c.pc ≤ 49) ∨ c.pc = 101 ∨ c.pc = 102 ∨ c.pc = 103 ∨ c.pc = 104 ∨ c.pc = 108 ∨ c.pc = 109 ∨ c.pc = 110 ∨ (125 ≤ c.pc ∧ c.pc ≤ 132) ∨ c.pc = 134 ∨ c.pc = 186 ∨ c.pc = 187 ∨ c.pc = 188 ∨ c.pc = 189 ∨ (195 ≤ c.pc ∧ c.pc ≤ 224) ∨ (229 ≤ c.pc ∧ c.pc ≤ 235)) → c.l "n" ≠ 0
  sNZ : ((19 ≤ c.pc ∧ c.pc ≤ 35) ∨ (97 ≤ c.pc ∧ c.pc ≤ 113)) → c.l "S" ≠ 0
  nsNZ : (213 ≤ c.pc ∧ c.pc ≤ 220) → c.l "ns" ≠ 0
  sZ : (c.pc = 15 ∨ c.pc = 93) → c.l "S" = 0
  nsZ : (c.pc = 210 ∨ c.pc = 223) → c.l "ns" = 0
  nZ : (c.pc = 18 ∨ c.pc = 19 ∨ c.pc = 20 ∨ c.pc = 35 ∨ c.pc = 36 ∨ (39 ≤ c.pc ∧ c.pc ≤ 45) ∨ c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 98 ∨ c.pc = 113 ∨ c.pc = 114 ∨ (117 ≤ c.pc ∧ c.pc ≤ 123) ∨ c.pc = 193 ∨ c.pc = 226) → c.l "n" = 0
  cgZ : (228 ≤ c.pc ∧ c.pc ≤ 232) → c.l "cg" = 0
  dead : (c.pc = 194 ∨ c.pc = 254) → False
  spNZ : c.pc = 257 → c.l "sp" ≠ 0
  eNZ : (c.pc = 8 ∨ c.pc = 9 ∨ (39 ≤ c.pc ∧ c.pc ≤ 44) ∨ c.pc = 86 ∨ c.pc = 87 ∨ (117 ≤ c.pc ∧ c.pc ≤ 122)) → c.l "E" ≠ 0
  exNZ : (c.pc = 215 ∨ c.pc = 216 ∨ (259 ≤ c.pc ∧ c.pc ≤ 264)) → c.l "ex" ≠ 0
  evNZ : (c.pc = 152 ∨ c.pc = 153 ∨ (159 ≤ c.pc ∧ c.pc ≤ 168)) → c.l "ev" ≠ 0
  eoNZ : (c.pc = 161 ∨ c.pc = 162) → c.l "eo" ≠ 0

/-- The per-CPU facts about shared words the CPU alone keeps. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  holds : holdsL c → g "owner" (c.l "l") = c.id + 1
  uses : usesP c.pc → g "gmm" (c.l "g") = c.l "mm"
  usesE : forkUsesE c.pc → g "mexe" (c.l "mm") = c.l "ex"
  exZ : exZeroP c → g "mexe" (c.l "n") = 0
  putExZ : putAfterEx c.pc → g "mexe" (c.l "mm") = 0
  sole : (((c.pc = 128 ∨ c.pc = 130) ∧ c.l "nt" = 1) ∨ c.pc = 131 ∨ c.pc = 132) → g "gnt" (c.l "g") = 1

/-- The groups whose mm word is `x`. -/
abbrev grpOf (g : Store) (x : Nat) : Nat := countBelow g "gmm" x (NG + 1)
/-- The mms whose space word is `x`. -/
abbrev mmOf (g : Store) (x : Nat) : Nat := countBelow g "mspace" x (NM + 1)
/-- The mms whose executable vnode word is `x`. -/
abbrev exOf (g : Store) (x : Nat) : Nat := countBelow g "mexe" x (NM + 1)

variable {n : Nat}

/-- The sum over the CPUs of a role at `x`. -/
abbrev sumR (s : Sys n) (r : Cpu → Nat → Nat) (x : Nat) : Nat := cpuSum s.cpu (fun c => r c x)

/-- 1 if `a` is `b`. -/
def eq1 (a b : Nat) : Nat := if a = b then 1 else 0

theorem eq1_spec (a b : Nat) : (a = b ∧ eq1 a b = 1) ∨ (a ≠ b ∧ eq1 a b = 0) := by
  unfold eq1; by_cases h : a = b <;> simp [h]

/-- The clauses of an mm `x`, over the sums of its six roles: a
complete reference held (`H`), a filling one (`F`), and the windows
of allocation (`A`), of the last put before and after the space is
taken out (`TA`, `TB`) and of mm_fork's free (`FF`). -/
structure MmOK (g : Store) (x H F A TA TB FF : Nat) : Prop where
  /-- An mm's count is the groups whose mm it is and the references
  in a hand. -/
  count : g "refs" x = grpOf g x + H + F
  /-- An mm with no reference is allocated exactly in the windows;
  one with a reference is allocated and in none. -/
  alive0 : g "refs" x = 0 → g "mlive" x = A + TA + TB + FF
  alive1 : g "refs" x ≠ 0 → g "mlive" x = 1 ∧ A + TA + TB + FF = 0
  /-- A record with no space is no group's, in no hand complete, and
  in at most one hand at all. -/
  nosp : g "mspace" x = 0 → grpOf g x = 0 ∧ H = 0 ∧ F ≤ 1
  /-- A record with a space is allocated and in none of the windows
  in which it has none. -/
  sp : g "mspace" x ≠ 0 → g "mlive" x = 1 ∧ F + A + TB + FF = 0
  /-- The last put finds a space. -/
  td : 1 ≤ TA → g "mspace" x ≠ 0
  /-- A record with an executable vnode is allocated and in none of
  the windows in which it has none. -/
  exClean : g "mexe" x ≠ 0 → g "mlive" x = 1 ∧ A + TB + FF = 0

/-- The clauses of a group `x`, over the sums of its two roles: the
threads counted in it (`T`) and the windows in which its mm word is
set with none (`W`). -/
structure GrOK (g : Store) (x T W : Nat) : Prop where
  /-- A group's count of threads is its threads: counted, and the
  one in the thread record. -/
  thrB : g "tbox" 0 = x → g "gnt" x = T + 1
  thrN : g "tbox" 0 ≠ x → g "gnt" x = T
  /-- A group's mm word is set while it has a thread, and in the two
  windows; with no thread, in one of them at most. -/
  grp0 : g "gnt" x = 0 → (g "gmm" x = 0 ∧ W = 0) ∨ (g "gmm" x ≠ 0 ∧ W = 1)
  grp1 : g "gnt" x ≠ 0 → g "gmm" x ≠ 0 ∧ W = 0

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  loc : ∀ c, LocOK (s.cpu c)
  glob : ∀ c, GlobOK s.g (s.cpu c)
  mm : ∀ x, 1 ≤ x → MmOK s.g x (sumR s heldM x) (sumR s fillM x) (sumR s alM x) (sumR s tdA x)
    (sumR s tdB x) (sumR s ffM x)
  mlive1 : ∀ x, s.g "mlive" x ≤ 1
  /-- Only a record of the test's is ever allocated. -/
  mliveB : ∀ x, NM < x → s.g "mlive" x = 0
  /-- A space has its reference while an mm names it or it is in a
  hand; one of the two, once. -/
  space : ∀ x, 1 ≤ x → s.g "slive" x = mmOf s.g x + sumR s heldS x
  slive1 : ∀ x, s.g "slive" x ≤ 1
  /-- A vnode's count is the mms whose executable vnode it is, the
  references in a hand, and external holders' references. -/
  vnode : ∀ x, 1 ≤ x → s.g "vcnt" x = exOf s.g x + sumR s heldV x + s.g "vext" x
  gr : ∀ x, 1 ≤ x → x ≤ NG → GrOK s.g x (sumR s thrT x) (sumR s gW x)
  /-- The thread record is reserved by one CPU. -/
  box : (s.g "tbox" 0 = NG + 1 → cpuSum s.cpu rsvW = 1) ∧ (s.g "tbox" 0 ≠ NG + 1 → cpuSum s.cpu rsvW = 0)
  boxB : s.g "tbox" 0 ≤ NG + 1
  /-- A group's mark is its threads past the mark: one at most. -/
  ex : ∀ x, 1 ≤ x → s.g "gex" x = sumR s exT x
  ex1 : ∀ x, s.g "gex" x ≤ 1

/-! ## The initial state -/

theorem countBelow_init (w : String) (x : Nat) (hx : 1 ≤ x) : ∀ m, countBelow (fun _ _ => 0) w x m = 0
  | 0 => rfl
  | m + 1 => by
    simp only [countBelow, countBelow_init w x hx m]
    have : (0 : Nat) ≠ x := by omega
    simp [this]

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  loc := fun c => by constructor <;> simp [init, NG, NM]
  glob := fun c => by constructor <;> simp [init, holdsL, exZeroP]
  mm := fun x hx => by
    have h0 : (0 : Nat) ≠ x := by omega
    have e : ∀ r ∈ [heldM, fillM, alM, tdA, tdB, ffM], sumR (init n) r x = 0 := by
      intro r hr
      apply cpuSum_eq_zero
      intro c
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with e | e | e | e | e | e <;> subst e <;>
        simp [init, heldM, fillM, alM, tdA, tdB, ffM, h0]
    rw [e heldM (by simp), e fillM (by simp), e alM (by simp), e tdA (by simp), e tdB (by simp),
      e ffM (by simp)]
    constructor <;> simp [init, grpOf, countBelow_init _ x hx]
  mlive1 := fun _ => by simp [init]
  mliveB := fun _ _ => rfl
  space := fun x hx => by
    have h0 : (0 : Nat) ≠ x := by omega
    have e : sumR (init n) heldS x = 0 := cpuSum_eq_zero (fun c => by simp [init, heldS, h0])
    rw [e]; simp [init, mmOf, countBelow_init _ x hx]
  slive1 := fun _ => by simp [init]
  vnode := fun x hx => by
    have h0 : (0 : Nat) ≠ x := by omega
    have e : sumR (init n) heldV x = 0 := cpuSum_eq_zero (fun c => by simp [init, heldV, h0])
    rw [e]; simp [init, exOf, countBelow_init _ x hx]
  gr := fun x hx _ => by
    have h0 : (0 : Nat) ≠ x := by omega
    have e1 : sumR (init n) thrT x = 0 := cpuSum_eq_zero (fun c => by simp [init, thrT, h0])
    have e2 : sumR (init n) gW x = 0 := cpuSum_eq_zero (fun c => by simp [init, gW, h0])
    rw [e1, e2]; constructor <;> simp [init, h0]
  box := by
    have e : cpuSum (init n).cpu rsvW = 0 := cpuSum_eq_zero (fun c => by simp [init, rsvW])
    rw [e]; simp [init, NG]
  boxB := by simp [init]
  ex := fun x hx => by
    have h0 : (0 : Nat) ≠ x := by omega
    have e : sumR (init n) exT x = 0 := cpuSum_eq_zero (fun c => by simp [init, exT, h0])
    rw [e]; simp [init]
  ex1 := fun _ => by simp [init]

end Proc.Mm
