-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm

/-!
# proc/mm_inv.lean

The invariant of proc/mm.lean's program, stated (PLAN.md, p7;
proc/INVARIANTS.md, "One mm a space"). Definitions and the initial
state; proc/mm_step.lean proves it across a step and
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
* of a group (`g`, `cg`, `a`): a thread counted in it (`thrT`: a
  CPU that is its thread, a thread counted and not yet runnable, a
  thread taken up and not yet named), and the two windows in which a
  group's mm word is set with no thread counted (`gW`: proc_new's,
  between the word and the count; the last thread's, between the
  count and the word); and a thread past its exec's mark (`exT`:
  from the compare-and-swap that took the mark to the exchange
  that clears it, the wait for the other threads between);
* of the thread record: reserved (`rsvW`).

The clauses (`Inv`), for an mm, a space or a group `x` that is not
zero:

    count  refs x = the groups whose mm word is x + heldM + fillM
    alive  mlive x = alM + tdA + tdB + ffM with refs x zero; else
           mlive x = 1 and the four are zero
    nosp   mspace x = 0: no group's, none complete in a hand, at
           most one hand filling it
    sp     mspace x not 0: allocated, in no window without a space
    td     in a teardown before the exchange, mspace x is not 0
    space  slive x = the mms whose space word is x + heldS, at most 1
    thr    gnt x = thrT + (1 if tbox names x)
    grp    with gnt x zero, gmm x is not 0 exactly if gW is 1, and
           gW is at most 1; else gmm x is not 0 and gW is 0
    box    rsvW is 1 if tbox is reserved, else 0
    ex     gex x = exT, at most 1: one thread of a group past the
           mark (PLAN.md, x-exec-two-threads)

and four facts of a CPU about words it alone keeps (`GlobOK`): its
`current`; the lock it holds; `uses`: from its read of its group's
mm word to the end of its call on that mm (a memory call, mm_get,
mm_fork), the word still names that mm; `sole`: from exec's read of
one thread to its switch, the group's count is one. The last two
are what the callers give: the word changes only by the group's one
remaining thread.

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
  (if c.l "n" = x ∧ ((24 ≤ c.pc ∧ c.pc ≤ 28) ∨ (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (c.pc = 34 ∧ c.l "ok" ≠ 0) ∨ c.pc = 37) then 1 else 0) +
  (if c.l "n" = x ∧ ((86 ≤ c.pc ∧ c.pc ≤ 90) ∨ (92 ≤ c.pc ∧ c.pc ≤ 100) ∨ c.pc = 102) then 1 else 0) +
  (if c.l "n" = x ∧ (c.pc = 127 ∨ c.pc = 158 ∨ c.pc = 159 ∨ ((c.pc = 160 ∨ c.pc = 161) ∧ c.l "ns" ≠ 0)) then 1 else 0) +
  (if c.l "n" = x ∧ ((166 ≤ c.pc ∧ c.pc ≤ 170) ∨ (172 ≤ c.pc ∧ c.pc ≤ 174) ∨ (c.pc = 175 ∧ c.l "ok" ≠ 0) ∨ c.pc = 178) then 1 else 0) +
  (if c.l "mm" = x ∧ c.pc = 126 then 1 else 0) +
  (if c.l "pt" = x ∧ (c.pc ≤ 186 ∨ (c.pc = 187 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 188 ∨ c.pc = 189 ∨ (c.pc = 190 ∧ c.l "sn" ≠ c.l "ov") ∨ 199 ≤ c.pc) then 1 else 0)

/-- A reference to mm `x`, a record with no space yet, in the hand. -/
def fillM (c : Cpu) (x : Nat) : Nat :=
  (if c.l "n" = x ∧ (c.pc = 19 ∨ (21 ≤ c.pc ∧ c.pc ≤ 23) ∨ c.pc = 81 ∨ (83 ≤ c.pc ∧ c.pc ≤ 85)) then 1 else 0) +
  (if c.l "n" = x ∧ (c.pc = 133 ∨ c.pc = 135 ∨ c.pc = 136 ∨ (138 ≤ c.pc ∧ c.pc ≤ 157) ∨ ((160 ≤ c.pc ∧ c.pc ≤ 162) ∧ c.l "ns" = 0)) then 1 else 0)

/-- Allocating mm `x`: between the allocator's exchange and its count. -/
def alM (c : Cpu) (x : Nat) : Nat :=
  (if c.l "n" = x ∧ ((c.pc = 17 ∧ c.l "ok" = 0) ∨ c.pc = 18 ∨ (c.pc = 79 ∧ c.l "ok" = 0) ∨ c.pc = 80 ∨ (c.pc = 131 ∧ c.l "ok" = 0) ∨ c.pc = 132) then 1 else 0)

/-- The last put of mm `x`, before its space is taken out. -/
def tdA (c : Cpu) (x : Nat) : Nat :=
  (if c.l "mm" = x ∧ (((c.pc = 187 ∨ c.pc = 190) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 191 ∧ c.l "ov" = 1) ∨ c.pc = 194) then 1 else 0)

/-- The last put of mm `x`, after. -/
def tdB (c : Cpu) (x : Nat) : Nat :=
  (if c.l "mm" = x ∧ (195 ≤ c.pc ∧ c.pc ≤ 197) then 1 else 0)

/-- mm_fork's free of a copy `x` that got no space. -/
def ffM (c : Cpu) (x : Nat) : Nat :=
  (if c.l "n" = x ∧ c.pc = 163 then 1 else 0)

/-- Space `x`'s reference in the hand. -/
def heldS (c : Cpu) (x : Nat) : Nat :=
  (if c.l "S" = x ∧ ((c.pc = 9 ∧ c.l "ok" = 0) ∨ (12 ≤ c.pc ∧ c.pc ≤ 23) ∨ (c.pc = 25 ∧ c.l "n" = 0) ∨ c.pc = 26) then 1 else 0) +
  (if c.l "S" = x ∧ ((c.pc = 71 ∧ c.l "ok" = 0) ∨ (74 ≤ c.pc ∧ c.pc ≤ 85) ∨ (c.pc = 87 ∧ c.l "n" = 0) ∨ c.pc = 88) then 1 else 0) +
  (if c.l "ns" = x ∧ ((c.pc = 152 ∧ c.l "ok" = 0) ∨ (155 ≤ c.pc ∧ c.pc ≤ 157)) then 1 else 0) +
  (if c.l "sp" = x ∧ c.pc = 195 then 1 else 0)

/-- A thread counted in group `x`. -/
def thrT (c : Cpu) (x : Nat) : Nat :=
  (if c.l "g" = x ∧ (c.pc ≤ 107 ∨ (c.pc = 108 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 109 ∨ c.pc = 110 ∨ (c.pc = 111 ∧ c.l "sn" ≠ c.l "ov") ∨ 116 ≤ c.pc) then 1 else 0) +
  (if c.l "cg" = x ∧ (c.pc = 36 ∨ (39 ≤ c.pc ∧ c.pc ≤ 41) ∨ c.pc = 122 ∨ c.pc = 177 ∨ c.pc = 180 ∨ c.pc = 181) then 1 else 0) +
  (if c.l "a" = x ∧ ((c.pc = 48 ∧ c.l "bx" = c.l "a") ∨ c.pc = 49) then 1 else 0)

/-- Group `x`'s mm word set with no thread counted. -/
def gW (c : Cpu) (x : Nat) : Nat :=
  (if c.l "cg" = x ∧ ((c.pc = 34 ∧ c.l "ok" = 0) ∨ c.pc = 35 ∨ (c.pc = 175 ∧ c.l "ok" = 0) ∨ c.pc = 176) then 1 else 0) +
  (if c.l "g" = x ∧ (((c.pc = 108 ∨ c.pc = 111) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 112 ∧ c.l "ov" = 1) ∨ c.pc = 113) then 1 else 0)

/-- The thread of group `x` that holds its exec's mark: from the
compare-and-swap that took it to the exchange that clears it. -/
def exT (c : Cpu) (x : Nat) : Nat :=
  (if c.l "g" = x ∧ ((c.pc = 94 ∧ c.l "ok" = 0) ∨ (95 ≤ c.pc ∧ c.pc ≤ 99)) then 1 else 0)

/-- The thread record reserved. -/
def rsvW (c : Cpu) : Nat :=
  (if (c.pc = 118 ∧ c.l "bx" = 0) ∨ (119 ≤ c.pc ∧ c.pc ≤ 181) then 1 else 0)

/-- This CPU's thread owns the lock `l`. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 60 ∧ c.l "old" = 0) ∨ c.pc = 61 ∨ c.pc = 64 ∨ c.pc = 65 ∨ (c.pc = 144 ∧ c.l "old" = 0) ∨ c.pc = 145 ∨ (148 ≤ c.pc ∧ c.pc ≤ 160)

/-- From the read of the group's mm word to the end of the call on
that mm: a memory call's, and clone's mm_get or mm_fork. -/
abbrev usesP (p : Nat) : Prop := (55 ≤ p ∧ p ≤ 66) ∨ (124 ≤ p ∧ p ≤ 161)

/-! ## The invariant -/

/-- The per-CPU facts about locals. -/
structure LocOK (c : Cpu) : Prop where
  gLe : c.l "g" ≤ NG
  gZ : ((5 ≤ c.pc ∧ c.pc ≤ 41) ∨ (45 ≤ c.pc ∧ c.pc ≤ 49)) → c.l "g" = 0
  gNZ : ((53 ≤ c.pc ∧ c.pc ≤ 115) ∨ (117 ≤ c.pc ∧ c.pc ≤ 182)) → c.l "g" ≠ 0
  ptZ : (c.pc ≤ 37 ∨ (45 ≤ c.pc ∧ c.pc ≤ 51) ∨ (53 ≤ c.pc ∧ c.pc ≤ 100) ∨ c.pc = 102 ∨ (105 ≤ c.pc ∧ c.pc ≤ 113) ∨ (117 ≤ c.pc ∧ c.pc ≤ 170) ∨ (172 ≤ c.pc ∧ c.pc ≤ 178) ∨ 199 ≤ c.pc) → c.l "pt" = 0
  ptMm : (185 ≤ c.pc ∧ c.pc ≤ 197) → c.l "mm" = c.l "pt"
  ptNZ : (184 ≤ c.pc ∧ c.pc ≤ 197) → c.l "pt" ≠ 0
  lMm : ((56 ≤ c.pc ∧ c.pc ≤ 66) ∨ (140 ≤ c.pc ∧ c.pc ≤ 161)) → c.l "l" = c.l "mm"
  me : (c.pc = 57 ∨ c.pc = 141) → c.l "me" = c.id
  self : ((58 ≤ c.pc ∧ c.pc ≤ 63) ∨ (142 ≤ c.pc ∧ c.pc ≤ 147)) → c.l "self" = c.id + 1
  aLe : c.pc = 46 → c.l "a" ≤ NG + 1
  aB : (47 ≤ c.pc ∧ c.pc ≤ 49) → 1 ≤ c.l "a" ∧ c.l "a" ≤ NG
  cgC : (c.pc = 32 ∨ c.pc = 173) → c.l "cg" < NG
  cgB : ((33 ≤ c.pc ∧ c.pc ≤ 35) ∨ (174 ≤ c.pc ∧ c.pc ≤ 176)) → 1 ≤ c.l "cg" ∧ c.l "cg" ≤ NG
  cgLe : (c.pc = 36 ∨ (39 ≤ c.pc ∧ c.pc ≤ 41) ∨ c.pc = 122 ∨ (167 ≤ c.pc ∧ c.pc ≤ 181)) → c.l "cg" ≤ NG
  cgNZ : (c.pc = 40 ∨ c.pc = 41) → c.l "cg" ≠ 0
  cgG : (c.pc = 121 ∨ c.pc = 122) → c.l "cg" = c.l "g"
  nC : (c.pc = 15 ∨ c.pc = 16 ∨ c.pc = 77 ∨ c.pc = 78 ∨ c.pc = 129 ∨ c.pc = 130) → c.l "n" ≤ NM
  nNZ : (c.pc = 16 ∨ c.pc = 23 ∨ c.pc = 24 ∨ (31 ≤ c.pc ∧ c.pc ≤ 33) ∨ c.pc = 78 ∨ c.pc = 85 ∨ c.pc = 86 ∨ (93 ≤ c.pc ∧ c.pc ≤ 100) ∨ c.pc = 102 ∨ c.pc = 130 ∨ (139 ≤ c.pc ∧ c.pc ≤ 163) ∨ (168 ≤ c.pc ∧ c.pc ≤ 174)) → c.l "n" ≠ 0
  sNZ : ((14 ≤ c.pc ∧ c.pc ≤ 23) ∨ (76 ≤ c.pc ∧ c.pc ≤ 85)) → c.l "S" ≠ 0
  nsNZ : (157 ≤ c.pc ∧ c.pc ≤ 159) → c.l "ns" ≠ 0
  sZ : (c.pc = 11 ∨ c.pc = 73) → c.l "S" = 0
  nsZ : (c.pc = 154 ∨ c.pc = 162) → c.l "ns" = 0
  nZ : (c.pc = 137 ∨ c.pc = 165) → c.l "n" = 0
  cgZ : (167 ≤ c.pc ∧ c.pc ≤ 171) → c.l "cg" = 0
  dead : (c.pc = 138 ∨ c.pc = 193) → False
  spNZ : c.pc = 195 → c.l "sp" ≠ 0

/-- The per-CPU facts about shared words the CPU alone keeps. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  holds : holdsL c → g "owner" (c.l "l") = c.id + 1
  uses : usesP c.pc → g "gmm" (c.l "g") = c.l "mm"
  sole : (((c.pc = 96 ∨ c.pc = 98) ∧ c.l "nt" = 1) ∨ c.pc = 99 ∨ c.pc = 100) → g "gnt" (c.l "g") = 1

/-- The groups whose mm word is `x`. -/
abbrev grpOf (g : Store) (x : Nat) : Nat := countBelow g "gmm" x (NG + 1)
/-- The mms whose space word is `x`. -/
abbrev mmOf (g : Store) (x : Nat) : Nat := countBelow g "mspace" x (NM + 1)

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
  glob := fun c => by constructor <;> simp [init, holdsL]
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
