-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3

/-!
# scheduler/runqueue3_inv.lean

The invariant of scheduler/runqueue3.lean's program, stated: the roles
a CPU plays by pc, the list witness and what may lag behind it, the
lock, and the statements the theorems prove. Definitions only. That
every reachable state satisfies `Inv` is scheduler/runqueue3_thm.lean's
`inv_reach`, by a theorem a pc (`inv_pcN`: runqueue3_loc, _lock, _w,
_st and _qs.lean). scheduler/runqueue3_sim.py checks each clause
under its name here after every step of its runs.

It is scheduler/runqueue2_inv.lean's invariant at this listing's pcs
(scheduler/runqueue3_mkstep.py has the map), with what the mend
changes:

* `qof[t]` names the queue for as long as the queue has the thread:
  the enqueue writes it by an exchange before it reads the thread's
  level, the insert and the removal leave it alone, and only the pop
  clears it. So a thread whose `qof` is not 0 is on the list its
  words name, or `unlinked`: popped and not yet cleared, in a
  requeue's hands between its removal and its store of the level, or
  in an enqueue's between its exchange and its store of the level.
* the level is no argument: `p` is the scan's result, below `NPRIO`
  because the base is (`prio`, `bsB`, `sqB`).
* the test's modes: 2 and 3 are a lender and a releaser on their way
  to lend_changed (`mode3`, `m64`), `self` tells them apart from 71,
  and a releaser has its thread (`run`) until its enqueue.

That the level a thread is queued at is the level its base and its
lending counts say is the layer over this one,
scheduler/runqueue3_lent.lean.
-/

set_option warningAsError true

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-! ## Roles -/

/-- Holds a ticket for lock `q`: from the fetch-add to the release.
The requeue's three releases are pcs 89, 108 and 137. -/
def holding (c : Cpu) : Prop :=
  (82 ≤ c.pc ∧ c.pc ≤ 89) ∨ (94 ≤ c.pc ∧ c.pc ≤ 108) ∨ (113 ≤ c.pc ∧ c.pc ≤ 143) ∨
  (21 ≤ c.pc ∧ c.pc ≤ 48) ∨ (155 ≤ c.pc ∧ c.pc ≤ 186)
/-- `sv` was just read from `lk_owner[q]`. -/
def freshSv (c : Cpu) : Prop :=
  c.pc = 83 ∨ c.pc = 86 ∨ c.pc = 22 ∨ c.pc = 25 ∨ c.pc = 156 ∨ c.pc = 159
/-- Inside the lock section of queue `q`. -/
def inCrit (c : Cpu) : Prop :=
  (87 ≤ c.pc ∧ c.pc ≤ 89) ∨ (94 ≤ c.pc ∧ c.pc ≤ 108) ∨ (113 ≤ c.pc ∧ c.pc ≤ 143) ∨
  (26 ≤ c.pc ∧ c.pc ≤ 48) ∨ (160 ≤ c.pc ∧ c.pc ≤ 186)

/-- Won the wake CAS for `τ`, not yet at the enqueue. -/
def arr (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 11 ∧ c.l "old" = BLOCKED) ∨ c.pc = 12 ∨ c.pc = 13 ∨ c.pc = 14 ∨
    ((c.pc = 15 ∨ c.pc = 17) ∧ c.l "mode" = 1))
/-- Popped `τ` from a list, not yet claimed. -/
def popped (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ τ ≠ 0 ∧ 40 ≤ c.pc ∧ c.pc ≤ 46
/-- Claimed `τ` and running it, until the block store or the enqueue;
a releaser (mode 3, then `self`) through its lend_changed. -/
def run (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ τ ≠ 0 ∧ ((47 ≤ c.pc ∧ c.pc ≤ 57) ∨ c.pc = 60 ∨
    (c.pc = 61 ∧ (c.l "mode" = 1 ∨ c.l "mode" = 3)) ∨
    ((63 ≤ c.pc ∧ c.pc ≤ 70) ∧ c.l "mode" = 3) ∨
    ((c.pc = 71 ∨ c.pc = 72 ∨ c.pc = 73 ∨ c.pc = 149) ∧ c.l "self" = 1))
/-- About to enqueue `τ`, from any path. -/
def pre (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (c.pc = 63 ∨ c.pc = 150 ∨ c.pc = 151) ∧ c.l "mode" = 1
/-- Inside `sched_enqueue(q, τ)`, up to and including the RUNNABLE store. -/
def enq (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ 152 ≤ c.pc ∧ c.pc ≤ 185
/-- `τ` belongs to CPU `c` and no list owns it (except as `insDone`). -/
def own (c : Cpu) (τ : Nat) : Prop := arr c τ ∨ popped c τ ∨ run c τ ∨ pre c τ ∨ enq c τ
/-- An enqueue has linked `τ` and has not yet made it RUNNABLE. -/
def insDone (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (c.pc = 179 ∨ (183 ≤ c.pc ∧ c.pc ≤ 185))
/-- A requeue has removed `τ` from its level and not yet linked it
into its level. -/
def moving (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (c.pc = 119 ∨ (121 ≤ c.pc ∧ c.pc ≤ 130) ∨ (132 ≤ c.pc ∧ c.pc ≤ 134))
/-- `τ` is linked and its `qlv` is not yet written. -/
def linking (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (c.pc = 179 ∨ c.pc = 183 ∨ c.pc = 184 ∨ c.pc = 131 ∨ c.pc = 135 ∨ c.pc = 136)
/-- `qof[τ]` names the queue and `τ` is not on the list its words
name: popped and not yet cleared (40 to 43); in a requeue's hands
from its removal to its store of the level (119 to 136); in an
enqueue's from its exchange to its store of the level (161 to 184). -/
def unlinked (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((40 ≤ c.pc ∧ c.pc ≤ 43) ∨ (119 ≤ c.pc ∧ c.pc ≤ 136 ∧ c.pc ≠ 120) ∨
    (161 ≤ c.pc ∧ c.pc ≤ 184))
/-- List `i`'s tail word is behind its chain: a head or link was just
written, or its last thread just removed, and the tail store is next. -/
def stale (c : Cpu) (i : Nat) : Prop :=
  c.l "i" = i ∧ (c.pc = 179 ∨ c.pc = 183 ∨ c.pc = 131 ∨ c.pc = 135 ∨ c.pc = 122 ∨
    ((c.pc = 119 ∨ c.pc = 121) ∧ c.l "nx" = 0))
/-- `qprev[b]` is behind the chain: the thread before `b` was just
popped or removed. -/
def prevStale (c : Cpu) (b : Nat) : Prop :=
  c.l "nx" = b ∧ (c.pc = 119 ∨ c.pc = 121 ∨ c.pc = 124 ∨ c.pc = 40 ∨ c.pc = 41)

/-- The list successor: the link word. -/
def Nxt (s : Sys n) (a b : Nat) : Prop := s.g "qnext" a = b

/-! ## The invariant -/

/-- Levels below `m` of queue `q` are empty. -/
def emptyBelow (g : Store) (q m : Nat) : Prop := ∀ p', p' < m → g "qhead" (q * NPRIO + p') = 0

/-- The scan has found `t` at level `lvl`, index `i`, with nothing above it. -/
def found (g : Store) (c : Cpu) : Prop :=
  c.l "t" ≠ 0 ∧ c.l "p" = NPRIO ∧ c.l "lvl" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧
  g "qhead" (c.l "i") = c.l "t" ∧ emptyBelow g (c.l "q") (c.l "lvl")
/-- The scan is at level `p` with nothing found yet. -/
def notFound (g : Store) (c : Cpu) : Prop :=
  c.l "t" = 0 ∧ c.l "p" ≤ NPRIO ∧ emptyBelow g (c.l "q") (c.l "p")

/-- List `L` with the thread between `pv` and `nx` taken out: `pv` is
the last thread before the gap (0 at the head) and `nx` the first
after it (0 at the end). -/
def Gap (L : List Nat) (pv nx : Nat) : Prop :=
  ∃ l1 l2, L = l1 ++ l2 ∧ pv = l1.getLast?.getD 0 ∧ nx = l2.head?.getD 0

/-- What one CPU's locals satisfy at each pc, against the globals and
the list witness (printed by scheduler/runqueue3_mkstep.py). -/
structure CpuOK (g : Store) (Q : Nat → List Nat) (c : Cpu) : Prop where
  /-- The pcs after a jump that no branch targets are never reached. -/
  dead : c.pc ≠ 78 ∧ c.pc ≠ 93 ∧ c.pc ≠ 102 ∧ c.pc ≠ 112 ∧ c.pc ≠ 169
  t4 : (c.pc = 4 ∨ c.pc = 9) → c.l "t" < NTHREADS
  t5 : (c.pc = 5 ∨ c.pc = 6 ∨ (10 ≤ c.pc ∧ c.pc ≤ 17) ∨ (64 ≤ c.pc ∧ c.pc ≤ 150)) → 1 ≤ c.l "t"
  t63 : (c.pc = 63 ∧ 1 < c.l "mode") → 1 ≤ c.l "t"
  mode3 : (c.pc = 6 ∨ c.pc = 15 ∨ c.pc = 17 ∨ c.pc = 55 ∨ c.pc = 59 ∨ c.pc = 61 ∨ c.pc = 63 ∨ (64 ≤ c.pc ∧ c.pc ≤ 70)) → c.l "mode" ≤ 3
  m17 : (c.pc = 15 ∨ c.pc = 17) → c.l "mode" ≤ 1
  m6 : (c.pc = 6) → c.l "mode" = 2
  m55 : (c.pc = 55) → c.l "mode" = 1
  m59 : (c.pc = 59) → c.l "mode" = 0
  m64 : (64 ≤ c.pc ∧ c.pc ≤ 70) → 2 ≤ c.l "mode"
  selfM : (c.pc = 71) → c.l "self" + 2 = c.l "mode" ∧ c.l "mode" ≤ 3
  self1 : (c.pc = 72 ∨ c.pc = 73) → c.l "self" = 1
  self0 : (74 ≤ c.pc ∧ c.pc ≤ 148) → c.l "self" = 0
  selfB : (c.pc = 149) → c.l "self" ≤ 1
  mode150 : (c.pc = 150) → c.l "mode" ≤ 1
  bp13 : (c.pc = 13) → c.l "bp" < NPRIO
  plB : (c.pc = 66 ∨ c.pc = 67 ∨ c.pc = 69) → c.l "pl" < NPRIO
  pRq : (c.pc = 101 ∨ (106 ≤ c.pc ∧ c.pc ≤ 145)) → c.l "p" < NPRIO
  t151 : ((c.pc = 63 ∨ c.pc = 151) ∧ c.l "mode" = 1) → c.l "t" ≠ 0
  tEnq : (152 ≤ c.pc ∧ c.pc ≤ 185) → c.l "t" ≠ 0
  tRun : (51 ≤ c.pc ∧ c.pc ≤ 61) → c.l "t" ≠ 0
  on88 : (c.pc = 88 ∧ c.l "on" = c.l "q" + 1) → g "qof" (c.l "t") = c.l "q" + 1
  ofRq : ((94 ≤ c.pc ∧ c.pc ≤ 108) ∨ (113 ≤ c.pc ∧ c.pc ≤ 143)) → g "qof" (c.l "t") = c.l "q" + 1
  ofEnq : (161 ≤ c.pc ∧ c.pc ≤ 185) → g "qof" (c.l "t") = c.l "q" + 1
  bsB : ((95 ≤ c.pc ∧ c.pc ≤ 105) ∨ (162 ≤ c.pc ∧ c.pc ≤ 172)) → c.l "bs" < NPRIO
  sqB : ((97 ≤ c.pc ∧ c.pc ≤ 100) ∨ c.pc = 103 ∨ (164 ≤ c.pc ∧ c.pc ≤ 167) ∨ c.pc = 170) → c.l "sq" < c.l "bs"
  lv107 : (c.pc = 107 ∨ c.pc = 114) → c.l "lv" = g "qlv" (c.l "t")
  same : (c.pc = 108) → g "qlv" (c.l "t") = c.l "p"
  iRm : (115 ≤ c.pc ∧ c.pc ≤ 124) → c.l "i" = c.l "q" * NPRIO + c.l "lv" ∧ c.l "lv" < NPRIO
  inRm : ((115 ≤ c.pc ∧ c.pc ≤ 118) ∨ c.pc = 120) → c.l "t" ∈ Q (c.l "i")
  pvRm : ((116 ≤ c.pc ∧ c.pc ≤ 118) ∨ c.pc = 120) → c.l "pv" = g "qprev" (c.l "t")
  nxRm : (c.pc = 117 ∨ c.pc = 118 ∨ c.pc = 120) → c.l "nx" = g "qnext" (c.l "t")
  pv118 : (c.pc = 118) → c.l "pv" = 0
  pv120 : (c.pc = 120) → c.l "pv" ≠ 0
  gap : (c.pc = 119 ∨ c.pc = 121 ∨ c.pc = 122 ∨ c.pc = 124) → Gap (Q (c.l "i")) (c.l "pv") (c.l "nx")
  nx122 : (c.pc = 122) → c.l "nx" = 0
  nx124 : (c.pc = 124) → c.l "nx" ≠ 0
  p27 : (c.pc = 27) → c.l "p" = 0
  s21 : (c.pc = 28 ∨ c.pc = 36) → notFound g c ∨ found g c
  s22 : (c.pc = 29) → notFound g c ∧ c.l "p" < NPRIO
  s23 : (c.pc = 30) → notFound g c ∧ c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p"
  s24 : (c.pc = 31 ∨ c.pc = 32) → c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p" ∧ g "qhead" (c.l "i") = c.l "t" ∧ emptyBelow g (c.l "q") (c.l "p")
  s25 : (c.pc = 32) → c.l "t" ≠ 0
  s26 : (c.pc = 33) → c.l "t" ≠ 0 ∧ c.l "lvl" = c.l "p" ∧ c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧ g "qhead" (c.l "i") = c.l "t" ∧ emptyBelow g (c.l "q") (c.l "lvl")
  s27 : (c.pc = 34) → found g c
  s28 : (c.pc = 35) → c.l "t" = 0 ∧ c.l "p" < NPRIO ∧ emptyBelow g (c.l "q") (c.l "p" + 1)
  s30 : (c.pc = 37) → c.l "t" = 0 ∨ found g c
  s31 : (c.pc = 38) → found g c
  s32 : (c.pc = 39) → found g c ∧ c.l "nx" = g "qnext" (c.l "t")
  nx40 : (c.pc = 40 ∨ c.pc = 41) → g "qhead" (c.l "i") = c.l "nx"
  nx41 : (c.pc = 41) → c.l "nx" ≠ 0
  iPop : (c.pc = 40 ∨ c.pc = 41) → c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧ c.l "lvl" < NPRIO
  ofPop : (40 ≤ c.pc ∧ c.pc ≤ 43) → g "qof" (c.l "t") = c.l "q" + 1
  tPop : ((40 ≤ c.pc ∧ c.pc ≤ 44) ∨ c.pc = 46) → c.l "t" ≠ 0
  old47 : (c.pc = 47) → c.l "old" = RUNNABLE
  pIns : (c.pc = 168 ∨ (173 ≤ c.pc ∧ c.pc ≤ 185)) → c.l "p" < NPRIO
  iIns : ((174 ≤ c.pc ∧ c.pc ≤ 185) ∨ (126 ≤ c.pc ∧ c.pc ≤ 143)) → c.l "i" = c.l "q" * NPRIO + c.l "p"
  next0 : ((175 ≤ c.pc ∧ c.pc ≤ 185) ∨ (127 ≤ c.pc ∧ c.pc ≤ 136)) → g "qnext" (c.l "t") = 0
  hh : (c.pc = 176 ∨ c.pc = 128) → c.l "hh" = g "qhead" (c.l "i")
  head0 : (c.pc = 177 ∨ c.pc = 178 ∨ c.pc = 129 ∨ c.pc = 130) → g "qhead" (c.l "i") = 0
  prev0 : (c.pc = 178 ∨ c.pc = 130) → g "qprev" (c.l "t") = 0
  headNe : ((180 ≤ c.pc ∧ c.pc ≤ 182) ∨ (132 ≤ c.pc ∧ c.pc ≤ 134)) → g "qhead" (c.l "i") ≠ 0
  tl : (c.pc = 181 ∨ c.pc = 182 ∨ c.pc = 133 ∨ c.pc = 134) → c.l "tl" = g "qtail" (c.l "i")
  prevTl : (c.pc = 182 ∨ c.pc = 134) → g "qprev" (c.l "t") = c.l "tl"
  last : (c.pc = 179 ∨ (183 ≤ c.pc ∧ c.pc ≤ 185) ∨ c.pc = 131 ∨ (135 ≤ c.pc ∧ c.pc ≤ 143)) → (Q (c.l "i")).getLast? = some (c.l "t")
  lvIns : (c.pc = 185 ∨ (137 ≤ c.pc ∧ c.pc ≤ 143)) → g "qlv" (c.l "t") = c.l "p"

/-- The state word by ownership phase. -/
def RoleOK (g : Store) (c : Cpu) : Prop :=
  (∀ τ, arr c τ → g "state" τ = WAKING) ∧
  (∀ τ, popped c τ → g "state" τ = RUNNABLE) ∧
  (∀ τ, run c τ → g "state" τ = RUNNING) ∧
  (∀ τ, pre c τ ∨ enq c τ → g "state" τ = WAKING ∨ g "state" τ = RUNNING) ∧
  (∀ τ, moving c τ → g "state" τ = RUNNABLE)

/-- One CPU's ticket, against its lock's two words. -/
def LockCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c → owner ≤ c.l "tk" ∧ c.l "tk" < next) ∧
  (freshSv c → c.l "sv" ≤ owner) ∧
  (inCrit c → c.l "tk" = owner)

def LockInv (s : Sys n) : Prop :=
  (∀ q, s.g "lk_owner" q ≤ s.g "lk_next" q) ∧
  (∀ c, LockCpu (s.g "lk_owner" ((s.cpu c).l "q")) (s.g "lk_next" ((s.cpu c).l "q")) (s.cpu c)) ∧
  (∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
     (s.cpu c).l "q" = (s.cpu c').l "q" → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk")

/-- The list witness `Q`, indexed by `q * NPRIO + p`, describes the
state. -/
structure QOK (s : Sys n) (Q : Nat → List Nat) : Prop where
  chain  : ∀ i, Chain (Nxt s) (s.g "qhead" i) (Q i)
  nodup  : ∀ i, (Q i).Nodup
  disj   : ∀ i i' τ, τ ∈ Q i → τ ∈ Q i' → i = i'
  tail   : ∀ i a, (Q i).getLast? = some a → (∀ c, ¬ stale (s.cpu c) i) → s.g "qtail" i = a
  /-- `qprev` is the mirror of the chain: 0 at the head, the thread
  before elsewhere. -/
  mirror : ∀ i l1 b l2, Q i = l1 ++ b :: l2 → (∀ c, ¬ prevStale (s.cpu c) b) →
             s.g "qprev" b = l1.getLast?.getD 0
  /-- A thread on a list says which. -/
  memOf  : ∀ q p τ, p < NPRIO → τ ∈ Q (q * NPRIO + p) → (∀ c, ¬ linking (s.cpu c) τ) →
             s.g "qof" τ = q + 1 ∧ s.g "qlv" τ = p
  /-- A thread that names a queue is on the list it names. -/
  ofMem  : ∀ τ, s.g "qof" τ ≠ 0 → (∀ c, ¬ unlinked (s.cpu c) τ) →
             s.g "qlv" τ < NPRIO ∧ τ ∈ Q ((s.g "qof" τ - 1) * NPRIO + s.g "qlv" τ)
  memS   : ∀ i τ, τ ∈ Q i → (∀ c, ¬ insDone (s.cpu c) τ) →
             s.g "state" τ = RUNNABLE ∧ ∀ c, ¬ own (s.cpu c) τ
  runQ   : ∀ τ, s.g "state" τ = RUNNABLE →
             (∃ i, τ ∈ Q i) ∨ (∃ c, popped (s.cpu c) τ) ∨ ∃ c, moving (s.cpu c) τ
  ownNQ  : ∀ c τ i, own (s.cpu c) τ → ¬ insDone (s.cpu c) τ → τ ∉ Q i
  movNQ  : ∀ c τ i, moving (s.cpu c) τ → τ ∉ Q i
  cpus   : ∀ c, CpuOK s.g Q (s.cpu c)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  lock  : LockInv s
  roles : ∀ c, RoleOK s.g (s.cpu c)
  actO  : ∀ τ, s.g "state" τ = WAKING ∨ s.g "state" τ = RUNNING → ∃ c, own (s.cpu c) τ
  ownU  : ∀ c c' τ, own (s.cpu c) τ → own (s.cpu c') τ → c = c'
  /-- A thread a requeue is moving is owned by no CPU. -/
  movO  : ∀ c c' τ, moving (s.cpu c) τ → ¬ own (s.cpu c') τ
  /-- And moved by one CPU. -/
  movU  : ∀ c c' τ, moving (s.cpu c) τ → moving (s.cpu c') τ → c = c'
  /-- A base is a level. -/
  prio  : ∀ τ, s.g "prio" τ < NPRIO
  q     : ∃ Q : Nat → List Nat, QOK s Q

/-! ## The statements

What the theorems of this family say of a reachable state `s`, each a
definition here; the theorem has the second family's name and the
form `Reach prog (init n) s → P s` (scheduler/runqueue3_thm.lean). -/

/-- `τ` is on the list at index `i`. -/
def onFifo (s : Sys n) (i τ : Nat) : Prop := ∃ L, Chain (Nxt s) (s.g "qhead" i) L ∧ τ ∈ L

/-- `queues_separate`: the lists of every queue and level are
duplicate-free and pairwise disjoint. -/
def Separate (s : Sys n) : Prop :=
  (∀ i L, Chain (Nxt s) (s.g "qhead" i) L → L.Nodup) ∧
  (∀ i i' τ, onFifo s i τ → onFifo s i' τ → i = i')

/-- `runnable_iff`: RUNNABLE is exactly on a list with no CPU in the
middle of enqueueing it, or just popped and not yet claimed, or being
moved by a requeue. -/
def RunnableIff (s : Sys n) : Prop :=
  ∀ τ, s.g "state" τ = RUNNABLE ↔
    ((∃ i, onFifo s i τ) ∧ ∀ c, ¬ insDone (s.cpu c) τ) ∨ (∃ c, popped (s.cpu c) τ) ∨
    ∃ c, moving (s.cpu c) τ

/-- `active_owned`: a WAKING or RUNNING thread is owned by exactly one
CPU. -/
def ActiveOwned (s : Sys n) : Prop :=
  ∀ τ, s.g "state" τ = WAKING ∨ s.g "state" τ = RUNNING →
    ∃ c, own (s.cpu c) τ ∧ ∀ c', own (s.cpu c') τ → c' = c

/-- `owned_off_fifo`: an owned thread is on no list, except inside the
lock section that is enqueueing it. -/
def OwnedOffFifo (s : Sys n) : Prop :=
  ∀ c τ, own (s.cpu c) τ → ¬ insDone (s.cpu c) τ → ∀ i, ¬ onFifo s i τ

/-- `blocked_nowhere`: a BLOCKED thread is owned by nobody, moved by
nobody and on no list. -/
def BlockedNowhere (s : Sys n) : Prop :=
  ∀ τ, s.g "state" τ = BLOCKED →
    (∀ c, ¬ own (s.cpu c) τ) ∧ (∀ c, ¬ moving (s.cpu c) τ) ∧ ∀ i, ¬ onFifo s i τ

/-- `take_is_best`: at the pop (pc 39), `t` is the head of level `lvl`
of queue `q` and every level above it is empty. -/
def TakeIsBest (s : Sys n) : Prop :=
  ∀ c, (s.cpu c).pc = 39 →
    (s.cpu c).l "lvl" < NPRIO ∧
    (s.cpu c).l "i" = (s.cpu c).l "q" * NPRIO + (s.cpu c).l "lvl" ∧
    (∃ L, Chain (Nxt s) (s.g "qhead" ((s.cpu c).l "i")) ((s.cpu c).l "t" :: L)) ∧
    (∀ p', p' < (s.cpu c).l "lvl" → s.g "qhead" ((s.cpu c).l "q" * NPRIO + p') = 0)

/-- `claim_wins`: the claim after a pop never fails. -/
def ClaimWins (s : Sys n) : Prop :=
  ∀ c, ((s.cpu c).pc = 46 → s.g "state" ((s.cpu c).l "t") = RUNNABLE) ∧
       ((s.cpu c).pc = 47 → (s.cpu c).l "old" = RUNNABLE)

/-- `lock_exclusive`: no two CPUs are inside the same queue's lock
section. -/
def LockExclusive (s : Sys n) : Prop :=
  ∀ c c', inCrit (s.cpu c) → inCrit (s.cpu c') → (s.cpu c).l "q" = (s.cpu c').l "q" → c = c'

/-- The requeue's theorem (`requeue_moves`): at either release that
returns 1 (pc 108, already at the level; pc 143, moved), `t` is
RUNNABLE on the list of level `p` of queue `q`, the lock's queue, and
its membership words say so. `p` is the level the requeue's scan
returned; that it is the thread's level is runqueue3_lent.lean's. A
requeue that returns 0 (pcs 76 and 89) has written no list word
(scheduler/runqueue3_zero.lean). -/
def Requeued (s : Sys n) : Prop :=
  ∀ c, ((s.cpu c).pc = 108 ∨ (s.cpu c).pc = 143) →
    onFifo s ((s.cpu c).l "q" * NPRIO + (s.cpu c).l "p") ((s.cpu c).l "t") ∧
    s.g "qof" ((s.cpu c).l "t") = (s.cpu c).l "q" + 1 ∧
    s.g "qlv" ((s.cpu c).l "t") = (s.cpu c).l "p" ∧
    s.g "state" ((s.cpu c).l "t") = RUNNABLE

end Scheduler.RunQueue3
