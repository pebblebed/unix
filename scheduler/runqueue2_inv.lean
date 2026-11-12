-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2

/-!
# scheduler/runqueue2_inv.lean

The invariant of scheduler/runqueue2.lean's program, stated: the roles
a CPU plays by pc, the list witness and what may lag behind it, the
lock, and the statements the modules built on the run queue read.
Definitions only. That every reachable state satisfies `Inv` is
scheduler/runqueue2_thm.lean's `inv_reach`, by a theorem a pc
(`inv_pcN`: runqueue2_loc, _lock, _w, _st and _qs.lean), and the
statements at the end of this module are its theorems there under
the first runqueue.lean's names. scheduler/runqueue2_sim.py checks
each clause under its name here after every step of its runs.

The names are the first runqueue.lean's wherever the thing named
survives (`holding`, `inCrit`, `arr`, `popped`, `run`, `pre`, `enq`,
`own`, `insDone`, `stale`, `Nxt`, `found`, `notFound`, `CpuOK`,
`RoleOK`, `LockCpu`, `LockInv`, `QOK`, `Inv`, `onFifo`), at this
program's pcs.

## The witness and what lags

`Q i` is the list at index `i = q * NPRIO + p`. The forward chain
from `qhead[i]` through `qnext` is `Q i` after every step: each body
changes the list with one store (the head or a link). The other
words catch up inside the same lock section, and until they do the
CPU that owes the store plays a role that excuses the clause:

    stale      the tail word, after an insert's link or a removal of
               the last thread
    prevStale  `qprev` of the thread now following the gap, after a
               pop or a removal
    linking    `qlv` and `qof` of a thread just linked
    unlinked   `qof` of a thread just popped or removed
    insDone    the state word of a thread an enqueue has linked
    moving     a requeue's thread between its removal and its
               insert: RUNNABLE, on no list, and owned by no CPU

## What changes against runqueue.lean

`runnable_iff` gains the third case, `moving`. `take_is_best` is at
pc 94, `claim_wins` at pcs 101 and 102. The requeue's statement,
`Requeued`, is new: at either release that returns 1 the thread is
on the list of the level asked, of the queue locked, and its
membership words say so.
-/

set_option warningAsError true

namespace Scheduler.RunQueue2
open Model

variable {n : Nat}

/-! ## Roles -/

/-- Holds a ticket for lock `q`: from the fetch-add to the release.
The requeue's three releases are pcs 21, 28 and 59. -/
def holding (c : Cpu) : Prop :=
  (14 ≤ c.pc ∧ c.pc ≤ 21) ∨ (26 ≤ c.pc ∧ c.pc ≤ 28) ∨ (33 ≤ c.pc ∧ c.pc ≤ 59) ∨
  (76 ≤ c.pc ∧ c.pc ≤ 103) ∨ (120 ≤ c.pc ∧ c.pc ≤ 139)
/-- `sv` was just read from `lk_owner[q]`. -/
def freshSv (c : Cpu) : Prop :=
  c.pc = 15 ∨ c.pc = 18 ∨ c.pc = 77 ∨ c.pc = 80 ∨ c.pc = 121 ∨ c.pc = 124
/-- Inside the lock section of queue `q`. -/
def inCrit (c : Cpu) : Prop :=
  (19 ≤ c.pc ∧ c.pc ≤ 21) ∨ (26 ≤ c.pc ∧ c.pc ≤ 28) ∨ (33 ≤ c.pc ∧ c.pc ≤ 59) ∨
  (81 ≤ c.pc ∧ c.pc ≤ 103) ∨ (125 ≤ c.pc ∧ c.pc ≤ 139)

/-- Won the wake CAS for `τ`, not yet at the enqueue. -/
def arr (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 68 ∧ c.l "old" = BLOCKED) ∨ c.pc = 69 ∨
    ((c.pc = 70 ∨ c.pc = 72) ∧ c.l "mode" = 1))
/-- Popped `τ` from a list, not yet claimed. -/
def popped (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ τ ≠ 0 ∧ 95 ≤ c.pc ∧ c.pc ≤ 101
/-- Claimed `τ` and running it, until the block store or the enqueue. -/
def run (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ τ ≠ 0 ∧ ((102 ≤ c.pc ∧ c.pc ≤ 109) ∨
    ((c.pc = 110 ∨ c.pc = 113) ∧ c.l "mode" = 1) ∨ c.pc = 111)
/-- About to enqueue `τ`, from either path. -/
def pre (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ c.pc = 115 ∧ c.l "mode" = 1
/-- Inside `sched_enqueue(τ, p)`, up to and including the RUNNABLE store. -/
def enq (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ 116 ≤ c.pc ∧ c.pc ≤ 138
/-- `τ` belongs to CPU `c` and no list owns it (except as `insDone`). -/
def own (c : Cpu) (τ : Nat) : Prop := arr c τ ∨ popped c τ ∨ run c τ ∨ pre c τ ∨ enq c τ
/-- An enqueue has linked `τ` and has not yet made it RUNNABLE. -/
def insDone (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (c.pc = 131 ∨ (135 ≤ c.pc ∧ c.pc ≤ 138))
/-- A requeue has removed `τ` from its level and not yet linked it
into the level asked. -/
def moving (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (c.pc = 39 ∨ (41 ≤ c.pc ∧ c.pc ≤ 51) ∨ (53 ≤ c.pc ∧ c.pc ≤ 55))
/-- `τ` is linked and its `qlv` and `qof` are not yet both written. -/
def linking (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (c.pc = 131 ∨ (135 ≤ c.pc ∧ c.pc ≤ 137) ∨ c.pc = 52 ∨ (56 ≤ c.pc ∧ c.pc ≤ 58))
/-- `τ` is off its list and its `qof` still names the queue. -/
def unlinked (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((95 ≤ c.pc ∧ c.pc ≤ 98) ∨ c.pc = 39 ∨ (41 ≤ c.pc ∧ c.pc ≤ 45))
/-- List `i`'s tail word is behind its chain: a head or link was just
written, or its last thread just removed, and the tail store is next. -/
def stale (c : Cpu) (i : Nat) : Prop :=
  c.l "i" = i ∧ (c.pc = 131 ∨ c.pc = 135 ∨ c.pc = 52 ∨ c.pc = 56 ∨ c.pc = 42 ∨
    ((c.pc = 39 ∨ c.pc = 41) ∧ c.l "nx" = 0))
/-- `qprev[b]` is behind the chain: the thread before `b` was just
popped or removed. -/
def prevStale (c : Cpu) (b : Nat) : Prop :=
  c.l "nx" = b ∧ (c.pc = 39 ∨ c.pc = 41 ∨ c.pc = 44 ∨ c.pc = 95 ∨ c.pc = 96)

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
the list witness. -/
structure CpuOK (g : Store) (Q : Nat → List Nat) (c : Cpu) : Prop where
  /-- The pcs after a jump that no branch targets are never reached. -/
  dead   : c.pc ≠ 10 ∧ c.pc ≠ 25 ∧ c.pc ≠ 32
  /- thread and level chosen -/
  t4     : (c.pc = 4 ∨ c.pc = 66) → c.l "t" < NTHREADS
  t5     : ((5 ≤ c.pc ∧ c.pc ≤ 61) ∨ (67 ≤ c.pc ∧ c.pc ≤ 72)) → 1 ≤ c.l "t"
  pRq    : (6 ≤ c.pc ∧ c.pc ≤ 61) → c.l "p" < NPRIO
  t49    : (c.pc = 115 ∧ c.l "mode" = 1) → c.l "t" ≠ 0
  tEnq   : (116 ≤ c.pc ∧ c.pc ≤ 138) → c.l "t" ≠ 0
  tRun   : (106 ≤ c.pc ∧ c.pc ≤ 113) → c.l "t" ≠ 0
  mode63 : c.pc = 63 → c.l "mode" = 0
  /- the requeue: the second read of `qof`, under the lock -/
  on20   : (c.pc = 20 ∧ c.l "on" = c.l "q" + 1) → g "qof" (c.l "t") = c.l "q" + 1
  ofRq   : ((26 ≤ c.pc ∧ c.pc ≤ 28) ∨ (33 ≤ c.pc ∧ c.pc ≤ 45)) → g "qof" (c.l "t") = c.l "q" + 1
  lv27   : (c.pc = 27 ∨ c.pc = 34) → c.l "lv" = g "qlv" (c.l "t")
  same   : c.pc = 28 → g "qlv" (c.l "t") = c.l "p"
  /- the removal -/
  iRm    : (35 ≤ c.pc ∧ c.pc ≤ 45) → c.l "i" = c.l "q" * NPRIO + c.l "lv" ∧ c.l "lv" < NPRIO
  inRm   : ((35 ≤ c.pc ∧ c.pc ≤ 38) ∨ c.pc = 40) → c.l "t" ∈ Q (c.l "i")
  pvRm   : ((36 ≤ c.pc ∧ c.pc ≤ 38) ∨ c.pc = 40) → c.l "pv" = g "qprev" (c.l "t")
  nxRm   : (c.pc = 37 ∨ c.pc = 38 ∨ c.pc = 40) → c.l "nx" = g "qnext" (c.l "t")
  pv38   : c.pc = 38 → c.l "pv" = 0
  pv40   : c.pc = 40 → c.l "pv" ≠ 0
  gap    : (c.pc = 39 ∨ c.pc = 41 ∨ c.pc = 42 ∨ c.pc = 44) →
             Gap (Q (c.l "i")) (c.l "pv") (c.l "nx")
  nx42   : c.pc = 42 → c.l "nx" = 0
  nx44   : c.pc = 44 → c.l "nx" ≠ 0
  of0    : ((46 ≤ c.pc ∧ c.pc ≤ 58) ∨ c.pc = 131 ∨ (135 ≤ c.pc ∧ c.pc ≤ 137)) →
             g "qof" (c.l "t") = 0
  /- the scan and the pop -/
  p82    : c.pc = 82 → c.l "p" = 0
  s21    : (c.pc = 83 ∨ c.pc = 91) → notFound g c ∨ found g c
  s22    : c.pc = 84 → notFound g c ∧ c.l "p" < NPRIO
  s23    : c.pc = 85 → notFound g c ∧ c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p"
  s24    : (c.pc = 86 ∨ c.pc = 87) → c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p" ∧
             g "qhead" (c.l "i") = c.l "t" ∧ emptyBelow g (c.l "q") (c.l "p")
  s25    : c.pc = 87 → c.l "t" ≠ 0
  s26    : c.pc = 88 → c.l "t" ≠ 0 ∧ c.l "lvl" = c.l "p" ∧ c.l "p" < NPRIO ∧
             c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧ g "qhead" (c.l "i") = c.l "t" ∧
             emptyBelow g (c.l "q") (c.l "lvl")
  s27    : c.pc = 89 → found g c
  s28    : c.pc = 90 → c.l "t" = 0 ∧ c.l "p" < NPRIO ∧ emptyBelow g (c.l "q") (c.l "p" + 1)
  s30    : c.pc = 92 → c.l "t" = 0 ∨ found g c
  s31    : c.pc = 93 → found g c
  s32    : c.pc = 94 → found g c ∧ c.l "nx" = g "qnext" (c.l "t")
  nx95   : (c.pc = 95 ∨ c.pc = 96) → g "qhead" (c.l "i") = c.l "nx"
  nx96   : c.pc = 96 → c.l "nx" ≠ 0
  iPop   : (c.pc = 95 ∨ c.pc = 96) → c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧ c.l "lvl" < NPRIO
  ofPop  : (95 ≤ c.pc ∧ c.pc ≤ 98) → g "qof" (c.l "t") = c.l "q" + 1
  tPop   : ((95 ≤ c.pc ∧ c.pc ≤ 99) ∨ c.pc = 101) → c.l "t" ≠ 0
  old102 : c.pc = 102 → c.l "old" = RUNNABLE
  /- the insert, the enqueue's (125 to 137) and the requeue's (46 to 58) -/
  pIns   : (117 ≤ c.pc ∧ c.pc ≤ 138) → c.l "p" < NPRIO
  iIns   : ((126 ≤ c.pc ∧ c.pc ≤ 138) ∨ (47 ≤ c.pc ∧ c.pc ≤ 59)) →
             c.l "i" = c.l "q" * NPRIO + c.l "p"
  next0  : ((127 ≤ c.pc ∧ c.pc ≤ 138) ∨ (48 ≤ c.pc ∧ c.pc ≤ 58)) → g "qnext" (c.l "t") = 0
  hh     : (c.pc = 128 ∨ c.pc = 49) → c.l "hh" = g "qhead" (c.l "i")
  head0  : (c.pc = 129 ∨ c.pc = 130 ∨ c.pc = 50 ∨ c.pc = 51) → g "qhead" (c.l "i") = 0
  prev0  : (c.pc = 130 ∨ c.pc = 51) → g "qprev" (c.l "t") = 0
  headNe : ((132 ≤ c.pc ∧ c.pc ≤ 134) ∨ (53 ≤ c.pc ∧ c.pc ≤ 55)) → g "qhead" (c.l "i") ≠ 0
  tl     : (c.pc = 133 ∨ c.pc = 134 ∨ c.pc = 54 ∨ c.pc = 55) → c.l "tl" = g "qtail" (c.l "i")
  prevTl : (c.pc = 134 ∨ c.pc = 55) → g "qprev" (c.l "t") = c.l "tl"
  last   : (c.pc = 131 ∨ (135 ≤ c.pc ∧ c.pc ≤ 138) ∨ c.pc = 52 ∨ (56 ≤ c.pc ∧ c.pc ≤ 59)) →
             (Q (c.l "i")).getLast? = some (c.l "t")
  lvIns  : (c.pc = 137 ∨ c.pc = 58) → g "qlv" (c.l "t") = c.l "p"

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
  q     : ∃ Q : Nat → List Nat, QOK s Q

/-! ## The statements owed

What the theorems of this family will say of a reachable state `s`,
each a definition here. The theorem keeps runqueue.lean's name
(`queues_separate`, `runnable_iff`, `active_owned`, `owned_off_fifo`,
`blocked_nowhere`, `take_is_best`, `claim_wins`, `lock_exclusive`)
and has the form `Reach prog (init n) s → P s`. -/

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

/-- `take_is_best`: at the pop (pc 94), `t` is the head of level `lvl`
of queue `q` and every level above it is empty. -/
def TakeIsBest (s : Sys n) : Prop :=
  ∀ c, (s.cpu c).pc = 94 →
    (s.cpu c).l "lvl" < NPRIO ∧
    (s.cpu c).l "i" = (s.cpu c).l "q" * NPRIO + (s.cpu c).l "lvl" ∧
    (∃ L, Chain (Nxt s) (s.g "qhead" ((s.cpu c).l "i")) ((s.cpu c).l "t" :: L)) ∧
    (∀ p', p' < (s.cpu c).l "lvl" → s.g "qhead" ((s.cpu c).l "q" * NPRIO + p') = 0)

/-- `claim_wins`: the claim after a pop never fails. -/
def ClaimWins (s : Sys n) : Prop :=
  ∀ c, ((s.cpu c).pc = 101 → s.g "state" ((s.cpu c).l "t") = RUNNABLE) ∧
       ((s.cpu c).pc = 102 → (s.cpu c).l "old" = RUNNABLE)

/-- `lock_exclusive`: no two CPUs are inside the same queue's lock
section. -/
def LockExclusive (s : Sys n) : Prop :=
  ∀ c c', inCrit (s.cpu c) → inCrit (s.cpu c') → (s.cpu c).l "q" = (s.cpu c').l "q" → c = c'

/-- The requeue's theorem (`requeue_moves`, new): at either release
that returns 1 (pc 28, already at the level; pc 59, moved), `t` is
RUNNABLE on the list of level `p` of queue `q`, the lock's queue, and
its membership words say so. A requeue that returns 0 (pcs 8 and 21)
has written no list word: that half is a fact of the listing, stated
with the step theorem. -/
def Requeued (s : Sys n) : Prop :=
  ∀ c, ((s.cpu c).pc = 28 ∨ (s.cpu c).pc = 59) →
    onFifo s ((s.cpu c).l "q" * NPRIO + (s.cpu c).l "p") ((s.cpu c).l "t") ∧
    s.g "qof" ((s.cpu c).l "t") = (s.cpu c).l "q" + 1 ∧
    s.g "qlv" ((s.cpu c).l "t") = (s.cpu c).l "p" ∧
    s.g "state" ((s.cpu c).l "t") = RUNNABLE

end Scheduler.RunQueue2
