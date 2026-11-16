-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock

/-!
# concurrency/lendlock_inv.lean

The first invariant of concurrency/lendlock.lean's listing, stated:
the part of concurrency/lend_walk2_inv.lean's `Inv` that reads only
the lock's owner words, the stacks of locks the threads hold and the
chain locks' two words, at this program's pcs (PLAN.md, "G8a").
Definitions only; concurrency/lendlock_step.lean proves it of every
reachable state and has the theorems.

This is a layer, not the whole. lend_walk2_inv.lean's other clauses
(`asleepAbove`, `sleepSt`, `stOn`, `woke`, `xAbove`, `l2Above`,
`ownerPinned`, `Popped`) are NOT here, and cannot be proved of this
program before the queue's lists are: in lend_walk2.lean a release
finds the thread it pops by scanning the `on` words, here it reads
the head of a level's list, and that the thread at a head is asleep
on the lock is the queue's invariant (turnstile2_inv.lean's
`ListsOK`, of these pcs); and in lend_walk2.lean a release always
takes the chain lock, here it returns by the fast path when the flag
reads 0, and that a walker's owner does not is `waiters_flagged`,
which at the release's clear of the flag (pc 341) reads the queue's
count. PLAN.md, "G8a", has the order of what is left.

What is as in the family: which chain a CPU holds is read off its pc
and locals (`Holds`); a thread's locks are a stack through `below`,
its `top` the highest lock it owns. What is this program's:

* the chain a ticket is for is the local `b` in the lock's own two
  sections (adaptive.lean's name) and `ch` in the walk's hop
  (`wch`);
* the release has a fast path (237 to 238, the flag read as 0), so
  `gave` and `nbOK` run to 345 by either path;
* `flagOuter`: the lock's flag, set at 30 under the lock's chain,
  stays set while the setter holds that chain (to 218). It is the
  half of adaptive.lean's waiters_flagged that reads no queue; the
  other half, a sleeper's flag after its chain is dropped, reads
  the count at the release's clear (341) and is owed;
* `hopNe`: a hop's chain is not the walker's own lock's. The family
  has it from the order (`l2Above`: the hop is above); here the
  order is owed, and the clause is proved from the tickets alone: a
  CPU that waits for the chain it holds is never served
  (`Chains.tkNot`).

* the levels and the `on` word (PLAN.md, "G8b"): a thread's base
  is below NPRIO, and so the level its block's scan answers and the
  level it queues and lends at (`baseB` to `qP`); an `on` word is a
  lock or none (`onB`), so what a walker read there (`l2B`,
  `l2Pos`), and the lock the walk stands at is a lock (`xB`). They
  read no queue; concurrency/lendlock_view_step.lean needs them to
  give turnstile2.lean's program the choices this listing makes.

Every clause of `CpuOK` is `range of the pc → fact` or a fact alone,
the pc in the range only, so that concurrency/lendlock_regen.py can read the
clauses as data (model/Clause.lean) and the kernel can check which
of them a step carries. The same script runs each clause on
executions (concurrency/lendlock_sim.py, `inv`).
-/

set_option warningAsError true

namespace Concurrency.LendLock
open Model

/-! ## Roles by pc -/

/-- Holds its own lock's chain, `l`: from the acquire's serve to its
release when the second compare-and-swap wins (30 to 33), and
through the block path to sched_block's release (37 to 218). -/
abbrev outerP (p : Nat) : Prop := (30 ≤ p ∧ p ≤ 33) ∨ (37 ≤ p ∧ p ≤ 218)

/-- Holds the released lock's chain, `l`, in the release. -/
abbrev relP (p : Nat) : Prop := 248 ≤ p ∧ p ≤ 343

/-- Holds a hop's chain, `l2`: from the hop's serve to one of its
two releases or to the move of `x`. -/
abbrev hopNewP (p : Nat) : Prop :=
  (176 ≤ p ∧ p ≤ 179) ∨ (183 ≤ p ∧ p ≤ 186) ∨ (189 ≤ p ∧ p ≤ 213)

/-- Holds the chain of the lock the walk stands at, `x`, when that
is not the walker's own lock: to the release that drops the hop. -/
abbrev hopOldP (p : Nat) : Prop := p = 214 ∨ (82 ≤ p ∧ p ≤ 90) ∨ (95 ≤ p ∧ p ≤ 162)

/-- CPU `c` holds chain `b`. -/
def Holds (c : Cpu) (b : Nat) : Prop :=
  ((outerP c.pc ∨ relP c.pc) ∧ b = c.l "l") ∨
  ((hopNewP c.pc ∧ b = c.l "l2") ∨ (hopOldP c.pc ∧ (c.l "x" ≠ c.l "l" ∧ b = c.l "x")))

/-- CPU `c` has drawn a ticket and not yet seen it served. -/
abbrev waitP (p : Nat) : Prop :=
  (25 ≤ p ∧ p ≤ 29) ∨ (171 ≤ p ∧ p ≤ 175) ∨ (243 ≤ p ∧ p ≤ 247)

/-- `sv` was just read from the owner word of the chain waited for. -/
abbrev freshP (p : Nat) : Prop :=
  p = 26 ∨ p = 29 ∨ p = 172 ∨ p = 175 ∨ p = 244 ∨ p = 247

/-- The pcs of the walk's hop, where the chain is named by `ch`. -/
abbrev hopP (p : Nat) : Prop := 168 ≤ p ∧ p ≤ 188

/-- The chain a ticket is for: `ch` in the hop, `b` in the lock's
own sections. -/
def wch (c : Cpu) : Nat := if hopP c.pc then c.l "ch" else c.l "b"

/-- Won a lock's compare-and-swap, or may have (15, 32: `old` says),
and not yet made it the top of the stack. -/
abbrev pushP (p : Nat) : Prop := p = 15 ∨ p = 16 ∨ (32 ≤ p ∧ p ≤ 35) ∨ p = 226 ∨ p = 227

/-- Won a lock's compare-and-swap and not yet made it the top. -/
def pushing (c : Cpu) : Prop :=
  ((c.pc = 15 ∨ c.pc = 32) ∧ c.l "old" = 0) ∨
  c.pc = 16 ∨ (33 ≤ c.pc ∧ c.pc ≤ 35) ∨ c.pc = 226 ∨ c.pc = 227

/-! ## The invariant -/

/-- The per-CPU clauses. The CPU's thread is `c.id + 1`. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  /-- Two else-jumps after a `ret` are never reached. -/
  dead : (c.pc = 94 ∨ c.pc = 182) → False
  /-- The CPU's thread, once the prologue has named it. -/
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  meId : c.pc = 12 → c.l "me" = c.id
  selfId : (13 ≤ c.pc ∧ c.pc ≤ 225) → c.l "self" = c.id + 1
  /-- The lock in hand is a lock, and above the stack when taken. -/
  lChosen : c.pc = 9 → c.l "l" < NLOCKS
  lRange : (10 ≤ c.pc ∧ c.pc ≤ 229) → 1 ≤ c.l "l" ∧ c.l "l" ≤ NLOCKS
  lAbove : (11 ≤ c.pc ∧ c.pc ≤ 227) → c.l "top" < c.l "l"
  topB : c.l "top" ≤ NLOCKS
  topOwned : (c.pc ≤ 235 ∨ 346 ≤ c.pc) → c.l "top" ≠ 0 → g "owner" (c.l "top") = c.id + 1
  topPos : c.pc = 233 → c.l "top" ≠ 0
  /-- A lock just won is the thread's; once its `below` is written it
  says what was on top. -/
  wonA : (c.pc = 16 ∨ (33 ≤ c.pc ∧ c.pc ≤ 35) ∨ c.pc = 226 ∨ c.pc = 227) →
    g "owner" (c.l "l") = c.id + 1
  wonB : (c.pc = 15 ∨ c.pc = 32) → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  pushed : c.pc = 227 → g "below" (c.l "l") = c.l "top"
  /-- A lock given up is not the thread's again before the release
  ends, by the fast path or the slow. -/
  gave : (236 ≤ c.pc ∧ c.pc ≤ 345) → g "owner" (c.l "l") ≠ c.id + 1
  relL : (234 ≤ c.pc ∧ c.pc ≤ 345) → c.l "l" = c.l "top" ∧ c.l "l" ≠ 0
  /-- A lock the thread owns is on its stack, or just won. -/
  ownsA : (c.pc ≤ 14 ∨ (17 ≤ c.pc ∧ c.pc ≤ 31) ∨ (36 ≤ c.pc ∧ c.pc ≤ 225) ∨ 228 ≤ c.pc) →
    ∀ y, g "owner" y = c.id + 1 → y ≤ c.l "top"
  ownsB : (c.pc = 15 ∨ c.pc = 16 ∨ (32 ≤ c.pc ∧ c.pc ≤ 35) ∨ c.pc = 226 ∨ c.pc = 227) →
    ∀ y, g "owner" y = c.id + 1 → y ≤ c.l "top" ∨ y = c.l "l"
  ownsC : (c.pc = 15 ∨ c.pc = 32) → c.l "old" ≠ 0 →
    ∀ y, g "owner" y = c.id + 1 → y ≤ c.l "top"
  /-- The stack: under a lock the thread owns and has pushed lies the
  next lock it owns, and nothing of its own between. -/
  stackOK : ∀ y, g "owner" y = c.id + 1 → y ≤ c.l "top" →
    g "below" y < y ∧ (g "below" y ≠ 0 → g "owner" (g "below" y) = c.id + 1) ∧
    ∀ z, g "owner" z = c.id + 1 → z < y → z ≤ g "below" y
  /-- A release has read what lies under the lock it gives up. -/
  nbOK : (235 ≤ c.pc ∧ c.pc ≤ 345) →
    c.l "nb" < c.l "l" ∧ (c.l "nb" ≠ 0 → g "owner" (c.l "nb") = c.id + 1) ∧
    ∀ z, g "owner" z = c.id + 1 → z < c.l "l" → z ≤ c.l "nb"
  /-- The chain a ticket is for, and the chain a release serves. -/
  chB : ((23 ≤ c.pc ∧ c.pc ≤ 33) ∨ (241 ≤ c.pc ∧ c.pc ≤ 343)) → c.l "b" = c.l "l"
  chHop : (169 ≤ c.pc ∧ c.pc ≤ 186) → c.l "ch" = c.l "l2"
  hopNe : ((176 ≤ c.pc ∧ c.pc ≤ 179) ∨ (183 ≤ c.pc ∧ c.pc ≤ 186) ∨ (189 ≤ c.pc ∧ c.pc ≤ 213)) →
    c.l "l2" ≠ c.l "l"
  xNe : (c.pc = 89 ∨ c.pc = 90 ∨ c.pc = 161 ∨ c.pc = 162) → c.l "x" ≠ c.l "l"
  chDrop : (c.pc = 90 ∨ c.pc = 162) → c.l "ch" = c.l "x"
  chOwn : (216 ≤ c.pc ∧ c.pc ≤ 218) → c.l "ch" = c.l "l"
  /-- From its second compare-and-swap through the block path, the
  flag of the CPU's lock is set: it set it under the lock's chain,
  which it holds, and only a release under that chain clears it. -/
  flagOuter : ((31 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218)) →
    g "waiters" (c.l "l") = 1
  /-- The levels: a thread's base is below NPRIO, and so the level
  the block's scan answers, the level queued at and the level lent. -/
  pChosen : c.pc = 4 → c.l "p" < NPRIO
  baseB : 5 ≤ c.pc → g "base" (c.id + 1) < NPRIO
  bB : (51 ≤ c.pc ∧ c.pc ≤ 61) → c.l "b" < NPRIO
  qB : (53 ≤ c.pc ∧ c.pc ≤ 58) → c.l "q" < c.l "b"
  rB : (c.pc = 57 ∨ c.pc = 62) → c.l "r" < NPRIO
  pB : (63 ≤ c.pc ∧ c.pc ≤ 215) → c.l "p" < NPRIO
  qP : (101 ≤ c.pc ∧ c.pc ≤ 103) → c.l "q" < c.l "p"
  /-- Where a thread sleeps is a lock or none, and so is what a
  walker read there; past the walk's test of it, a lock. -/
  onB : ∀ τ, g "on" τ ≤ NLOCKS
  l2B : (160 ≤ c.pc ∧ c.pc ≤ 214) → c.l "l2" ≤ NLOCKS
  l2Pos : (167 ≤ c.pc ∧ c.pc ≤ 214) → c.l "l2" ≠ 0
  /-- The lock the walk stands at is a lock. -/
  xB : (82 ≤ c.pc ∧ c.pc ≤ 214) → 1 ≤ c.l "x" ∧ c.l "x" ≤ NLOCKS
  /-- The thread named again where the test takes it off its CPU. -/
  selfOff : (c.pc = 348 ∨ c.pc = 349) → c.l "self" = c.id + 1

/-- The chain locks: the two words, one holder, and the waiters'
tickets (lend_walk2_inv.lean's `Chains`, the ticket's chain `wch`). -/
structure Chains {n : Nat} (s : Sys n) : Prop where
  le : ∀ b, s.g "lk_owner" b ≤ s.g "lk_next" b
  one : ∀ c c' b, Holds (s.cpu c) b → Holds (s.cpu c') b → c = c'
  held : ∀ c b, Holds (s.cpu c) b → s.g "lk_owner" b < s.g "lk_next" b
  tk : ∀ c, waitP (s.cpu c).pc →
    s.g "lk_owner" (wch (s.cpu c)) ≤ (s.cpu c).l "tk" ∧
    (s.cpu c).l "tk" < s.g "lk_next" (wch (s.cpu c))
  tkU : ∀ c c', c ≠ c' → waitP (s.cpu c).pc → waitP (s.cpu c').pc →
    wch (s.cpu c) = wch (s.cpu c') → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk"
  /-- While a chain has a holder no waiter's ticket is being served. -/
  tkNot : ∀ c c' b, Holds (s.cpu c) b → waitP (s.cpu c').pc → wch (s.cpu c') = b →
    (s.cpu c').l "tk" ≠ s.g "lk_owner" b
  sv : ∀ c, freshP (s.cpu c).pc → (s.cpu c).l "sv" ≤ s.g "lk_owner" (wch (s.cpu c))

structure Inv {n : Nat} (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  chains : Chains s

/-! ## The goals, as propositions -/

/-- Thread `c.id + 1` has lock `y` in hand: it is the top of its
stack, outside the release that gives it up, or just won. -/
def HasLock (c : Cpu) (y : Nat) : Prop :=
  (y = c.l "top" ∧ y ≠ 0 ∧ (c.pc ≤ 235 ∨ 346 ≤ c.pc)) ∨ (pushing c ∧ y = c.l "l")

/-- Mutual exclusion: two CPUs do not have one lock in hand. -/
def MutualExclusion {n : Nat} (s : Sys n) : Prop :=
  ∀ c c' : Fin n, ∀ y, HasLock (s.cpu c) y → HasLock (s.cpu c') y → c = c'

/-- A release clears the owner word of a lock its thread owns. -/
def ReleaseByOwner {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (s.cpu c).pc = 235 → s.g "owner" ((s.cpu c).l "l") = c.val + 1

/-- An owner word names a thread only while the lock is on that
thread's stack or just won by it; the stack, by `below` from `top`,
descends through locks the thread owns. -/
def OwnerOnStack {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ y, s.g "owner" y = c.val + 1 →
    (y ≤ (s.cpu c).l "top" ∨ (pushing (s.cpu c) ∧ y = (s.cpu c).l "l")) ∧
    (y ≤ (s.cpu c).l "top" → s.g "below" y < y ∧
      (s.g "below" y ≠ 0 → s.g "owner" (s.g "below" y) = c.val + 1))

/-- One holder to a chain. -/
def ChainExclusive {n : Nat} (s : Sys n) : Prop :=
  ∀ c c' : Fin n, ∀ b, Holds (s.cpu c) b → Holds (s.cpu c') b → c = c'

/-- At most two chains are held by one CPU, and then one of them is
its own lock's, held by the block path. (That the other is above it
is the lock order, owed: PLAN.md, "G8a".) -/
def TwoChains {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ b b', Holds (s.cpu c) b → Holds (s.cpu c) b' → b ≠ b' →
    outerP (s.cpu c).pc ∧ (b = (s.cpu c).l "l" ∨ b' = (s.cpu c).l "l") ∧
    ∀ b'', Holds (s.cpu c) b'' → b'' = b ∨ b'' = b'

/-- The flag under the chain: a CPU that has set its lock's flag
and holds the lock's chain, through the whole of turnstile_block,
finds the flag set. The part of waiters_flagged that needs no
queue: the thread is enrolled from 39 on. -/
def FlagUnderChain {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ((31 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) ∨
      (37 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218)) →
    s.g "waiters" ((s.cpu c).l "l") = 1

/-- A CPU never waits for a chain it holds. -/
def NoSelfWait {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, waitP (s.cpu c).pc → Holds (s.cpu c) (wch (s.cpu c)) →
    (s.cpu c).l "tk" ≠ s.g "lk_owner" (wch (s.cpu c))

end Concurrency.LendLock
