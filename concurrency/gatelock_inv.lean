-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock
import model.Count

/-!
# concurrency/gatelock_inv.lean

The first invariant of concurrency/gatelock.lean's listing, stated:
concurrency/lendlock2_inv.lean's `Inv` at this program's pcs
(Linear PEB-1144; the map is concurrency/gatelock_renum.py's).
Definitions only; concurrency/gatelock_step.lean proves it of every
reachable state and has the theorems. What it reads is what
lendlock2_inv.lean reads: the locks' owner words, the stacks of
locks the threads hold, the chain locks' two words, the locks' class
words, the two words that count an object's references, and a
thread's `tchain` and `ep`.

It reads NO GATE WORD. In this layer the acquire's one
compare-and-swap of the owner word (254) may win or lose, as the
lending listing's two could, and every clause that stood at their
tests stands at its test (255: `wonB`, `ownsC`, `pushing`, `inUse`).
That it never loses, and what the gate word is to the owner word,
is the next layer's (concurrency/gatelock_gate.lean), which stands
on this one.

What differs from lendlock2_inv.lean, beyond the pcs:

* The owner word is won at one pc, not two. From the reference
  taken to that compare-and-swap (12 to 254) the CPU holds a
  reference no owner word shows, the gate's inner loop and the
  whole block path included (`inUse`); the stack's clauses hold
  through all of it (`ownsA`, `stackA`).
* The store of the thread's `lost` word (54) stands where the
  lending listing had a jump never reached: it is under the lock's
  chain, with the flag set (`outerP`, `flagOuter` from 54).

Every clause of `CpuOK` is `range of the pc → fact` or a fact alone,
the pc in the range only, so that concurrency/gatelock_regen.py can
read the clauses as data (model/Clause.lean) and the kernel can
check which of them a step carries.
-/

set_option warningAsError true

namespace Concurrency.GateLock
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS)

/-! ## Roles by pc -/

/-- Holds its own lock's chain, `oc`: from the acquire's serve to
its release when the gate's second compare-and-swap wins (47 to
50), and through the block path to sched_block's release (54 to
245). -/
abbrev outerP (p : Nat) : Prop := (47 ≤ p ∧ p ≤ 50) ∨ (54 ≤ p ∧ p ≤ 245)

/-- Holds the released lock's chain, `oc`, in the release. -/
abbrev relP (p : Nat) : Prop := 295 ≤ p ∧ p ≤ 400

/-- Holds a hop's chain, `ch`: from the hop's serve to one of its
two releases or to the move of `x`. -/
abbrev hopNewP (p : Nat) : Prop :=
  (202 ≤ p ∧ p ≤ 205) ∨ (209 ≤ p ∧ p ≤ 212) ∨ (215 ≤ p ∧ p ≤ 239)

/-- Holds the chain of the lock the walk stands at, `ch`, when it
has one (`ch` is not 0): to the release that drops the hop. -/
abbrev hopOldP (p : Nat) : Prop := p = 240 ∨ (101 ≤ p ∧ p ≤ 108) ∨ (113 ≤ p ∧ p ≤ 179)

/-- CPU `c` holds chain `b`. -/
def Holds (c : Cpu) (b : Nat) : Prop :=
  ((outerP c.pc ∨ relP c.pc) ∧ b = c.l "oc") ∨
  ((hopNewP c.pc ∧ b = c.l "ch") ∨ (hopOldP c.pc ∧ (c.l "ch" ≠ 0 ∧ b = c.l "ch")))

/-- CPU `c` has drawn a ticket and not yet seen it served. -/
abbrev waitP (p : Nat) : Prop :=
  (42 ≤ p ∧ p ≤ 46) ∨ (197 ≤ p ∧ p ≤ 201) ∨ (290 ≤ p ∧ p ≤ 294)

/-- `sv` was just read from the owner word of the chain waited for. -/
abbrev freshP (p : Nat) : Prop :=
  p = 43 ∨ p = 46 ∨ p = 198 ∨ p = 201 ∨ p = 291 ∨ p = 294

/-- The pcs of the walk's hop, where the chain is named by `ch`. -/
abbrev hopP (p : Nat) : Prop := 185 ≤ p ∧ p ≤ 214

/-- The chain a ticket is for: `ch` in the hop, `b` in the lock's
own sections. -/
def wch (c : Cpu) : Nat := if hopP c.pc then c.l "ch" else c.l "b"

/-- Won a lock's compare-and-swap, or may have (255: `old` says),
and not yet made it the top of the stack. -/
abbrev pushP (p : Nat) : Prop := p = 255 ∨ p = 256 ∨ p = 259 ∨ p = 260

/-- Won a lock's compare-and-swap and not yet made it the top. -/
def pushing (c : Cpu) : Prop :=
  (c.pc = 255 ∧ c.l "old" = 0) ∨ c.pc = 256 ∨ c.pc = 259 ∨ c.pc = 260

/-! ## The invariant -/

/-- Between a reference taken and the lock won, or between the
owner word cleared and the reference given back: the CPU holds a
reference on `l` that no owner word shows. -/
def inUse (c : Cpu) : Prop :=
  (c.pc = 11 ∧ c.l "u" % 2 = 0) ∨ (12 ≤ c.pc ∧ c.pc ≤ 254) ∨
  (c.pc = 255 ∧ c.l "old" ≠ 0) ∨ c.pc = 257 ∨ c.pc = 258 ∨ c.pc = 263 ∨
  (272 ≤ c.pc ∧ c.pc ≤ 402)

instance (c : Cpu) : Decidable (inUse c) := by unfold inUse; infer_instance

/-- The locks a CPU holds such a reference on: `l`, or none. -/
def useL (c : Cpu) : List Nat := if inUse c then [c.l "l"] else []

/-- Has marked a lock dead and not yet published its index again. -/
def retP (c : Cpu) : Prop :=
  (c.pc = 433 ∧ c.l "rg" = c.l "rp") ∨ (434 ≤ c.pc ∧ c.pc ≤ 440)

/-! ## The invariant -/

/-- The per-CPU clauses. The CPU's thread is `c.id + 1`. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  /-- Three else-jumps after a `ret` are never reached. -/
  dead : (c.pc = 112 ∨ c.pc = 194 ∨ c.pc = 208) → False
  /-- The CPU's thread, once the prologue has named it. -/
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  meId : c.pc = 16 → c.l "me" = c.id
  selfId : (17 ≤ c.pc ∧ c.pc ≤ 258) → c.l "self" = c.id + 1
  /-- The lock in hand is a lock; its class, read with a reference
  held, gives its chain, above the top's when the lock is taken. -/
  lChosen : c.pc = 9 → c.l "l" < NLOCKS
  lRange : (10 ≤ c.pc ∧ c.pc ≤ 265) → 1 ≤ c.l "l" ∧ c.l "l" ≤ NLOCKS
  kcL : (c.pc = 13 ∨ (37 ≤ c.pc ∧ c.pc ≤ 39) ∨ c.pc = 187 ∨ c.pc = 242 ∨
      (285 ≤ c.pc ∧ c.pc ≤ 287)) → c.l "kc" = g "cls" (c.l "l")
  ncK : (14 ≤ c.pc ∧ c.pc ≤ 261) → c.l "nc" = g "cls" (c.l "l") + 1
  lAbove : (15 ≤ c.pc ∧ c.pc ≤ 261) → c.l "tc" < c.l "nc"
  topB : c.l "top" ≤ NLOCKS
  /-- `tc` is the chain of the top lock's class, but between the two
  assignments of a push and of a release. -/
  tcK : (c.pc ≤ 260 ∨ (262 ≤ c.pc ∧ c.pc ≤ 402) ∨ c.pc = 406 ∨ 409 ≤ c.pc) →
    (c.l "top" = 0 → c.l "tc" = 0) ∧
    (c.l "top" ≠ 0 → c.l "tc" = g "cls" (c.l "top") + 1)
  topL : c.pc = 261 → c.l "top" = c.l "l"
  topOwned : (c.pc ≤ 271 ∨ 409 ≤ c.pc) → c.l "top" ≠ 0 → g "owner" (c.l "top") = c.id + 1
  topPos : c.pc = 269 → c.l "top" ≠ 0
  /-- A lock just won is the thread's; once its `below` is written it
  says what was on top. -/
  wonA : (c.pc = 256 ∨ c.pc = 259 ∨ c.pc = 260) →
    g "owner" (c.l "l") = c.id + 1
  wonB : c.pc = 255 → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  pushed : c.pc = 260 → g "below" (c.l "l") = c.l "top"
  /-- A lock given up is not the thread's again before the release
  ends, by the fast path or the slow. -/
  gave : (272 ≤ c.pc ∧ c.pc ≤ 403) → g "owner" (c.l "l") ≠ c.id + 1
  relL : (270 ≤ c.pc ∧ c.pc ≤ 403) → c.l "l" = c.l "top" ∧ c.l "l" ≠ 0
  /-- A lock the thread owns is on its stack, at or under the top's
  class and the top itself if of its class, or just won. Not asked
  between the reference given back (the top may die) and the new top
  named. -/
  ownsA : (c.pc ≤ 254 ∨ c.pc = 257 ∨ c.pc = 258 ∨
      (261 ≤ c.pc ∧ c.pc ≤ 402) ∨ 404 ≤ c.pc) →
    ∀ y, g "owner" y = c.id + 1 → c.l "top" ≠ 0 ∧ g "cls" y ≤ g "cls" (c.l "top") ∧
      (g "cls" y = g "cls" (c.l "top") → y = c.l "top")
  ownsB : (c.pc = 255 ∨ c.pc = 256 ∨ c.pc = 259 ∨ c.pc = 260) →
    ∀ y, g "owner" y = c.id + 1 → y = c.l "l" ∨ (c.l "top" ≠ 0 ∧
      g "cls" y ≤ g "cls" (c.l "top") ∧ (g "cls" y = g "cls" (c.l "top") → y = c.l "top"))
  ownsC : c.pc = 255 → c.l "old" ≠ 0 →
    ∀ y, g "owner" y = c.id + 1 → c.l "top" ≠ 0 ∧ g "cls" y ≤ g "cls" (c.l "top") ∧
      (g "cls" y = g "cls" (c.l "top") → y = c.l "top")
  /-- The stack: under a lock the thread owns and has pushed lies the
  next lock it owns, of a lower class, and nothing of its own
  between. -/
  stackA : (c.pc ≤ 254 ∨ c.pc = 257 ∨ c.pc = 258 ∨ 261 ≤ c.pc) →
    ∀ y, g "owner" y = c.id + 1 → g "below" y ≤ NLOCKS ∧
      (g "below" y ≠ 0 → g "owner" (g "below" y) = c.id + 1 ∧ g "cls" (g "below" y) < g "cls" y) ∧
      ∀ z, g "owner" z = c.id + 1 → g "cls" z < g "cls" y →
        g "below" y ≠ 0 ∧ g "cls" z ≤ g "cls" (g "below" y) ∧
        (g "cls" z = g "cls" (g "below" y) → z = g "below" y)
  stackB : (c.pc = 255 ∨ c.pc = 256 ∨ c.pc = 259 ∨ c.pc = 260) →
    ∀ y, g "owner" y = c.id + 1 → y ≠ c.l "l" → g "below" y ≤ NLOCKS ∧
      (g "below" y ≠ 0 → g "owner" (g "below" y) = c.id + 1 ∧ g "cls" (g "below" y) < g "cls" y) ∧
      ∀ z, g "owner" z = c.id + 1 → z ≠ c.l "l" → g "cls" z < g "cls" y →
        g "below" y ≠ 0 ∧ g "cls" z ≤ g "cls" (g "below" y) ∧
        (g "cls" z = g "cls" (g "below" y) → z = g "below" y)
  /-- A release has read what lies under the lock it gives up. -/
  nbOK : (271 ≤ c.pc ∧ c.pc ≤ 402) → c.l "nb" ≤ NLOCKS ∧
    (c.l "nb" ≠ 0 → g "owner" (c.l "nb") = c.id + 1 ∧ g "cls" (c.l "nb") < g "cls" (c.l "l")) ∧
    ∀ z, g "owner" z = c.id + 1 → g "cls" z < g "cls" (c.l "l") →
      c.l "nb" ≠ 0 ∧ g "cls" z ≤ g "cls" (c.l "nb") ∧ (g "cls" z = g "cls" (c.l "nb") → z = c.l "nb")
  /-- The reference given back, the lock uncovered is the stack's
  top, in the words of no lock that may be dead. -/
  nbOwn : (403 ≤ c.pc ∧ c.pc ≤ 408) → c.l "nb" ≤ NLOCKS ∧
    (c.l "nb" ≠ 0 → g "owner" (c.l "nb") = c.id + 1) ∧
    ∀ z, g "owner" z = c.id + 1 →
      c.l "nb" ≠ 0 ∧ g "cls" z ≤ g "cls" (c.l "nb") ∧ (g "cls" z = g "cls" (c.l "nb") → z = c.l "nb")
  nbTop : (404 ≤ c.pc ∧ c.pc ≤ 408) → c.l "top" = c.l "nb"
  nbZero : c.pc = 405 → c.l "nb" = 0
  nbPos : (c.pc = 407 ∨ c.pc = 408) → c.l "nb" ≠ 0
  kcNb : c.pc = 408 → c.l "kc" = g "cls" (c.l "nb")
  /-- The chain a ticket is for, and the chain a release serves: the
  chain P2 answered, which is the lock's class's. -/
  chB : ((40 ≤ c.pc ∧ c.pc ≤ 50) ∨ (288 ≤ c.pc ∧ c.pc ≤ 400)) → c.l "b" = c.l "oc"
  ocK : ((39 ≤ c.pc ∧ c.pc ≤ 245) ∨ (287 ≤ c.pc ∧ c.pc ≤ 400)) →
    c.l "oc" = g "cls" (c.l "l") + 1
  chOwn : (243 ≤ c.pc ∧ c.pc ≤ 245) → c.l "ch" = c.l "oc"
  /-- P3: the walker's own chain, the chain read above it, and so
  every chain the walk asks for and holds. -/
  mcOc : c.pc = 188 → c.l "mc" = c.l "oc"
  scAbove : c.pc = 189 → c.l "oc" < c.l "sc" ∧ c.l "sc" ≤ NCLASS
  chAbove : (101 ≤ c.pc ∧ c.pc ≤ 240) → c.l "ch" ≠ 0 →
    c.l "oc" < c.l "ch" ∧ c.l "ch" ≤ NCLASS
  chPos : (195 ≤ c.pc ∧ c.pc ≤ 240) → c.l "ch" ≠ 0
  chNz : (c.pc = 108 ∨ c.pc = 179) → c.l "ch" ≠ 0
  /-- From its second compare-and-swap through the block path, the
  flag of the CPU's lock is set: it set it under the lock's chain,
  which it holds, and only a release under that chain clears it. -/
  flagOuter : ((48 ≤ c.pc ∧ c.pc ≤ 50) ∨ (54 ≤ c.pc ∧ c.pc ≤ 245)) →
    g "waiters" (c.l "l") = 1
  /-- The levels: a thread's base is below NPRIO, and so the level
  the block's scan answers, the level queued at and the level lent. -/
  pChosen : (c.pc = 4 ∨ c.pc = 426) → c.l "p" < NPRIO
  baseB : 5 ≤ c.pc → g "base" (c.id + 1) < NPRIO
  bB : (69 ≤ c.pc ∧ c.pc ≤ 79) → c.l "b" < NPRIO
  qB : (71 ≤ c.pc ∧ c.pc ≤ 76) → c.l "q" < c.l "b"
  rB : (c.pc = 75 ∨ c.pc = 80) → c.l "r" < NPRIO
  pB : (81 ≤ c.pc ∧ c.pc ≤ 242) → c.l "p" < NPRIO
  qP : (119 ≤ c.pc ∧ c.pc ≤ 121) → c.l "q" < c.l "p"
  /-- Where a thread sleeps is a lock or none, and so is what a
  walker read there; past the walk's test of it, a lock. -/
  onB : ∀ τ, g "on" τ ≤ NLOCKS
  l2B : (178 ≤ c.pc ∧ c.pc ≤ 240) → c.l "l2" ≤ NLOCKS
  l2Pos : (184 ≤ c.pc ∧ c.pc ≤ 240) → c.l "l2" ≠ 0
  /-- The lock the walk stands at is a lock. -/
  xB : (100 ≤ c.pc ∧ c.pc ≤ 240) → 1 ≤ c.l "x" ∧ c.l "x" ≤ NLOCKS
  /-- The thread named again where the test takes it off its CPU,
  where P2 counts, and where its record is recycled. -/
  selfOff : (c.pc = 412 ∨ c.pc = 413 ∨ (418 ≤ c.pc ∧ c.pc ≤ 426)) → c.l "self" = c.id + 1
  csId : ((35 ≤ c.pc ∧ c.pc ≤ 37) ∨ (283 ≤ c.pc ∧ c.pc ≤ 285)) → c.l "cs" = c.id + 1
  /-- The retirer: its lock is a lock, dead from its compare-and-swap
  to its publication, `rp` what the object's `puts` word holds; the
  new class is a class. -/
  rlChosen : c.pc = 430 → c.l "rl" < NLOCKS
  rlRange : (431 ≤ c.pc ∧ c.pc ≤ 440) → 1 ≤ c.l "rl" ∧ c.l "rl" ≤ NLOCKS
  rpPuts : (c.pc = 432 ∨ c.pc = 433) → c.l "rp" ≤ g "puts" (c.l "rl")
  retA : c.pc = 433 → c.l "rg" = c.l "rp" →
    g "gets" (c.l "rl") % 2 = 1 ∧ c.l "rp" = g "puts" (c.l "rl")
  retB : (434 ≤ c.pc ∧ c.pc ≤ 440) →
    g "gets" (c.l "rl") % 2 = 1 ∧ c.l "rp" = g "puts" (c.l "rl")
  hvB : c.pc = 439 → c.l "hv" < NCLASS
  retC : c.pc = 440 → g "cls" (c.l "rl") < NCLASS
  /-- The three clauses of the joining line's invariant that need no
  queue (PLAN.md, "G8t"). From P2's store through the block path
  the thread's `tchain` is its lock's class's chain; the count a
  walker read of a record has not gone back, whoever lives in the
  record (a recycle keeps it); the chain the walk asks for is the
  chain it read there. -/
  tchK : (38 ≤ c.pc ∧ c.pc ≤ 250) → g "tchain" (c.id + 1) = g "cls" (c.l "l") + 1
  e0le : (177 ≤ c.pc ∧ c.pc ≤ 204) → c.l "e0" ≤ g "ep" (c.l "o")
  chSc : (c.pc = 190 ∨ (192 ≤ c.pc ∧ c.pc ≤ 204)) → c.l "ch" ≠ 0 → c.l "ch" = c.l "sc"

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

/-- Aliveness: the references counted, the dead locks unused. -/
structure Life {n : Nat} (s : Sys n) : Prop where
  putsE : ∀ y, s.g "puts" y % 2 = 0
  cnt : ∀ y, s.g "gets" y % 2 = 0 →
    s.g "gets" y = s.g "puts" y +
      2 * (cpuSum s.cpu (fun c => (useL c).count y) + (if s.g "owner" y = 0 then 0 else 1))
  dead : ∀ y, s.g "gets" y % 2 = 1 →
    cpuSum s.cpu (fun c => (useL c).count y) = 0 ∧ s.g "owner" y = 0 ∧
    s.g "puts" y < s.g "gets" y
  one : ∀ c c', c ≠ c' → retP (s.cpu c) → retP (s.cpu c') →
    (s.cpu c).l "rl" ≠ (s.cpu c').l "rl"
  clsB : ∀ y, s.g "gets" y % 2 = 0 → s.g "cls" y < NCLASS

structure Inv {n : Nat} (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  chains : Chains s
  life : Life s

/-! ## The goals, as propositions -/

/-- Thread `c.id + 1` has lock `y` in hand: it is the top of its
stack, outside the release that gives it up, or just won. -/
def HasLock (c : Cpu) (y : Nat) : Prop :=
  (y = c.l "top" ∧ y ≠ 0 ∧ (c.pc ≤ 271 ∨ 409 ≤ c.pc)) ∨ (pushing c ∧ y = c.l "l")

/-- Mutual exclusion: two CPUs do not have one lock in hand. -/
def MutualExclusion {n : Nat} (s : Sys n) : Prop :=
  ∀ c c' : Fin n, ∀ y, HasLock (s.cpu c) y → HasLock (s.cpu c') y → c = c'

/-- A release clears the owner word of a lock its thread owns. -/
def ReleaseByOwner {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (s.cpu c).pc = 271 → s.g "owner" ((s.cpu c).l "l") = c.val + 1

/-- An owner word names a thread only while the lock is on that
thread's stack, at or under its top's class, or just won by it; a
lock on the stack has under it, by `below`, a lock the thread owns,
of a lower class. Not said of the instant between a release's
reference given back and the new top named (403). -/
def OwnerOnStack {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ y, s.g "owner" y = c.val + 1 → (s.cpu c).pc ≠ 403 →
    ((pushing (s.cpu c) ∧ y = (s.cpu c).l "l") ∨
      ((s.cpu c).l "top" ≠ 0 ∧ s.g "cls" y ≤ s.g "cls" ((s.cpu c).l "top") ∧
        (s.g "cls" y = s.g "cls" ((s.cpu c).l "top") → y = (s.cpu c).l "top"))) ∧
    (¬ (pushP (s.cpu c).pc ∧ y = (s.cpu c).l "l") → s.g "below" y ≠ 0 →
      s.g "owner" (s.g "below" y) = c.val + 1 ∧ s.g "cls" (s.g "below" y) < s.g "cls" y)

/-- One holder to a chain. -/
def ChainExclusive {n : Nat} (s : Sys n) : Prop :=
  ∀ c c' : Fin n, ∀ b, Holds (s.cpu c) b → Holds (s.cpu c') b → c = c'

/-- At most two chains are held by one CPU, and then one of them is
its own lock's, held by the block path, and the other is above it. -/
def TwoChains {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ b b', Holds (s.cpu c) b → Holds (s.cpu c) b' → b ≠ b' →
    outerP (s.cpu c).pc ∧
    ((b = (s.cpu c).l "oc" ∧ b < b') ∨ (b' = (s.cpu c).l "oc" ∧ b' < b)) ∧
    ∀ b'', Holds (s.cpu c) b'' → b'' = b ∨ b'' = b'

/-- The flag under the chain: a CPU that has set its lock's flag
and holds the lock's chain, through the whole of turnstile_block,
finds the flag set. The part of waiters_flagged that needs no
queue: the thread is enrolled from 57 on. -/
def FlagUnderChain {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ((48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 50) ∨
      (54 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 245)) →
    s.g "waiters" ((s.cpu c).l "l") = 1

/-- A CPU never waits for a chain it holds. -/
def NoSelfWait {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, waitP (s.cpu c).pc → Holds (s.cpu c) (wch (s.cpu c)) →
    (s.cpu c).l "tk" ≠ s.g "lk_owner" (wch (s.cpu c))

/-- About to draw a ticket, or waiting on one. -/
abbrev askP (p : Nat) : Prop := p = 41 ∨ p = 196 ∨ p = 289 ∨ waitP p

/-- The lock order, whatever a thread's record said: a ticket is
drawn, and waited on, only for a chain above every chain held. -/
def LockOrder {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ b, askP (s.cpu c).pc → Holds (s.cpu c) b → b < wch (s.cpu c)

/-- A chain asked for is a chain: 1 to NCLASS. -/
def ChainAsked {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, askP (s.cpu c).pc → 1 ≤ wch (s.cpu c) ∧ wch (s.cpu c) ≤ NCLASS

/-- A lock in use is alive: one a CPU holds a reference on, and one
that has an owner. -/
def UsedAlive {n : Nat} (s : Sys n) : Prop :=
  (∀ c : Fin n, inUse (s.cpu c) → s.g "gets" ((s.cpu c).l "l") % 2 = 0) ∧
  ∀ y, s.g "owner" y ≠ 0 → s.g "gets" y % 2 = 0

/-- A retirer's lock is nobody's: it has no owner, and no CPU is
between taking a reference on it and giving it back. -/
def RetiredUnused {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, retP (s.cpu c) → s.g "owner" ((s.cpu c).l "rl") = 0 ∧
    ∀ c' : Fin n, ¬ (inUse (s.cpu c') ∧ (s.cpu c').l "l" = (s.cpu c).l "rl")

/-- The class word is read only of a live lock, where it is read by
the lock's own name (the test's two reads, P1, P2 and P3's read of
the walker's own lock): the retirer's garbage is never read there.
P3's other read is of a thread's record, never of the lock `l2`. -/
def ClassReadAlive {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n,
    (((s.cpu c).pc = 12 ∨ (s.cpu c).pc = 36 ∨ (s.cpu c).pc = 186 ∨ (s.cpu c).pc = 241 ∨
        (s.cpu c).pc = 284) → s.g "gets" ((s.cpu c).l "l") % 2 = 0) ∧
    ((s.cpu c).pc = 407 → s.g "gets" ((s.cpu c).l "nb") % 2 = 0)

/-- From P2's store through the block path, to the end of its sleep,
a thread's record names the chain of the lock it set out for: what
P3 reads of a thread asleep. -/
def OwnChainNamed {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (38 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 250) →
    s.g "tchain" (c.val + 1) = s.g "cls" ((s.cpu c).l "l") + 1

/-- The count a walker read of a record has not gone back, whoever
lives in the record now. -/
def CountNotBack {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (177 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 204) →
    (s.cpu c).l "e0" ≤ s.g "ep" ((s.cpu c).l "o")

end Concurrency.GateLock
