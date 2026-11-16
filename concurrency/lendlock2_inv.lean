-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2
import model.Count

/-!
# concurrency/lendlock2_inv.lean

The first invariant of concurrency/lendlock2.lean's listing, stated:
concurrency/lendlock_inv.lean's `Inv` at this program's pcs and in
this program's world (PLAN.md, "G8t"). Definitions only;
concurrency/lendlock2_step.lean proves it of every reachable state
and has the theorems. What it reads: the locks' owner words, the
stacks of locks the threads hold, the chain locks' two words, as
there; and, new, the locks' class words, the two words that count
an object's references, and a thread's `tchain` and `ep`.

What is as in lendlock_inv.lean: a thread's locks are a stack
through `below`; the chain locks' tickets (`Chains`); the levels and
the `on` word. What is this program's:

* The chain a CPU holds is read off two locals and no lock: `oc`,
  the chain P2 answered, in the lock's own two sections, and `ch`,
  the chain P3 answered, in the walk's hop (`Holds`). The walk has a
  hop's chain exactly while `ch` is not 0 at the pcs before its
  drop. So "a CPU releases the chain it holds" reads no class word
  and waits for no later layer.
* `oc` is the chain of the CPU's own lock's class (`ocK`), and a
  hop's chain is above it and a chain (`chAbove`): the clamp of P3.
  The lock order of this layer is that and no more: a ticket is
  drawn only above every chain held (`LockOrder`), whatever a
  thread's record said.
* The stack is ordered by CLASS: a lock is taken only above the
  top's class (`lAbove`: `tc < nc`), two owned locks have two
  classes, and `below` descends in class (`ownsA`, `stackA`).
* Aliveness (`Life`). A lock is alive while its `gets` word is even.
  Then `gets` is `puts` and two for each reference out: one for
  each CPU between taking a reference and winning the lock, or
  between clearing the owner word and giving the reference back
  (`useL`), and one while the lock has an owner. A dead lock has no
  reference out and no owner; its retirer is one CPU (`one`); an
  alive lock's class is a class (`clsB`). A CPU's clauses read the
  class words only of locks it holds a reference on or owns, so a
  retirer's writes of a dead lock's class change none of them.
* Three clauses of the joining line's invariant that read no queue
  are here already (`tchK`, `e0le`, `chSc`); the rest waits for the
  lists.
* `lendlock_inv.lean`'s `chHop`, `hopNe`, `xNe` and `chDrop` are not
  here: they tied the hop's chain to the lock `l2`, which in this
  world is the joining line (PLAN.md, "G8s", THE CLAIM), a later
  layer's.

Every clause of `CpuOK` is `range of the pc → fact` or a fact alone,
the pc in the range only, so that concurrency/lendlock2_regen.py can
read the clauses as data (model/Clause.lean) and the kernel can
check which of them a step carries.
-/

set_option warningAsError true

namespace Concurrency.LendLock2
open Model

/-! ## Roles by pc -/

/-- Holds its own lock's chain, `oc`: from the acquire's serve to
its release when the second compare-and-swap wins (39 to 42), and
through the block path to sched_block's release (46 to 236). -/
abbrev outerP (p : Nat) : Prop := (39 ≤ p ∧ p ≤ 42) ∨ (46 ≤ p ∧ p ≤ 236)

/-- Holds the released lock's chain, `oc`, in the release. -/
abbrev relP (p : Nat) : Prop := 274 ≤ p ∧ p ≤ 369

/-- Holds a hop's chain, `ch`: from the hop's serve to one of its
two releases or to the move of `x`. -/
abbrev hopNewP (p : Nat) : Prop :=
  (193 ≤ p ∧ p ≤ 196) ∨ (200 ≤ p ∧ p ≤ 203) ∨ (206 ≤ p ∧ p ≤ 230)

/-- Holds the chain of the lock the walk stands at, `ch`, when it
has one (`ch` is not 0): to the release that drops the hop. -/
abbrev hopOldP (p : Nat) : Prop := p = 231 ∨ (92 ≤ p ∧ p ≤ 99) ∨ (104 ≤ p ∧ p ≤ 170)

/-- CPU `c` holds chain `b`. -/
def Holds (c : Cpu) (b : Nat) : Prop :=
  ((outerP c.pc ∨ relP c.pc) ∧ b = c.l "oc") ∨
  ((hopNewP c.pc ∧ b = c.l "ch") ∨ (hopOldP c.pc ∧ (c.l "ch" ≠ 0 ∧ b = c.l "ch")))

/-- CPU `c` has drawn a ticket and not yet seen it served. -/
abbrev waitP (p : Nat) : Prop :=
  (34 ≤ p ∧ p ≤ 38) ∨ (188 ≤ p ∧ p ≤ 192) ∨ (269 ≤ p ∧ p ≤ 273)

/-- `sv` was just read from the owner word of the chain waited for. -/
abbrev freshP (p : Nat) : Prop :=
  p = 35 ∨ p = 38 ∨ p = 189 ∨ p = 192 ∨ p = 270 ∨ p = 273

/-- The pcs of the walk's hop, where the chain is named by `ch`. -/
abbrev hopP (p : Nat) : Prop := 176 ≤ p ∧ p ≤ 205

/-- The chain a ticket is for: `ch` in the hop, `b` in the lock's
own sections. -/
def wch (c : Cpu) : Nat := if hopP c.pc then c.l "ch" else c.l "b"

/-- Won a lock's compare-and-swap, or may have (19, 41: `old` says),
and not yet made it the top of the stack. -/
abbrev pushP (p : Nat) : Prop := p = 19 ∨ p = 20 ∨ (41 ≤ p ∧ p ≤ 44) ∨ p = 244 ∨ p = 245

/-- Won a lock's compare-and-swap and not yet made it the top. -/
def pushing (c : Cpu) : Prop :=
  ((c.pc = 19 ∨ c.pc = 41) ∧ c.l "old" = 0) ∨
  c.pc = 20 ∨ (42 ≤ c.pc ∧ c.pc ≤ 44) ∨ c.pc = 244 ∨ c.pc = 245

/-! ## The invariant -/

/-- Between a reference taken and the lock won, or between the
owner word cleared and the reference given back: the CPU holds a
reference on `l` that no owner word shows. -/
def inUse (c : Cpu) : Prop :=
  (c.pc = 11 ∧ c.l "u" % 2 = 0) ∨ (12 ≤ c.pc ∧ c.pc ≤ 18) ∨
  ((c.pc = 19 ∨ c.pc = 41) ∧ c.l "old" ≠ 0) ∨ (21 ≤ c.pc ∧ c.pc ≤ 40) ∨
  (45 ≤ c.pc ∧ c.pc ≤ 243) ∨ c.pc = 248 ∨ (257 ≤ c.pc ∧ c.pc ≤ 371)

instance (c : Cpu) : Decidable (inUse c) := by unfold inUse; infer_instance

/-- The locks a CPU holds such a reference on: `l`, or none. -/
def useL (c : Cpu) : List Nat := if inUse c then [c.l "l"] else []

/-- Has marked a lock dead and not yet published its index again. -/
def retP (c : Cpu) : Prop :=
  (c.pc = 402 ∧ c.l "rg" = c.l "rp") ∨ (403 ≤ c.pc ∧ c.pc ≤ 409)

/-! ## The invariant -/

/-- The per-CPU clauses. The CPU's thread is `c.id + 1`. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  /-- Three else-jumps after a `ret` are never reached. -/
  dead : (c.pc = 103 ∨ c.pc = 185 ∨ c.pc = 199) → False
  /-- The CPU's thread, once the prologue has named it. -/
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  meId : c.pc = 16 → c.l "me" = c.id
  selfId : (17 ≤ c.pc ∧ c.pc ≤ 243) → c.l "self" = c.id + 1
  /-- The lock in hand is a lock; its class, read with a reference
  held, gives its chain, above the top's when the lock is taken. -/
  lChosen : c.pc = 9 → c.l "l" < NLOCKS
  lRange : (10 ≤ c.pc ∧ c.pc ≤ 250) → 1 ≤ c.l "l" ∧ c.l "l" ≤ NLOCKS
  kcL : (c.pc = 13 ∨ (29 ≤ c.pc ∧ c.pc ≤ 31) ∨ c.pc = 178 ∨ c.pc = 233 ∨
      (264 ≤ c.pc ∧ c.pc ≤ 266)) → c.l "kc" = g "cls" (c.l "l")
  ncK : (14 ≤ c.pc ∧ c.pc ≤ 246) → c.l "nc" = g "cls" (c.l "l") + 1
  lAbove : (15 ≤ c.pc ∧ c.pc ≤ 246) → c.l "tc" < c.l "nc"
  topB : c.l "top" ≤ NLOCKS
  /-- `tc` is the chain of the top lock's class, but between the two
  assignments of a push and of a release. -/
  tcK : (c.pc ≤ 245 ∨ (247 ≤ c.pc ∧ c.pc ≤ 371) ∨ c.pc = 375 ∨ 378 ≤ c.pc) →
    (c.l "top" = 0 → c.l "tc" = 0) ∧
    (c.l "top" ≠ 0 → c.l "tc" = g "cls" (c.l "top") + 1)
  topL : c.pc = 246 → c.l "top" = c.l "l"
  topOwned : (c.pc ≤ 256 ∨ 378 ≤ c.pc) → c.l "top" ≠ 0 → g "owner" (c.l "top") = c.id + 1
  topPos : c.pc = 254 → c.l "top" ≠ 0
  /-- A lock just won is the thread's; once its `below` is written it
  says what was on top. -/
  wonA : (c.pc = 20 ∨ (42 ≤ c.pc ∧ c.pc ≤ 44) ∨ c.pc = 244 ∨ c.pc = 245) →
    g "owner" (c.l "l") = c.id + 1
  wonB : (c.pc = 19 ∨ c.pc = 41) → c.l "old" = 0 → g "owner" (c.l "l") = c.id + 1
  pushed : c.pc = 245 → g "below" (c.l "l") = c.l "top"
  /-- A lock given up is not the thread's again before the release
  ends, by the fast path or the slow. -/
  gave : (257 ≤ c.pc ∧ c.pc ≤ 372) → g "owner" (c.l "l") ≠ c.id + 1
  relL : (255 ≤ c.pc ∧ c.pc ≤ 372) → c.l "l" = c.l "top" ∧ c.l "l" ≠ 0
  /-- A lock the thread owns is on its stack, at or under the top's
  class and the top itself if of its class, or just won. Not asked
  between the reference given back (the top may die) and the new top
  named. -/
  ownsA : (c.pc ≤ 18 ∨ (21 ≤ c.pc ∧ c.pc ≤ 40) ∨ (45 ≤ c.pc ∧ c.pc ≤ 243) ∨
      (246 ≤ c.pc ∧ c.pc ≤ 371) ∨ 373 ≤ c.pc) →
    ∀ y, g "owner" y = c.id + 1 → c.l "top" ≠ 0 ∧ g "cls" y ≤ g "cls" (c.l "top") ∧
      (g "cls" y = g "cls" (c.l "top") → y = c.l "top")
  ownsB : (c.pc = 19 ∨ c.pc = 20 ∨ (41 ≤ c.pc ∧ c.pc ≤ 44) ∨ c.pc = 244 ∨ c.pc = 245) →
    ∀ y, g "owner" y = c.id + 1 → y = c.l "l" ∨ (c.l "top" ≠ 0 ∧
      g "cls" y ≤ g "cls" (c.l "top") ∧ (g "cls" y = g "cls" (c.l "top") → y = c.l "top"))
  ownsC : (c.pc = 19 ∨ c.pc = 41) → c.l "old" ≠ 0 →
    ∀ y, g "owner" y = c.id + 1 → c.l "top" ≠ 0 ∧ g "cls" y ≤ g "cls" (c.l "top") ∧
      (g "cls" y = g "cls" (c.l "top") → y = c.l "top")
  /-- The stack: under a lock the thread owns and has pushed lies the
  next lock it owns, of a lower class, and nothing of its own
  between. -/
  stackA : (c.pc ≤ 18 ∨ (21 ≤ c.pc ∧ c.pc ≤ 40) ∨ (45 ≤ c.pc ∧ c.pc ≤ 243) ∨ 246 ≤ c.pc) →
    ∀ y, g "owner" y = c.id + 1 → g "below" y ≤ NLOCKS ∧
      (g "below" y ≠ 0 → g "owner" (g "below" y) = c.id + 1 ∧ g "cls" (g "below" y) < g "cls" y) ∧
      ∀ z, g "owner" z = c.id + 1 → g "cls" z < g "cls" y →
        g "below" y ≠ 0 ∧ g "cls" z ≤ g "cls" (g "below" y) ∧
        (g "cls" z = g "cls" (g "below" y) → z = g "below" y)
  stackB : (c.pc = 19 ∨ c.pc = 20 ∨ (41 ≤ c.pc ∧ c.pc ≤ 44) ∨ c.pc = 244 ∨ c.pc = 245) →
    ∀ y, g "owner" y = c.id + 1 → y ≠ c.l "l" → g "below" y ≤ NLOCKS ∧
      (g "below" y ≠ 0 → g "owner" (g "below" y) = c.id + 1 ∧ g "cls" (g "below" y) < g "cls" y) ∧
      ∀ z, g "owner" z = c.id + 1 → z ≠ c.l "l" → g "cls" z < g "cls" y →
        g "below" y ≠ 0 ∧ g "cls" z ≤ g "cls" (g "below" y) ∧
        (g "cls" z = g "cls" (g "below" y) → z = g "below" y)
  /-- A release has read what lies under the lock it gives up. -/
  nbOK : (256 ≤ c.pc ∧ c.pc ≤ 371) → c.l "nb" ≤ NLOCKS ∧
    (c.l "nb" ≠ 0 → g "owner" (c.l "nb") = c.id + 1 ∧ g "cls" (c.l "nb") < g "cls" (c.l "l")) ∧
    ∀ z, g "owner" z = c.id + 1 → g "cls" z < g "cls" (c.l "l") →
      c.l "nb" ≠ 0 ∧ g "cls" z ≤ g "cls" (c.l "nb") ∧ (g "cls" z = g "cls" (c.l "nb") → z = c.l "nb")
  /-- The reference given back, the lock uncovered is the stack's
  top, in the words of no lock that may be dead. -/
  nbOwn : (372 ≤ c.pc ∧ c.pc ≤ 377) → c.l "nb" ≤ NLOCKS ∧
    (c.l "nb" ≠ 0 → g "owner" (c.l "nb") = c.id + 1) ∧
    ∀ z, g "owner" z = c.id + 1 →
      c.l "nb" ≠ 0 ∧ g "cls" z ≤ g "cls" (c.l "nb") ∧ (g "cls" z = g "cls" (c.l "nb") → z = c.l "nb")
  nbTop : (373 ≤ c.pc ∧ c.pc ≤ 377) → c.l "top" = c.l "nb"
  nbZero : c.pc = 374 → c.l "nb" = 0
  nbPos : (c.pc = 376 ∨ c.pc = 377) → c.l "nb" ≠ 0
  kcNb : c.pc = 377 → c.l "kc" = g "cls" (c.l "nb")
  /-- The chain a ticket is for, and the chain a release serves: the
  chain P2 answered, which is the lock's class's. -/
  chB : ((32 ≤ c.pc ∧ c.pc ≤ 42) ∨ (267 ≤ c.pc ∧ c.pc ≤ 369)) → c.l "b" = c.l "oc"
  ocK : ((31 ≤ c.pc ∧ c.pc ≤ 236) ∨ (266 ≤ c.pc ∧ c.pc ≤ 369)) →
    c.l "oc" = g "cls" (c.l "l") + 1
  chOwn : (234 ≤ c.pc ∧ c.pc ≤ 236) → c.l "ch" = c.l "oc"
  /-- P3: the walker's own chain, the chain read above it, and so
  every chain the walk asks for and holds. -/
  mcOc : c.pc = 179 → c.l "mc" = c.l "oc"
  scAbove : c.pc = 180 → c.l "oc" < c.l "sc" ∧ c.l "sc" ≤ NCLASS
  chAbove : (92 ≤ c.pc ∧ c.pc ≤ 231) → c.l "ch" ≠ 0 →
    c.l "oc" < c.l "ch" ∧ c.l "ch" ≤ NCLASS
  chPos : (186 ≤ c.pc ∧ c.pc ≤ 231) → c.l "ch" ≠ 0
  chNz : (c.pc = 99 ∨ c.pc = 170) → c.l "ch" ≠ 0
  /-- From its second compare-and-swap through the block path, the
  flag of the CPU's lock is set: it set it under the lock's chain,
  which it holds, and only a release under that chain clears it. -/
  flagOuter : ((40 ≤ c.pc ∧ c.pc ≤ 42) ∨ (46 ≤ c.pc ∧ c.pc ≤ 236)) →
    g "waiters" (c.l "l") = 1
  /-- The levels: a thread's base is below NPRIO, and so the level
  the block's scan answers, the level queued at and the level lent. -/
  pChosen : (c.pc = 4 ∨ c.pc = 395) → c.l "p" < NPRIO
  baseB : 5 ≤ c.pc → g "base" (c.id + 1) < NPRIO
  bB : (60 ≤ c.pc ∧ c.pc ≤ 70) → c.l "b" < NPRIO
  qB : (62 ≤ c.pc ∧ c.pc ≤ 67) → c.l "q" < c.l "b"
  rB : (c.pc = 66 ∨ c.pc = 71) → c.l "r" < NPRIO
  pB : (72 ≤ c.pc ∧ c.pc ≤ 233) → c.l "p" < NPRIO
  qP : (110 ≤ c.pc ∧ c.pc ≤ 112) → c.l "q" < c.l "p"
  /-- Where a thread sleeps is a lock or none, and so is what a
  walker read there; past the walk's test of it, a lock. -/
  onB : ∀ τ, g "on" τ ≤ NLOCKS
  l2B : (169 ≤ c.pc ∧ c.pc ≤ 231) → c.l "l2" ≤ NLOCKS
  l2Pos : (175 ≤ c.pc ∧ c.pc ≤ 231) → c.l "l2" ≠ 0
  /-- The lock the walk stands at is a lock. -/
  xB : (91 ≤ c.pc ∧ c.pc ≤ 231) → 1 ≤ c.l "x" ∧ c.l "x" ≤ NLOCKS
  /-- The thread named again where the test takes it off its CPU,
  where P2 counts, and where its record is recycled. -/
  selfOff : (c.pc = 381 ∨ c.pc = 382 ∨ (387 ≤ c.pc ∧ c.pc ≤ 395)) → c.l "self" = c.id + 1
  csId : ((27 ≤ c.pc ∧ c.pc ≤ 29) ∨ (262 ≤ c.pc ∧ c.pc ≤ 264)) → c.l "cs" = c.id + 1
  /-- The retirer: its lock is a lock, dead from its compare-and-swap
  to its publication, `rp` what the object's `puts` word holds; the
  new class is a class. -/
  rlChosen : c.pc = 399 → c.l "rl" < NLOCKS
  rlRange : (400 ≤ c.pc ∧ c.pc ≤ 409) → 1 ≤ c.l "rl" ∧ c.l "rl" ≤ NLOCKS
  rpPuts : (c.pc = 401 ∨ c.pc = 402) → c.l "rp" ≤ g "puts" (c.l "rl")
  retA : c.pc = 402 → c.l "rg" = c.l "rp" →
    g "gets" (c.l "rl") % 2 = 1 ∧ c.l "rp" = g "puts" (c.l "rl")
  retB : (403 ≤ c.pc ∧ c.pc ≤ 409) →
    g "gets" (c.l "rl") % 2 = 1 ∧ c.l "rp" = g "puts" (c.l "rl")
  hvB : c.pc = 408 → c.l "hv" < NCLASS
  retC : c.pc = 409 → g "cls" (c.l "rl") < NCLASS
  /-- The three clauses of the joining line's invariant that need no
  queue (PLAN.md, "G8t"). From P2's store through the block path
  the thread's `tchain` is its lock's class's chain; the count a
  walker read of a record has not gone back, whoever lives in the
  record (a recycle keeps it); the chain the walk asks for is the
  chain it read there. -/
  tchK : (30 ≤ c.pc ∧ c.pc ≤ 241) → g "tchain" (c.id + 1) = g "cls" (c.l "l") + 1
  e0le : (168 ≤ c.pc ∧ c.pc ≤ 195) → c.l "e0" ≤ g "ep" (c.l "o")
  chSc : (c.pc = 181 ∨ (183 ≤ c.pc ∧ c.pc ≤ 195)) → c.l "ch" ≠ 0 → c.l "ch" = c.l "sc"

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
  (y = c.l "top" ∧ y ≠ 0 ∧ (c.pc ≤ 256 ∨ 378 ≤ c.pc)) ∨ (pushing c ∧ y = c.l "l")

/-- Mutual exclusion: two CPUs do not have one lock in hand. -/
def MutualExclusion {n : Nat} (s : Sys n) : Prop :=
  ∀ c c' : Fin n, ∀ y, HasLock (s.cpu c) y → HasLock (s.cpu c') y → c = c'

/-- A release clears the owner word of a lock its thread owns. -/
def ReleaseByOwner {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (s.cpu c).pc = 256 → s.g "owner" ((s.cpu c).l "l") = c.val + 1

/-- An owner word names a thread only while the lock is on that
thread's stack, at or under its top's class, or just won by it; a
lock on the stack has under it, by `below`, a lock the thread owns,
of a lower class. Not said of the instant between a release's
reference given back and the new top named (372). -/
def OwnerOnStack {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ y, s.g "owner" y = c.val + 1 → (s.cpu c).pc ≠ 372 →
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
queue: the thread is enrolled from 48 on. -/
def FlagUnderChain {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ((40 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 42) ∨
      (46 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236)) →
    s.g "waiters" ((s.cpu c).l "l") = 1

/-- A CPU never waits for a chain it holds. -/
def NoSelfWait {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, waitP (s.cpu c).pc → Holds (s.cpu c) (wch (s.cpu c)) →
    (s.cpu c).l "tk" ≠ s.g "lk_owner" (wch (s.cpu c))

/-- About to draw a ticket, or waiting on one. -/
abbrev askP (p : Nat) : Prop := p = 33 ∨ p = 187 ∨ p = 268 ∨ waitP p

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
    (((s.cpu c).pc = 12 ∨ (s.cpu c).pc = 28 ∨ (s.cpu c).pc = 177 ∨ (s.cpu c).pc = 232 ∨
        (s.cpu c).pc = 263) → s.g "gets" ((s.cpu c).l "l") % 2 = 0) ∧
    ((s.cpu c).pc = 376 → s.g "gets" ((s.cpu c).l "nb") % 2 = 0)

/-- From P2's store through the block path, to the end of its sleep,
a thread's record names the chain of the lock it set out for: what
P3 reads of a thread asleep. -/
def OwnChainNamed {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 241) →
    s.g "tchain" (c.val + 1) = s.g "cls" ((s.cpu c).l "l") + 1

/-- The count a walker read of a record has not gone back, whoever
lives in the record now. -/
def CountNotBack {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (168 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 195) →
    (s.cpu c).l "e0" ≤ s.g "ep" ((s.cpu c).l "o")

end Concurrency.LendLock2
