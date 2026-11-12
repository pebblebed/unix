-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk

/-!
# concurrency/lend_walk_inv.lean

The walk's invariant, stated. A CHECKPOINT (HACKING.md): definitions
only. Nothing here is proved; `Inv` is not yet shown to hold of the
initial state or to be kept by a step, and the three goals at the end
are definitions of propositions, not theorems. Owed: `inv_init`,
`inv_step`, and the goals from `Inv`. concurrency/lend_walk_sim.py
checks the goals on executions.

A CPU holds up to two chain locks with one ticket local, so the
core lock's usual clause (a holder's ticket is the owner word) cannot
be said of a local. It is said of roles: which chain a CPU holds is
read off its pc and locals (`outer`, `hop`, `rel`), a chain has at
most one holder, and a waiter's ticket is never the one being served
while the chain has a holder.

A thread's locks are a stack through `below` (`stackOK`), so that a
release leaves `top` at the highest lock still owned (`nbOK`, read
before the owner word is cleared: lend_walk_sim.py found the test
wrong the other way round).

The rank facts are what make the walk's chains ascend. A thread's
`top` is the highest lock it owns; it sleeps only on a lock above
`top` (`asleepAbove`); every lock it owns is at most `top`, but for
the one it has just won and not yet pushed (`ownsBelow`). A walker
that has read an owner `o` under a hop's chain lock and not yet read
`on[o]` knows `o` still owns that lock or has cleared the owner word
and is waiting for the chain lock the walker holds (`ownerPinned`),
so if `on[o]` then names a lock, `o` is asleep owning the hop's lock,
and the lock named is above it (`l2Above`).
-/

set_option warningAsError true

namespace Concurrency.LendWalk
open Model

/-! ## Roles by pc -/

/-- Holds its own lock's chain, `l`: from the acquire's exit to the
serve, in `take` (23 to 25) and through the block path (30 to 141). -/
def outer (c : Cpu) : Prop := (23 ≤ c.pc ∧ c.pc ≤ 25) ∨ (30 ≤ c.pc ∧ c.pc ≤ 141)

/-- Holds the released lock's chain, `l`, in `release`. -/
def rel (c : Cpu) : Prop := 165 ≤ c.pc ∧ c.pc ≤ 184

/-- Holds a hop's chain, and which: `l2` from the hop's acquire to its
serve or to the move of `x`; then `x`, when it is not the walker's
own lock, to the serve that drops the hop. -/
def hopNew (c : Cpu) : Prop :=
  (124 ≤ c.pc ∧ c.pc ≤ 126) ∨ (130 ≤ c.pc ∧ c.pc ≤ 133) ∨ c.pc = 136 ∨ c.pc = 137
def hopOld (c : Cpu) : Prop :=
  (c.pc = 138 ∨ (47 ≤ c.pc ∧ c.pc ≤ 52) ∨ (57 ≤ c.pc ∧ c.pc ≤ 110)) ∧ c.l "x" ≠ c.l "l"

/-- CPU `c` holds chain `b`. -/
def Holds (c : Cpu) (b : Nat) : Prop :=
  ((outer c ∨ rel c) ∧ b = c.l "l") ∨ (hopNew c ∧ b = c.l "l2") ∨ (hopOld c ∧ b = c.l "x")

/-- CPU `c` has drawn a ticket for chain `ch` and not yet seen it
served. -/
def waiting (c : Cpu) : Prop :=
  (18 ≤ c.pc ∧ c.pc ≤ 22) ∨ (119 ≤ c.pc ∧ c.pc ≤ 123) ∨ (160 ≤ c.pc ∧ c.pc ≤ 164)

/-- `sv` was just read from the owner word of `ch`. -/
def freshSv (c : Cpu) : Prop :=
  c.pc = 19 ∨ c.pc = 22 ∨ c.pc = 120 ∨ c.pc = 123 ∨ c.pc = 161 ∨ c.pc = 164

/-- Between enrolment and the wake: `on[self]` may name a lock. -/
def blocking (c : Cpu) : Prop := 31 ≤ c.pc ∧ c.pc ≤ 148

/-- Won a lock's compare-and-swap and not yet pushed it. -/
def pushing (c : Cpu) : Prop :=
  ((c.pc = 11 ∨ c.pc = 24) ∧ c.l "old" = 0) ∨ (12 ≤ c.pc ∧ c.pc ≤ 13) ∨ (25 ≤ c.pc ∧ c.pc ≤ 28)

/-- Cleared the owner word of `l` and not yet inside its chain lock. -/
def clearing (c : Cpu) : Prop := 157 ≤ c.pc ∧ c.pc ≤ 164

/-- Read the owner `o` of hop `x` under its chain and not yet read
what `o` sleeps on. -/
def pinning (c : Cpu) : Prop := c.pc = 49 ∨ (57 ≤ c.pc ∧ c.pc ≤ 107)

/-! ## The invariant -/

/-- The per-CPU clauses. The CPU's thread is `c.id + 1`. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 187
  /-- The else-jumps after a `ret` or a jump are never reached. -/
  dead : c.pc ≠ 40 ∧ c.pc ≠ 56 ∧ c.pc ≠ 63 ∧ c.pc ≠ 81 ∧ c.pc ≠ 92 ∧ c.pc ≠ 115 ∧ c.pc ≠ 129 ∧
    c.pc ≠ 169
  self : 1 ≤ c.pc → c.l "self" = c.id + 1
  /-- The lock in hand is a lock, and above the stack when taken. -/
  lChosen : c.pc = 8 → c.l "l" < NLOCKS
  lRange : 9 ≤ c.pc → c.pc ≤ 151 → 1 ≤ c.l "l" ∧ c.l "l" ≤ NLOCKS
  lAbove : ((10 ≤ c.pc ∧ c.pc ≤ 13) ∨ (15 ≤ c.pc ∧ c.pc ≤ 28) ∨ (30 ≤ c.pc ∧ c.pc ≤ 148)) →
    c.l "top" < c.l "l"
  topOwned : c.l "top" ≠ 0 → (c.pc ≤ 156 ∨ c.pc = 187) → g "owner" (c.l "top") = c.id + 1
  topPos : c.pc = 154 → c.l "top" ≠ 0
  /-- A lock just won is the thread's; once its `below` is written it
  says what was on top. -/
  won : pushing c → g "owner" (c.l "l") = c.id + 1
  pushed : (c.pc = 13 ∨ c.pc = 28) → g "below" (c.l "l") = c.l "top"
  /-- A lock given up is not the thread's again before the release
  ends. -/
  gave : (157 ≤ c.pc ∧ c.pc ≤ 186) → g "owner" (c.l "l") ≠ c.id + 1
  relL : (155 ≤ c.pc ∧ c.pc ≤ 186) → c.l "l" = c.l "top" ∧ c.l "l" ≠ 0
  /-- A lock the thread owns is on its stack, or just won. -/
  ownsBelow : ∀ y, g "owner" y = c.id + 1 → y ≤ c.l "top" ∨ (pushing c ∧ y = c.l "l")
  /-- The stack: under a lock the thread owns and has pushed lies the
  next lock it owns, and nothing of its own between. -/
  stackOK : ∀ y, g "owner" y = c.id + 1 → y ≤ c.l "top" →
    g "below" y < y ∧ (g "below" y ≠ 0 → g "owner" (g "below" y) = c.id + 1) ∧
    ∀ z, g "owner" z = c.id + 1 → z < y → z ≤ g "below" y
  /-- A release has read what lies under the lock it gives up. -/
  nbOK : (156 ≤ c.pc ∧ c.pc ≤ 186) →
    c.l "nb" < c.l "l" ∧ (c.l "nb" ≠ 0 → g "owner" (c.l "nb") = c.id + 1) ∧
    ∀ z, g "owner" z = c.id + 1 → z < c.l "l" → z ≤ c.l "nb"
  /-- The thread is enrolled only in the block path, on its lock. -/
  asleepAbove : g "on" (c.id + 1) ≠ 0 → blocking c ∧ g "on" (c.id + 1) = c.l "l"
  /-- A woken thread has cleared its `on` word (lend_walk.lean,
  `blockOn`, says what that stands for). -/
  woke : c.pc = 149 → g "on" (c.id + 1) = 0
  /-- The chain a ticket is for. -/
  chOuter : ((16 ≤ c.pc ∧ c.pc ≤ 26) ∨ (158 ≤ c.pc ∧ c.pc ≤ 185)) → c.l "ch" = c.l "l"
  chHop : (117 ≤ c.pc ∧ c.pc ≤ 137) → c.l "ch" = c.l "l2"
  xNe : ((51 ≤ c.pc ∧ c.pc ≤ 52) ∨ (109 ≤ c.pc ∧ c.pc ≤ 110)) → c.l "x" ≠ c.l "l"
  chDrop : (c.pc = 52 ∨ c.pc = 110) → c.l "ch" = c.l "x"
  chOwn : c.pc = 141 → c.l "ch" = c.l "l"
  /-- The walk stands at or above its own lock, and the next hop is
  above where it stands. -/
  xAbove : (47 ≤ c.pc ∧ c.pc ≤ 138) → c.l "l" ≤ c.l "x" ∧ c.l "x" ≤ NLOCKS
  l2Above : (108 ≤ c.pc ∧ c.pc ≤ 137) → c.l "l2" = 0 ∨ (c.l "x" < c.l "l2" ∧ c.l "l2" ≤ NLOCKS)
  l2Pos : (116 ≤ c.pc ∧ c.pc ≤ 137) → c.l "l2" ≠ 0

/-- A walker that has read an owner under a hop's chain lock: the
thread read still owns that lock, or its CPU has cleared the owner
word and waits for the chain lock the walker holds. -/
def ownerPinned {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, pinning (s.cpu c) → (s.cpu c).l "o" ≠ 0 →
    s.g "owner" ((s.cpu c).l "x") = (s.cpu c).l "o" ∨
    ∃ c' : Fin n, c'.val + 1 = (s.cpu c).l "o" ∧ clearing (s.cpu c') ∧
      (s.cpu c').l "l" = (s.cpu c).l "x"

/-- The chain locks: the two words, one holder, and the waiters'
tickets. -/
structure Chains {n : Nat} (s : Sys n) : Prop where
  le : ∀ b, s.g "lk_owner" b ≤ s.g "lk_next" b
  one : ∀ c c' b, Holds (s.cpu c) b → Holds (s.cpu c') b → c = c'
  held : ∀ c b, Holds (s.cpu c) b → s.g "lk_owner" b < s.g "lk_next" b
  tk : ∀ c, waiting (s.cpu c) →
    s.g "lk_owner" ((s.cpu c).l "ch") ≤ (s.cpu c).l "tk" ∧
    (s.cpu c).l "tk" < s.g "lk_next" ((s.cpu c).l "ch")
  tkU : ∀ c c', c ≠ c' → waiting (s.cpu c) → waiting (s.cpu c') →
    (s.cpu c).l "ch" = (s.cpu c').l "ch" → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk"
  /-- While a chain has a holder no waiter's ticket is being served. -/
  tkNot : ∀ c c' b, Holds (s.cpu c) b → waiting (s.cpu c') → (s.cpu c').l "ch" = b →
    (s.cpu c').l "tk" ≠ s.g "lk_owner" b
  sv : ∀ c, freshSv (s.cpu c) → (s.cpu c).l "sv" ≤ s.g "lk_owner" ((s.cpu c).l "ch")

structure Inv {n : Nat} (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NTHREADS
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  chains : Chains s
  pinned : ownerPinned s
  /-- Words of no thread and no lock stay 0. -/
  onDead : ∀ t, (t = 0 ∨ n < t) → s.g "on" t = 0
  ownerRange : ∀ y, s.g "owner" y ≤ n

/-! ## The goals, as propositions -/

/-- Lock order: a CPU waits for a chain only while every chain it
holds has a lower index. -/
def LockOrder {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, waiting (s.cpu c) → ∀ b, Holds (s.cpu c) b → b < (s.cpu c).l "ch"

/-- At most two chains are held by one CPU, and then the lower is its
own lock's. -/
def TwoChains {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, ∀ b b', Holds (s.cpu c) b → Holds (s.cpu c) b' → b < b' →
    b = (s.cpu c).l "l" ∧ outer (s.cpu c)

/-- The hop bound: a walk stands at a lock at or above its own, so it
moves at most NLOCKS - 1 times (`x` only grows, `l2Above`). -/
def HopBound {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (47 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 138) →
    (s.cpu c).l "l" ≤ (s.cpu c).l "x" ∧ (s.cpu c).l "x" ≤ NLOCKS

end Concurrency.LendWalk
