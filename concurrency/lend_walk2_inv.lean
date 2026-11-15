-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2

/-!
# concurrency/lend_walk2_inv.lean

The invariant of lend_walk2.lean, stated: lend_walk_inv.lean's,
carried to the program whose release wakes one. Definitions only;
lend_walk2_step.lean proves it across a step and
lend_walk2_cover.lean of every reachable state, with the goals at
the end as theorems. concurrency/lend_walk2_sim.py checks the
clauses on executions.

As in the first family: which chain a CPU holds is read off its pc
and locals (`outer`, `hopNew`, `hopOld`, `rel`), since one ticket
local serves two chains; a thread's locks are a stack through
`below`; a thread's `top` is the highest lock it owns and it sleeps
only above it, which is what makes the walk's chains ascend.

What is new is who a walk may be lending to. In the first family a
walker that had read an owner `o` of lock `x` under x's chain knew
that `o` still owned `x` or had cleared the owner word and waited
for the chain. Here the walk at a free lock reads the turnstile's
inheritor instead, and a turnstile may lend to a thread a release
has popped. So there is one predicate for all of it, `Cand t b`:
thread `t` owns lock `b`, or its CPU, with `l = b`, is between its
clear of `b`'s owner word and its lend_return (`relWin`), or is in
transit for `b` (`tranWin`): popped and still in its sleep loop,
woken and trying the lock again, or enrolled again and not yet
through its own lend_return. A candidate stays one while anyone who
relies on it holds b's chain lock: its only ways out are its own
lend_return, under that chain lock, and owning the lock. `Cand`
does not read the lending words; that a turnstile lends only to a
candidate is the cover's (lend_walk2_cover.lean), and the walk
needs it at one instruction, where it reads the inheritor.

A popped thread stays asleep until its popper wakes it (`Popped`):
it sleeps while its state is BLOCKED, only a popper changes that,
and a thread has one popper at a time, since a popper finds its
thread by the `on` word, under the chain lock, and clears it
(`wkOn`, `sleepSt`).
-/

set_option warningAsError true

namespace Concurrency.LendWalk2.Base
open Model

/-! ## Roles by pc -/

/-- Holds its own lock's chain, `l`: from the acquire's exit to the
serve, in `take` (25 to 27) and through the block path (33 to 167). -/
def outer (c : Cpu) : Prop := (25 ≤ c.pc ∧ c.pc ≤ 27) ∨ (33 ≤ c.pc ∧ c.pc ≤ 167)

/-- Holds the released lock's chain, `l`, in `release`. -/
def rel (c : Cpu) : Prop := 192 ≤ c.pc ∧ c.pc ≤ 255

/-- Holds a hop's chain, and which: `l2` from the hop's acquire to its
serve or to the move of `x`; then `x`, when it is not the walker's
own lock, to the serve that drops the hop. -/
def hopNew (c : Cpu) : Prop :=
  (150 ≤ c.pc ∧ c.pc ≤ 152) ∨ (156 ≤ c.pc ∧ c.pc ≤ 159) ∨ c.pc = 162 ∨ c.pc = 163
def hopOld (c : Cpu) : Prop :=
  (c.pc = 164 ∨ (59 ≤ c.pc ∧ c.pc ≤ 67) ∨ (72 ≤ c.pc ∧ c.pc ≤ 136)) ∧ c.l "x" ≠ c.l "l"

/-- CPU `c` holds chain `b`. -/
def Holds (c : Cpu) (b : Nat) : Prop :=
  ((outer c ∨ rel c) ∧ b = c.l "l") ∨ (hopNew c ∧ b = c.l "l2") ∨ (hopOld c ∧ b = c.l "x")

/-- CPU `c` has drawn a ticket for chain `ch` and not yet seen it
served. -/
def waiting (c : Cpu) : Prop :=
  (20 ≤ c.pc ∧ c.pc ≤ 24) ∨ (145 ≤ c.pc ∧ c.pc ≤ 149) ∨ (187 ≤ c.pc ∧ c.pc ≤ 191)

/-- `sv` was just read from the owner word of `ch`. -/
def freshSv (c : Cpu) : Prop :=
  c.pc = 21 ∨ c.pc = 24 ∨ c.pc = 146 ∨ c.pc = 149 ∨ c.pc = 188 ∨ c.pc = 191

/-- Between enrolment and the woken thread's clear: `on[self]` may
name a lock. -/
def blocking (c : Cpu) : Prop := 34 ≤ c.pc ∧ c.pc ≤ 174

/-- Won a lock's compare-and-swap and not yet pushed it. -/
def pushing (c : Cpu) : Prop :=
  ((c.pc = 12 ∨ c.pc = 26) ∧ c.l "old" = 0) ∨ (13 ≤ c.pc ∧ c.pc ≤ 14) ∨ (27 ≤ c.pc ∧ c.pc ≤ 30)

/-- Cleared the owner word of `l` and not yet inside its chain lock. -/
def clearing (c : Cpu) : Prop := 184 ≤ c.pc ∧ c.pc ≤ 191

/-- Cleared the owner word of `l` and not yet through lend_return. -/
def relWin (c : Cpu) : Prop := 184 ≤ c.pc ∧ c.pc ≤ 199

/-- In transit for `l`: popped and still in the sleep loop; woken;
trying the lock again; enrolled again and not yet through its own
lend_return. -/
def tranWin (g : Store) (c : Cpu) : Prop :=
  (168 ≤ c.pc ∧ c.pc ≤ 174 ∧ g "on" (c.id + 1) = 0) ∨ (175 ≤ c.pc ∧ c.pc ≤ 176) ∨
  (10 ≤ c.pc ∧ c.pc ≤ 12) ∨ (17 ≤ c.pc ∧ c.pc ≤ 26) ∨ (33 ≤ c.pc ∧ c.pc ≤ 41)

/-- Thread `t` is one a turnstile of lock `b` may lend to. -/
def Cand {n : Nat} (s : Sys n) (t b : Nat) : Prop :=
  s.g "owner" b = t ∨
  ∃ k : Fin n, k.val + 1 = t ∧ (s.cpu k).l "l" = b ∧
    (relWin (s.cpu k) ∨ tranWin s.g (s.cpu k))

/-- Read the thread `o` to lend to at hop `x` under its chain and not
yet read what `o` sleeps on. -/
def pinning (c : Cpu) : Prop := (61 ≤ c.pc ∧ c.pc ≤ 64) ∨ (72 ≤ c.pc ∧ c.pc ≤ 133)

/-! ## The invariant -/

/-- The per-CPU clauses. The CPU's thread is `c.id + 1`. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 258
  /-- The else-jumps after a `ret` or a jump are never reached. -/
  dead : c.pc ≠ 16 ∧ c.pc ≠ 32 ∧ c.pc ≠ 39 ∧ c.pc ≠ 52 ∧ c.pc ≠ 71 ∧ c.pc ≠ 89 ∧ c.pc ≠ 107 ∧
    c.pc ≠ 118 ∧ c.pc ≠ 141 ∧ c.pc ≠ 155 ∧ c.pc ≠ 197 ∧ c.pc ≠ 238
  self : 1 ≤ c.pc → c.l "self" = c.id + 1
  /-- The lock in hand is a lock, and above the stack when taken. -/
  lChosen : c.pc = 8 → c.l "l" < NLOCKS
  lRange : 9 ≤ c.pc → c.pc ≤ 178 → 1 ≤ c.l "l" ∧ c.l "l" ≤ NLOCKS
  lAbove : ((10 ≤ c.pc ∧ c.pc ≤ 14) ∨ (17 ≤ c.pc ∧ c.pc ≤ 30) ∨ (33 ≤ c.pc ∧ c.pc ≤ 176)) →
    c.l "top" < c.l "l"
  topB : c.l "top" ≤ NLOCKS
  topOwned : c.l "top" ≠ 0 → (c.pc ≤ 183 ∨ c.pc = 258) → g "owner" (c.l "top") = c.id + 1
  topPos : c.pc = 181 → c.l "top" ≠ 0
  /-- A lock just won is the thread's; once its `below` is written it
  says what was on top. -/
  won : pushing c → g "owner" (c.l "l") = c.id + 1
  pushed : (c.pc = 14 ∨ c.pc = 30) → g "below" (c.l "l") = c.l "top"
  /-- A lock given up is not the thread's again before the release
  ends. -/
  gave : (184 ≤ c.pc ∧ c.pc ≤ 257) → g "owner" (c.l "l") ≠ c.id + 1
  relL : (182 ≤ c.pc ∧ c.pc ≤ 257) → c.l "l" = c.l "top" ∧ c.l "l" ≠ 0
  /-- A lock the thread owns is on its stack, or just won. -/
  ownsBelow : ∀ y, g "owner" y = c.id + 1 → y ≤ c.l "top" ∨ (pushing c ∧ y = c.l "l")
  /-- The stack: under a lock the thread owns and has pushed lies the
  next lock it owns, and nothing of its own between. -/
  stackOK : ∀ y, g "owner" y = c.id + 1 → y ≤ c.l "top" →
    g "below" y < y ∧ (g "below" y ≠ 0 → g "owner" (g "below" y) = c.id + 1) ∧
    ∀ z, g "owner" z = c.id + 1 → z < y → z ≤ g "below" y
  /-- A release has read what lies under the lock it gives up. -/
  nbOK : (183 ≤ c.pc ∧ c.pc ≤ 257) →
    c.l "nb" < c.l "l" ∧ (c.l "nb" ≠ 0 → g "owner" (c.l "nb") = c.id + 1) ∧
    ∀ z, g "owner" z = c.id + 1 → z < c.l "l" → z ≤ c.l "nb"
  /-- The thread is enrolled only in the block path, on its lock. -/
  asleepAbove : g "on" (c.id + 1) ≠ 0 → blocking c ∧ g "on" (c.id + 1) = c.l "l"
  /-- An enrolled sleeper is BLOCKED: only its popper changes that,
  after clearing its `on` word. -/
  sleepSt : (166 ≤ c.pc ∧ c.pc ≤ 173) → g "on" (c.id + 1) ≠ 0 → g "state" (c.id + 1) = 0
  /-- A state read as not BLOCKED is not BLOCKED, and the thread has
  been popped. -/
  stOn : (c.pc = 170 ∨ c.pc = 173) → c.l "st" ≠ 0 →
    g "on" (c.id + 1) = 0 ∧ g "state" (c.id + 1) ≠ 0
  /-- A woken thread's `on` word is clear. -/
  woke : (174 ≤ c.pc ∧ c.pc ≤ 176) → g "on" (c.id + 1) = 0
  /-- The chain a ticket is for. -/
  chOuter : ((18 ≤ c.pc ∧ c.pc ≤ 28) ∨ (185 ≤ c.pc ∧ c.pc ≤ 256)) → c.l "ch" = c.l "l"
  chHop : (143 ≤ c.pc ∧ c.pc ≤ 163) → c.l "ch" = c.l "l2"
  xNe : ((66 ≤ c.pc ∧ c.pc ≤ 67) ∨ (135 ≤ c.pc ∧ c.pc ≤ 136)) → c.l "x" ≠ c.l "l"
  chDrop : (c.pc = 67 ∨ c.pc = 136) → c.l "ch" = c.l "x"
  chOwn : c.pc = 167 → c.l "ch" = c.l "l"
  /-- The walk stands at or above its own lock, and the next hop is
  above where it stands. -/
  xAbove : (59 ≤ c.pc ∧ c.pc ≤ 164) → c.l "l" ≤ c.l "x" ∧ c.l "x" ≤ NLOCKS
  l2Above : (134 ≤ c.pc ∧ c.pc ≤ 163) → c.l "l2" = 0 ∨ (c.l "x" < c.l "l2" ∧ c.l "l2" ≤ NLOCKS)
  l2Pos : (142 ≤ c.pc ∧ c.pc ≤ 163) → c.l "l2" ≠ 0
  /-- The pop's scan: a sleeper of `l` found stays one while the chain
  lock is held. -/
  mRd : c.pc = 207 → c.l "m" = c.l "l" → g "on" (c.l "w") = c.l "l"
  mOn : (208 ≤ c.pc ∧ c.pc ≤ 211) → g "on" (c.l "w") = c.l "l"
  wkOn : (203 ≤ c.pc ∧ c.pc ≤ 217) → c.l "wk" ≠ 0 → g "on" (c.l "wk") = c.l "l"

/-- A walker that has read whom to lend to at a hop, under the hop's
chain lock: that thread is still a candidate of the hop's lock. -/
def ownerPinned {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, pinning (s.cpu c) → (s.cpu c).l "o" ≠ 0 →
    Cand s ((s.cpu c).l "o") ((s.cpu c).l "x")

/-- A thread popped and not yet woken is in its sleep loop on the
popper's lock, BLOCKED, its `on` word clear. -/
def Popped {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (218 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 253) → (s.cpu c).l "wk" ≠ 0 →
    ∃ k : Fin n, k.val + 1 = (s.cpu c).l "wk" ∧
      168 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 173 ∧ (s.cpu k).l "l" = (s.cpu c).l "l" ∧
      s.g "on" ((s.cpu c).l "wk") = 0 ∧ s.g "state" ((s.cpu c).l "wk") = 0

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
  popped : Popped s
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
  ∀ c : Fin n, (59 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 164) →
    (s.cpu c).l "l" ≤ (s.cpu c).l "x" ∧ (s.cpu c).l "x" ≤ NLOCKS

/-- A wake finds its thread asleep and BLOCKED. -/
def WakeFindsBlocked {n : Nat} (s : Sys n) : Prop :=
  ∀ c : Fin n, (s.cpu c).pc = 253 → (s.cpu c).l "wk" ≠ 0 →
    s.g "state" ((s.cpu c).l "wk") = 0

end Concurrency.LendWalk2.Base
