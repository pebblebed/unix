-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import model.TSO
import model.Tactics
import concurrency.corelock

/-!
# concurrency/turnstile.lean

Turnstiles: the sleep queue of a contended adaptive lock
(concurrency/INVARIANTS.md, "Turnstile"; PLAN.md, "Wait queues").
Every thread owns one turnstile, allocated with it. A lock names its
active turnstile in one word, 0 while uncontended. The first thread to
block donates its turnstile to the lock; later blockers keep theirs;
a woken head takes the next head's turnstile and the next head's
becomes the lock's. So every thread leaves with a turnstile, the
active turnstiles are exactly the contended locks, and both
operations are O(1). The chain lock, a sleepq lock hashed from the
lock's address, guards the lock's turnstile; callers hold it
(adaptive.lean takes it before `turnstile_block` and
`turnstile_wakeone`), and the blocker keeps it across the switch
until the thread switched to serves it (PLAN.md, "Blocking across
CPUs").

The model's state: per thread `ts` (the turnstile it owns) and
`tnext` (its FIFO link); per lock `lts` (its active turnstile); per
turnstile `sobj`, `head`, `tail`, `cnt`; the thread states and the
chain locks. Turnstile i is thread i's by birth; ids are 1..NTHREADS.
The scheduler's block path and `sched_wake` are abstracted as in
adaptive.lean: publish BLOCKED, serve the chain lock, sleep until
woken; the wake is the BLOCKED -> WAKING CAS.

What is proved: see the invariant below (in progress; the trusted
turnstile.c's axiom line stands until the step theorem lands).
-/

namespace Concurrency.Turnstile
open Model

/-! ## Constants and the program -/

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def WAKING   : Nat := 3
/-- Threads, and their turnstiles, are 1..NTHREADS; one per CPU. -/
def NTHREADS : Nat := 4
/-- Locks are 1..NLOCKS. -/
def NLOCKS : Nat := 2
/-- Chains are 1..NCHAIN. -/
def NCHAIN : Nat := 2

/-- No thread, no turnstile (threads/thread.h). -/
def cNONE : Expr := .sym "THREAD_NONE" 0
def cTSNONE : Expr := .sym "TURNSTILE_NONE" 0

def stateOf (t : Expr) : Ref := Ref.at "state" t
def tsOf (t : Expr) : Ref := Ref.at "ts" t        -- thread t's turnstile
def tnextOf (t : Expr) : Ref := Ref.at "tnext" t  -- thread t's FIFO link
def ltsOf (l : Expr) : Ref := Ref.at "lts" l      -- lock l's active turnstile
def sobjOf (ts : Expr) : Ref := Ref.at "sobj" ts
def headOf (ts : Expr) : Ref := Ref.at "head" ts
def tailOf (ts : Expr) : Ref := Ref.at "tail" ts
def cntOf (ts : Expr) : Ref := Ref.at "cnt" ts
def curOf (c : Expr) : Ref := Ref.at "current" c
def blkOf (c : Expr) : Ref := Ref.at "blk" c
def lkNext (b : Expr) : Ref := Ref.at "lk_next" b
def lkOwner (b : Expr) : Ref := Ref.at "lk_owner" b

/-- The chain lock, concurrency/corelock.lean inlined; the test
program's, since the callers hold it. -/
def chainAcquire : Stmt :=
  Concurrency.CoreLock.acquire (lkNext (.var "b")) (lkOwner (.var "b")) "tk" "sv"
def chainRelease : Stmt := Concurrency.CoreLock.release (lkOwner (.var "b"))

/-- `sched_block()`, abstracted: record the chain, publish BLOCKED,
serve the chain lock, sleep until a waker moves the state off
BLOCKED, run again (scheduler/loop.lean's block path, as in
adaptive.lean). -/
def schedBlock : Stmt :=
  .seq (.xchg "_" (stateOf (.var "self")) (.lit BLOCKED))
  (.seq (.fetchAdd "_" (lkOwner (.var "b")) (.lit 1))
  (.seq (.load "st2" (stateOf (.var "self")))
  (.seq (.«while» (.eq (.var "st2") (.lit BLOCKED))
          (.seq (.prim "pause") (.load "st2" (stateOf (.var "self")))))
        (.xchg "_" (stateOf (.var "self")) (.lit RUNNING)))))

/-- `sched_wake(t)`, abstracted: the BLOCKED -> WAKING CAS. -/
def schedWake : Stmt := .cas "wo" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING)

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- `turnstile_block(l, b)`: chain lock held. Donate if the lock has
no turnstile, append self to the FIFO, count, block. -/
def block : Stmt := .block (seqs [
  .load "self" (curOf .cpu),
  .load "ts" (ltsOf (.var "l")),
  .ite (.eq (.var "ts") cTSNONE)
    (seqs [.load "ts" (tsOf (.var "self")),
           .store (ltsOf (.var "l")) (.var "ts"),
           .store (sobjOf (.var "ts")) (.var "l")])
    .skip,
  .store (tnextOf (.var "self")) cNONE,
  .load "h" (headOf (.var "ts")),
  .ite (.eq (.var "h") cNONE)
    (.store (headOf (.var "ts")) (.var "self"))
    (seqs [.load "tl" (tailOf (.var "ts")),
           .store (tnextOf (.var "tl")) (.var "self")]),
  .store (tailOf (.var "ts")) (.var "self"),
  .load "c" (cntOf (.var "ts")),
  .store (cntOf (.var "ts")) (.add (.var "c") (.lit 1)),
  .prim "turnstile_count",
  .store (blkOf .cpu) (.var "b"),
  .call "sched_block()" schedBlock])

/-- `more = turnstile_wakeone(l)`: chain lock held. Pop the head,
hand it a turnstile, wake it; report whether any remain. -/
def wakeone : Stmt := .block (seqs [
  .load "ts" (ltsOf (.var "l")),
  .ite (.eq (.var "ts") cTSNONE) (.seq (.assign "more" (.lit 0)) .ret) .skip,
  .load "t" (headOf (.var "ts")),
  .load "n" (tnextOf (.var "t")),
  .store (headOf (.var "ts")) (.var "n"),
  .load "c" (cntOf (.var "ts")),
  .store (cntOf (.var "ts")) (.sub (.var "c") (.lit 1)),
  .ite (.eq (.var "n") cNONE)
    -- last waiter: the turnstile goes back with it
    (seqs [.store (tailOf (.var "ts")) cNONE,
           .store (ltsOf (.var "l")) cTSNONE,
           .store (sobjOf (.var "ts")) (.sym "NULL" 0),
           .assign "more" (.lit 0)])
    -- the next head's turnstile becomes the lock's; the woken thread
    -- leaves with the next head's own
    (seqs [.load "m" (tsOf (.var "n")),
           .store (tsOf (.var "t")) (.var "m"),
           .store (tsOf (.var "n")) (.var "ts"),
           .assign "more" (.lit 1)]),
  .call "sched_wake(t)" schedWake])

/-- The once-per-CPU prologue: this CPU runs thread cpu + 1, which
owns turnstile cpu + 1. -/
def initCpu : Stmt :=
  .seq (.xchg "_" (curOf .cpu) (.add .cpu (.lit 1)))
  (.seq (.xchg "_" (stateOf (.add .cpu (.lit 1))) (.lit RUNNING))
        (.xchg "_" (tsOf (.add .cpu (.lit 1))) (.add .cpu (.lit 1))))

/-- What every CPU in the proof runs, forever: pick a lock, take its
chain lock, and either block on it or wake one waiter. -/
def test : Stmt :=
  .seq initCpu
    (.«while» .tt
      (.seq (.choose "l" (.lit NLOCKS))
      (.seq (.assign "l" (.add (.var "l") (.lit 1)))
      (.seq (.assign "b" (.add (.mod (.var "l") (.lit NCHAIN)) (.lit 1)))
      (.seq chainAcquire
      (.seq (.choose "op" (.lit 2))
            (.ite (.eq (.var "op") (.lit 0))
              block
              (.seq wakeone chainRelease))))))))

def prog : List Instr := compile test 0

theorem prog_length : prog.length = 68 := by decide

theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .br .tt 68,   -- 3
      .choose "l" (.lit 2),   -- 4
      .assign "l" (.add (.var "l") (.lit 1)),   -- 5
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 6
      .prim "preempt_disable",   -- 7
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 8
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 9
      .br (.ne (.var "sv") (.var "tk")) 14,   -- 10
      .prim "pause",   -- 11
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 12
      .jmp 10,   -- 13
      .choose "op" (.lit 2),   -- 14
      .br (.eq (.var "op") (.lit 0)) 44,   -- 15
      .load "self" (Ref.at "current" .cpu),   -- 16
      .load "ts" (Ref.at "lts" (.var "l")),   -- 17
      .br (.eq (.var "ts") (.sym "TURNSTILE_NONE" 0)) 23,   -- 18
      .load "ts" (Ref.at "ts" (.var "self")),   -- 19
      .store (Ref.at "lts" (.var "l")) (.var "ts"),   -- 20
      .store (Ref.at "sobj" (.var "ts")) (.var "l"),   -- 21
      .jmp 23,   -- 22
      .store (Ref.at "tnext" (.var "self")) (.sym "THREAD_NONE" 0),   -- 23
      .load "h" (Ref.at "head" (.var "ts")),   -- 24
      .br (.eq (.var "h") (.sym "THREAD_NONE" 0)) 28,   -- 25
      .store (Ref.at "head" (.var "ts")) (.var "self"),   -- 26
      .jmp 30,   -- 27
      .load "tl" (Ref.at "tail" (.var "ts")),   -- 28
      .store (Ref.at "tnext" (.var "tl")) (.var "self"),   -- 29
      .store (Ref.at "tail" (.var "ts")) (.var "self"),   -- 30
      .load "c" (Ref.at "cnt" (.var "ts")),   -- 31
      .store (Ref.at "cnt" (.var "ts")) (.add (.var "c") (.lit 1)),   -- 32
      .prim "turnstile_count",   -- 33
      .store (Ref.at "blk" .cpu) (.var "b"),   -- 34
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 35
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 36
      .load "st2" (Ref.at "state" (.var "self")),   -- 37
      .br (.eq (.var "st2") (.lit 0)) 42,   -- 38
      .prim "pause",   -- 39
      .load "st2" (Ref.at "state" (.var "self")),   -- 40
      .jmp 38,   -- 41
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 42
      .jmp 67,   -- 43
      .load "ts" (Ref.at "lts" (.var "l")),   -- 44
      .br (.eq (.var "ts") (.sym "TURNSTILE_NONE" 0)) 49,   -- 45
      .assign "more" (.lit 0),   -- 46
      .jmp 65,   -- 47
      .jmp 49,   -- 48
      .load "t" (Ref.at "head" (.var "ts")),   -- 49
      .load "n" (Ref.at "tnext" (.var "t")),   -- 50
      .store (Ref.at "head" (.var "ts")) (.var "n"),   -- 51
      .load "c" (Ref.at "cnt" (.var "ts")),   -- 52
      .store (Ref.at "cnt" (.var "ts")) (.sub (.var "c") (.lit 1)),   -- 53
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 60,   -- 54
      .store (Ref.at "tail" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 55
      .store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0),   -- 56
      .store (Ref.at "sobj" (.var "ts")) (.sym "NULL" 0),   -- 57
      .assign "more" (.lit 0),   -- 58
      .jmp 64,   -- 59
      .load "m" (Ref.at "ts" (.var "n")),   -- 60
      .store (Ref.at "ts" (.var "t")) (.var "m"),   -- 61
      .store (Ref.at "ts" (.var "n")) (.var "ts"),   -- 62
      .assign "more" (.lit 1),   -- 63
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 64
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 65
      .prim "preempt_enable",   -- 66
      .jmp 3   -- 67
    ] := by
  decide

/-! ## Roles by pc -/

def chain (l : Nat) : Nat := l % NCHAIN + 1

/-- Holds a ticket for chain `b`: from the fetch-add to the serve. -/
def holding (c : Cpu) : Prop := (9 ≤ c.pc ∧ c.pc ≤ 36) ∨ (44 ≤ c.pc ∧ c.pc ≤ 65)
/-- `sv` was just read from `lk_owner[b]`. -/
def freshSv (c : Cpu) : Prop := c.pc = 10 ∨ c.pc = 13
/-- Inside chain `b`'s lock section. -/
def inCrit (c : Cpu) : Prop := (14 ≤ c.pc ∧ c.pc ≤ 36) ∨ (44 ≤ c.pc ∧ c.pc ≤ 65)
/-- Appended to the FIFO, chain lock still held: from the head or link
store to the serve. -/
def appended (c : Cpu) : Prop := c.pc = 27 ∨ (30 ≤ c.pc ∧ c.pc ≤ 36)
/-- Asleep: off the CPU until a waker moves the state off BLOCKED. -/
def spinning (c : Cpu) : Prop := 37 ≤ c.pc ∧ c.pc ≤ 41
/-- A waker between popping its thread and the wake CAS. -/
def popping (c : Cpu) : Prop := 52 ≤ c.pc ∧ c.pc ≤ 64
/-- On the donate path: the lock had no turnstile, this thread's is it. -/
def donating (c : Cpu) : Prop := 21 ≤ c.pc ∧ c.pc ≤ 26

/-- The FIFO successor: the link word. -/
def Nxt (g : Store) (a b : Nat) : Prop := g "tnext" a = b

theorem Nxt_functional {g : Store} {a b b' : Nat} (h1 : Nxt g a b) (h2 : Nxt g a b') : b = b' :=
  h1.symm.trans h2

/-! ## The invariant

The witness is the FIFO of each lock, `L l`, the chain from its
turnstile's head. The clean structure holds for every lock whose chain
lock nobody is mid-operation under; the CPU holding it has the
deviation described at its pc. -/

/-- The tail word is behind the chain: a head or link was just
written (block), or the last waiter was popped and the tail store is
next (wake). -/
def tailStale (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ (c.pc = 27 ∨ c.pc = 30 ∨ ((52 ≤ c.pc ∧ c.pc ≤ 55) ∧ c.l "n" = 0))
/-- The count is behind the chain by one, either way. -/
def cntLow (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ (c.pc = 27 ∨ (30 ≤ c.pc ∧ c.pc ≤ 32))
def cntHigh (c : Cpu) (l : Nat) : Prop := c.l "l" = l ∧ (52 ≤ c.pc ∧ c.pc ≤ 53)
/-- The lock names a turnstile whose FIFO is empty: a donation in
progress, or the last waiter just popped. -/
def emptyWin (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ (donating c ∨ ((52 ≤ c.pc ∧ c.pc ≤ 56) ∧ c.l "n" = 0))
/-- The head does not yet own the active turnstile: the swap after a
pop that leaves waiters. -/
def donorWin (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ (52 ≤ c.pc ∧ c.pc ≤ 62) ∧ c.l "n" ≠ 0
/-- `sobj` lags `lts`: just donated, or just deactivated. -/
def sobjWin (c : Cpu) (u : Nat) : Prop := c.l "ts" = u ∧ (c.pc = 21 ∨ c.pc = 57)
/-- Two threads own the same turnstile for one instruction: the swap. -/
def swapWin (c : Cpu) (τ τ' : Nat) : Prop :=
  c.pc = 62 ∧ ((c.l "t" = τ ∧ c.l "n" = τ') ∨ (c.l "t" = τ' ∧ c.l "n" = τ))

/-- The per-CPU clauses. The CPU's thread is `c.id + 1`. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 67
  dead : c.pc ≠ 48
  lRange : 6 ≤ c.pc → 1 ≤ c.l "l" ∧ c.l "l" ≤ NLOCKS
  /-- The chosen lock, before the shift to 1..NLOCKS. -/
  lChosen : c.pc = 5 → c.l "l" ≤ 1
  bChain : 7 ≤ c.pc → c.l "b" = chain (c.l "l")
  self : (17 ≤ c.pc ∧ c.pc ≤ 43) → c.l "self" = c.id + 1
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  /-- This CPU's thread owns a turnstile once initialised. -/
  ownLive : 3 ≤ c.pc → 1 ≤ g "ts" (c.id + 1) ∧ g "ts" (c.id + 1) ≤ NTHREADS
  /-- The thread's state: RUNNING except through the block. -/
  running : ((2 ≤ c.pc ∧ c.pc ≤ 35) ∨ 43 ≤ c.pc) → g "state" (c.id + 1) = RUNNING
  blocked36 : c.pc = 36 → g "state" (c.id + 1) = BLOCKED
  spin : spinning c → g "state" (c.id + 1) = BLOCKED ∨ g "state" (c.id + 1) = WAKING
  st2 : (c.pc = 38 ∨ c.pc = 41) → c.l "st2" ≠ BLOCKED → g "state" (c.id + 1) = WAKING
  woken : c.pc = 42 → g "state" (c.id + 1) = WAKING
  /-- The block path's view of the lock's turnstile. -/
  tsLoaded : (18 ≤ c.pc ∧ c.pc ≤ 19) → c.l "ts" = g "lts" (c.l "l")
  tsNone19 : c.pc = 19 → g "lts" (c.l "l") = 0
  tsOwn20 : c.pc = 20 → c.l "ts" = g "ts" (c.id + 1) ∧ g "lts" (c.l "l") = 0
  tsActive : (21 ≤ c.pc ∧ c.pc ≤ 36) → g "lts" (c.l "l") = c.l "ts" ∧ c.l "ts" ≠ 0
  /-- On the donate path the FIFO is empty and the turnstile is this
  thread's; on the other path it is not empty. -/
  donated : donating c → g "head" (c.l "ts") = 0 → g "ts" (c.id + 1) = c.l "ts"
  p21 : c.pc = 21 → g "sobj" (c.l "ts") = 0
  /-- pcs 21 and 22 are reached only by donating. -/
  donatePath : (21 ≤ c.pc ∧ c.pc ≤ 22) → g "head" (c.l "ts") = 0 ∧ g "ts" (c.id + 1) = c.l "ts"
  sobjSet : (22 ≤ c.pc ∧ c.pc ≤ 36) → g "sobj" (c.l "ts") = c.l "l"
  tnextSelf : (24 ≤ c.pc ∧ c.pc ≤ 36) → g "tnext" (c.id + 1) = 0
  hLoaded : ((25 ≤ c.pc ∧ c.pc ≤ 26) ∨ (28 ≤ c.pc ∧ c.pc ≤ 29)) → c.l "h" = g "head" (c.l "ts")
  hNone26 : c.pc = 26 → c.l "h" = 0
  hSome28 : (28 ≤ c.pc ∧ c.pc ≤ 29) → c.l "h" ≠ 0
  p27 : c.pc = 27 → g "head" (c.l "ts") = c.id + 1 ∧ g "tail" (c.l "ts") = 0 ∧ g "cnt" (c.l "ts") = 0
  tlLoaded : c.pc = 29 → c.l "tl" = g "tail" (c.l "ts")
  tailSelf : (31 ≤ c.pc ∧ c.pc ≤ 36) → g "tail" (c.l "ts") = c.id + 1
  cLoaded : c.pc = 32 → c.l "c" = g "cnt" (c.l "ts")
  cLoaded53 : c.pc = 53 → c.l "c" = g "cnt" (c.l "ts")
  /-- The wake path's view. -/
  wTs : c.pc = 45 → c.l "ts" = g "lts" (c.l "l")
  wNone : (46 ≤ c.pc ∧ c.pc ≤ 47) → g "lts" (c.l "l") = 0
  more47 : c.pc = 47 → c.l "more" = 0
  wActive : ((49 ≤ c.pc ∧ c.pc ≤ 56) ∨ (60 ≤ c.pc ∧ c.pc ≤ 63)) → g "lts" (c.l "l") = c.l "ts" ∧ c.l "ts" ≠ 0
  wSobj : ((49 ≤ c.pc ∧ c.pc ≤ 57) ∨ (60 ≤ c.pc ∧ c.pc ≤ 63)) → g "sobj" (c.l "ts") = c.l "l"
  tHead : (50 ≤ c.pc ∧ c.pc ≤ 51) → c.l "t" = g "head" (c.l "ts") ∧ c.l "t" ≠ 0
  nNext : c.pc = 51 → c.l "n" = g "tnext" (c.l "t")
  popped : (52 ≤ c.pc ∧ c.pc ≤ 63) → c.l "t" ≠ 0 ∧ g "head" (c.l "ts") = c.l "n" ∧ g "tnext" (c.l "t") = c.l "n"
  t64 : c.pc = 64 → c.l "t" ≠ 0
  nZero : (55 ≤ c.pc ∧ c.pc ≤ 59) → c.l "n" = 0
  nSome : (60 ≤ c.pc ∧ c.pc ≤ 63) → c.l "n" ≠ 0
  p55 : (52 ≤ c.pc ∧ c.pc ≤ 55) → c.l "n" = 0 → g "tail" (c.l "ts") = c.l "t"
  tail56 : (56 ≤ c.pc ∧ c.pc ≤ 59) → g "tail" (c.l "ts") = 0 ∧ g "cnt" (c.l "ts") = 0 ∧ g "head" (c.l "ts") = 0
  lts57 : (57 ≤ c.pc ∧ c.pc ≤ 59) → g "lts" (c.l "l") = 0
  /-- The turnstile just handed back is active for no lock. -/
  deact57 : (57 ≤ c.pc ∧ c.pc ≤ 59) → ∀ l, g "lts" l ≠ c.l "ts"
  sobj58 : (58 ≤ c.pc ∧ c.pc ≤ 59) → g "sobj" (c.l "ts") = 0
  ownT : (52 ≤ c.pc ∧ c.pc ≤ 61) → g "ts" (c.l "t") = c.l "ts"
  ownN : (60 ≤ c.pc ∧ c.pc ≤ 61) → g "ts" (c.l "n") ≠ c.l "ts"
  mLoaded : (61 ≤ c.pc ∧ c.pc ≤ 62) → c.l "m" = g "ts" (c.l "n")
  p62 : c.pc = 62 → g "ts" (c.l "t") = c.l "m" ∧ g "ts" (c.l "n") = c.l "m" ∧ ∀ τ, g "ts" τ ≠ c.l "ts"
  p63 : c.pc = 63 → g "ts" (c.l "t") = c.l "m" ∧ g "ts" (c.l "n") = c.l "ts" ∧ c.l "m" ≠ c.l "ts"
  more59 : c.pc = 59 → c.l "more" = 0
  more64 : (64 ≤ c.pc ∧ c.pc ≤ 65) → (c.l "more" = 0 ↔ g "lts" (c.l "l") = 0)
  /-- The popped thread is asleep and BLOCKED until the CAS. -/
  blockedT : popping c → g "state" (c.l "t") = BLOCKED

/-- One CPU's ticket, against its chain's two words. -/
def LockCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c → owner ≤ c.l "tk" ∧ c.l "tk" < next) ∧
  (freshSv c → c.l "sv" ≤ owner) ∧
  (inCrit c → c.l "tk" = owner)

/-- Thread `τ` is some CPU's and that CPU has reached its prologue. -/
def live (s : Sys n) (τ : Nat) : Prop := ∃ c : Fin n, c.val + 1 = τ ∧ 3 ≤ (s.cpu c).pc

/-- The FIFO witness and the structure. -/
structure ListsOK (s : Sys n) (L : Nat → List Nat) : Prop where
  chain : ∀ l, Chain (Nxt s.g) (s.g "head" (s.g "lts" l)) (L l)
  nodup : ∀ l, (L l).Nodup
  /-- A member is a thread appended or asleep on this lock. -/
  mem : ∀ l τ, τ ∈ L l → ∃ c : Fin n, c.val + 1 = τ ∧ (s.cpu c).l "l" = l ∧
          (appended (s.cpu c) ∨ spinning (s.cpu c))
  /-- A member that is asleep is BLOCKED: the pop comes before the wake. -/
  memB : ∀ l τ, τ ∈ L l → ∀ c : Fin n, c.val + 1 = τ → spinning (s.cpu c) → s.g "state" τ = BLOCKED
  /-- An appended thread is a member; a sleeper is a member or popped. -/
  appMem : ∀ c : Fin n, appended (s.cpu c) → c.val + 1 ∈ L ((s.cpu c).l "l")
  spinMem : ∀ c : Fin n, spinning (s.cpu c) → s.g "state" (c.val + 1) = BLOCKED →
              c.val + 1 ∈ L ((s.cpu c).l "l") ∨ ∃ c', popping (s.cpu c') ∧ (s.cpu c').l "t" = c.val + 1
  /-- A popped thread is a sleeper, nobody's member, and popped once. -/
  popSpin : ∀ c : Fin n, popping (s.cpu c) → ∃ c' : Fin n, c'.val + 1 = (s.cpu c).l "t" ∧ spinning (s.cpu c')
  popNot : ∀ c : Fin n, popping (s.cpu c) → ∀ l, (s.cpu c).l "t" ∉ L l
  popU : ∀ c c' : Fin n, popping (s.cpu c) → popping (s.cpu c') → (s.cpu c).l "t" = (s.cpu c').l "t" → c = c'
  tailOK : ∀ l, (∀ c, ¬ tailStale (s.cpu c) l) → s.g "tail" (s.g "lts" l) = (L l).getLast?.getD 0
  /-- Just after the link store the old tail is still on the FIFO. -/
  tail30 : ∀ c : Fin n, (s.cpu c).pc = 30 → s.g "tail" ((s.cpu c).l "ts") ≠ 0 →
             s.g "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
  cntOK : ∀ l, (∀ c, ¬ cntLow (s.cpu c) l) → (∀ c, ¬ cntHigh (s.cpu c) l) →
            s.g "cnt" (s.g "lts" l) = (L l).length
  cntLowOK : ∀ c l, cntLow (s.cpu c) l → s.g "cnt" (s.g "lts" l) + 1 = (L l).length
  cntHighOK : ∀ c l, cntHigh (s.cpu c) l → s.g "cnt" (s.g "lts" l) = (L l).length + 1
  actNE : ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ emptyWin (s.cpu c) l) → L l ≠ []
  donor : ∀ l h, (L l).head? = some h → (∀ c, ¬ donorWin (s.cpu c) l) → s.g "ts" h = s.g "lts" l
  sobjOK : ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ sobjWin (s.cpu c) (s.g "lts" l)) → s.g "sobj" (s.g "lts" l) = l
  /-- Turnstiles no lock names are empty and unmarked. -/
  inactive : ∀ u, 1 ≤ u → u ≤ NTHREADS → (∀ l, s.g "lts" l ≠ u) → (∀ c, ¬ sobjWin (s.cpu c) u) →
               s.g "head" u = 0 ∧ s.g "tail" u = 0 ∧ s.g "cnt" u = 0 ∧ s.g "sobj" u = 0
  /-- Ownership is one to one among live threads, but for the swap. -/
  ownInj : ∀ τ τ', live s τ → live s τ' → τ ≠ τ' → (∀ c, ¬ swapWin (s.cpu c) τ τ') →
             s.g "ts" τ ≠ s.g "ts" τ'
  /-- A live thread's turnstile is a live thread's by birth; so is an
  active one. -/
  ownLiveT : ∀ τ, live s τ → live s (s.g "ts" τ)
  ltsLive : ∀ l, s.g "lts" l ≠ 0 → live s (s.g "lts" l)
  ltsRange : ∀ l, s.g "lts" l ≤ NTHREADS
  ltsInj : ∀ l l', s.g "lts" l ≠ 0 → s.g "lts" l = s.g "lts" l' → l = l'
  /-- Dead indices: turnstile 0, thread 0, and threads of no CPU. -/
  dead : s.g "head" 0 = 0 ∧ s.g "tnext" 0 = 0 ∧ s.g "ts" 0 = 0 ∧ s.g "tail" 0 = 0 ∧ s.g "cnt" 0 = 0
  ownDead : ∀ τ, ¬ live s τ → s.g "ts" τ = 0
  ltsDead : ∀ l, (l = 0 ∨ NLOCKS < l) → s.g "lts" l = 0

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NTHREADS
  cpu   : ∀ c, CpuOK s.g (s.cpu c)
  lkLe  : ∀ b, s.g "lk_owner" b ≤ s.g "lk_next" b
  lkCpu : ∀ c, LockCpu (s.g "lk_owner" ((s.cpu c).l "b")) (s.g "lk_next" ((s.cpu c).l "b")) (s.cpu c)
  lkTk  : ∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
            (s.cpu c).l "b" = (s.cpu c').l "b" → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk"
  lists : ∃ L, ListsOK s L

variable {n : Nat} {s : Sys n}

/-! ## Facts about the lock and the roles -/

theorem holding_of_inCrit {c : Cpu} (h : inCrit c) : holding c := by unfold inCrit holding at *; omega

/-- Two CPUs in chain sections for the same chain are the same CPU. -/
theorem Inv.chainMutex (h : Inv s) (c c' : Fin n) (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hb : (s.cpu c).l "b" = (s.cpu c').l "b") : c = c' := by
  refine Classical.byContradiction fun hne => ?_
  have h1 := (h.lkCpu c).2.2 hc
  have h2 := (h.lkCpu c').2.2 hc'
  have := h.lkTk c c' hne (holding_of_inCrit hc) (holding_of_inCrit hc') hb
  rw [hb] at h1
  exact this (h1.trans h2.symm)

/-- Two CPUs in chain sections for the same lock are the same CPU. -/
theorem Inv.sameLock (h : Inv s) (c c' : Fin n) (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  apply h.chainMutex c c' hc hc'
  rw [(h.cpu c).bChain (by unfold inCrit at hc; omega), (h.cpu c').bChain (by unfold inCrit at hc'; omega), hl]

theorem Inv.thread_eq (h : Inv s) {c c' : Fin n} (e : c.val + 1 = (s.cpu c').id + 1) : c = c' := by
  rw [h.ids] at e; exact Fin.ext (by omega)

theorem Inv.val_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : c.val ≠ (s.cpu k).id :=
  fun e => hck (Fin.ext (by rw [h.ids k] at e; exact e))

theorem Inv.self_le (h : Inv s) (k : Fin n) : 1 ≤ (s.cpu k).id + 1 ∧ (s.cpu k).id + 1 ≤ NTHREADS := by
  have := h.ids k; have := h.small; have := k.isLt; omega

/-- A live thread is some CPU's, with its id. -/
theorem live_of (h : Inv s) (c : Fin n) (hpc : 3 ≤ (s.cpu c).pc) : live s ((s.cpu c).id + 1) :=
  ⟨c, by rw [h.ids], hpc⟩

theorem live_le {τ : Nat} (hl : live s τ) (h : Inv s) : 1 ≤ τ ∧ τ ≤ NTHREADS := by
  obtain ⟨c, e, _⟩ := hl; have := c.isLt; have := h.small; omega

/-! ## Initial state -/

theorem inv_init (hn : n ≤ NTHREADS) : Inv (init n) where
  ids := fun _ => rfl
  small := hn
  cpu := fun c => by
    constructor <;> simp [init, appended, spinning, popping, donating] <;> omega
  lkLe := fun _ => Nat.le_refl _
  lkCpu := fun c => by simp [init, LockCpu, holding, freshSv, inCrit]
  lkTk := fun c c' _ h1 => by simp [init, holding] at h1
  lists := ⟨fun _ => [], by
    refine ⟨fun l => .nil, fun l => List.nodup_nil, fun l τ h => by simp at h, fun l τ h => by simp at h,
            fun c h => by simp [init, appended] at h, fun c h => by simp [init, spinning] at h,
            fun c h => by simp [init, popping] at h, fun c h => by simp [init, popping] at h,
            fun c c' h => by simp [init, popping] at h,
            fun l _ => rfl, fun c h => by simp [init] at h, fun l _ _ => rfl, fun c l h => by simp [init, cntLow] at h,
            fun c l h => by simp [init, cntHigh] at h, fun l h => by simp [init] at h,
            fun l h e => by simp at e, fun l h => by simp [init] at h,
            fun u _ _ _ _ => by simp [init], fun τ τ' h1 => by obtain ⟨c, _, hc⟩ := h1; simp [init] at hc,
            fun τ h1 => by obtain ⟨c, _, hc⟩ := h1; simp [init] at hc, fun l h1 => by simp [init] at h1,
            fun l => by simp [init], fun l l' h => by simp [init] at h, by simp [init],
            fun τ _ => rfl, fun l _ => rfl⟩⟩

/-! ## Frame lemmas -/

/-- A CPU is working on its lock's turnstile: its `ts` names it. -/
def tsRole (c : Cpu) : Prop := (21 ≤ c.pc ∧ c.pc ≤ 36) ∨ (49 ≤ c.pc ∧ c.pc ≤ 63)

/-- CpuOK survives a change of globals that another CPU is entitled
to make. -/
theorem CpuOK.congr {g g' : Store} {c : Cpu}
    (hcur : g' "current" c.id = g "current" c.id)
    (hst : ∀ τ, g' "state" τ ≠ g "state" τ → τ ≠ c.id + 1 ∧ ¬ (popping c ∧ τ = c.l "t"))
    (hts : ∀ τ, g' "ts" τ ≠ g "ts" τ →
             (τ = c.id + 1 → spinning c ∧ 1 ≤ g' "ts" τ ∧ g' "ts" τ ≤ NTHREADS) ∧
             (popping c → τ ≠ c.l "t") ∧ ((60 ≤ c.pc ∧ c.pc ≤ 63) → τ ≠ c.l "n"))
    (hlts : ∀ l, g' "lts" l ≠ g "lts" l →
             ¬ (inCrit c ∧ c.l "l" = l) ∧ ((57 ≤ c.pc ∧ c.pc ≤ 59) → g' "lts" l ≠ c.l "ts"))
    (hws : ∀ w, (w = "sobj" ∨ w = "head" ∨ w = "tail" ∨ w = "cnt") →
             ∀ u, g' w u ≠ g w u → ¬ (tsRole c ∧ c.l "ts" = u))
    (hts2 : c.pc = 62 → ∀ τ, g' "ts" τ ≠ g "ts" τ → g' "ts" τ ≠ c.l "ts")
    (htn : ∀ τ, g' "tnext" τ ≠ g "tnext" τ →
             ((24 ≤ c.pc ∧ c.pc ≤ 36) → τ ≠ c.id + 1) ∧ ((50 ≤ c.pc ∧ c.pc ≤ 64) → τ ≠ c.l "t") ∧
             (c.pc = 30 → τ ≠ g "tail" (c.l "ts")))
    (h : CpuOK g c) : CpuOK g' c := by
  have stS : ∀ τ, τ = c.id + 1 → g' "state" τ = g "state" τ := fun τ e =>
    Classical.byContradiction fun hne => (hst τ hne).1 e
  have stT : popping c → g' "state" (c.l "t") = g "state" (c.l "t") := fun hp =>
    Classical.byContradiction fun hne => (hst _ hne).2 ⟨hp, rfl⟩
  have tsS : ¬ spinning c → g' "ts" (c.id + 1) = g "ts" (c.id + 1) := fun hns =>
    Classical.byContradiction fun hne => hns ((hts _ hne).1 rfl).1
  have tsT : popping c → g' "ts" (c.l "t") = g "ts" (c.l "t") := fun hp =>
    Classical.byContradiction fun hne => (hts _ hne).2.1 hp rfl
  have tsN : (60 ≤ c.pc ∧ c.pc ≤ 63) → g' "ts" (c.l "n") = g "ts" (c.l "n") := fun hp =>
    Classical.byContradiction fun hne => (hts _ hne).2.2 hp rfl
  have ltsL : inCrit c → g' "lts" (c.l "l") = g "lts" (c.l "l") := fun hc =>
    Classical.byContradiction fun hne => (hlts _ hne).1 ⟨hc, rfl⟩
  have wS : ∀ w, (w = "sobj" ∨ w = "head" ∨ w = "tail" ∨ w = "cnt") → tsRole c →
      g' w (c.l "ts") = g w (c.l "ts") := fun w hw hr =>
    Classical.byContradiction fun hne => hws w hw _ hne ⟨hr, rfl⟩
  have tnS : (24 ≤ c.pc ∧ c.pc ≤ 36) → g' "tnext" (c.id + 1) = g "tnext" (c.id + 1) := fun hr =>
    Classical.byContradiction fun hne => (htn _ hne).1 hr rfl
  have tnT : (50 ≤ c.pc ∧ c.pc ≤ 64) → g' "tnext" (c.l "t") = g "tnext" (c.l "t") := fun hp =>
    Classical.byContradiction fun hne => (htn _ hne).2.1 hp rfl
  have tnTl : c.pc = 30 → g' "tnext" (g "tail" (c.l "ts")) = g "tnext" (g "tail" (c.l "ts")) := fun hp =>
    Classical.byContradiction fun hne => (htn _ hne).2.2 hp rfl
  have ic : ∀ {lo hi : Nat}, lo ≤ c.pc → c.pc ≤ hi → 14 ≤ lo → hi ≤ 65 → (hi ≤ 36 ∨ 44 ≤ lo) → inCrit c :=
    fun h1 h2 h3 h4 h5 => by unfold inCrit; omega
  exact {
    pcMax := h.pcMax, dead := h.dead, lRange := h.lRange, lChosen := h.lChosen, bChain := h.bChain, self := h.self
    cur := fun hh => by rw [hcur]; exact h.cur hh
    ownLive := fun hh => by
      by_cases hsp : spinning c
      · by_cases e : g' "ts" (c.id + 1) = g "ts" (c.id + 1)
        · rw [e]; exact h.ownLive hh
        · exact ((hts _ e).1 rfl).2
      · rw [tsS hsp]; exact h.ownLive hh
    running := fun hh => by rw [stS _ rfl]; exact h.running hh
    blocked36 := fun hh => by rw [stS _ rfl]; exact h.blocked36 hh
    spin := fun hh => by rw [stS _ rfl]; exact h.spin hh
    st2 := fun hh h2 => by rw [stS _ rfl]; exact h.st2 hh h2
    woken := fun hh => by rw [stS _ rfl]; exact h.woken hh
    tsLoaded := fun hh => by rw [ltsL (by unfold inCrit; omega)]; exact h.tsLoaded hh
    tsNone19 := fun hh => by rw [ltsL (by unfold inCrit; omega)]; exact h.tsNone19 hh
    tsOwn20 := fun hh => by
      rw [ltsL (by unfold inCrit; omega), tsS (by unfold spinning; omega)]; exact h.tsOwn20 hh
    tsActive := fun hh => by rw [ltsL (by unfold inCrit; omega)]; exact h.tsActive hh
    donated := fun hh => by
      have hd := hh; unfold donating at hd
      rw [tsS (by unfold spinning; omega), wS "head" (by simp) (by unfold tsRole; omega)]; exact h.donated hh
    p21 := fun hh => by rw [wS "sobj" (by simp) (by unfold tsRole; omega)]; exact h.p21 hh
    donatePath := fun hh => by
      rw [wS "head" (by simp) (by unfold tsRole; omega), tsS (by unfold spinning; omega)]; exact h.donatePath hh
    sobjSet := fun hh => by rw [wS "sobj" (by simp) (by unfold tsRole; omega)]; exact h.sobjSet hh
    tnextSelf := fun hh => by rw [tnS hh]; exact h.tnextSelf hh
    hLoaded := fun hh => by rw [wS "head" (by simp) (by unfold tsRole; omega)]; exact h.hLoaded hh
    hNone26 := h.hNone26, hSome28 := h.hSome28
    p27 := fun hh => by
      rw [wS "head" (by simp) (by unfold tsRole; omega), wS "tail" (by simp) (by unfold tsRole; omega),
          wS "cnt" (by simp) (by unfold tsRole; omega)]; exact h.p27 hh
    tlLoaded := fun hh => by rw [wS "tail" (by simp) (by unfold tsRole; omega)]; exact h.tlLoaded hh
    tailSelf := fun hh => by rw [wS "tail" (by simp) (by unfold tsRole; omega)]; exact h.tailSelf hh
    cLoaded := fun hh => by rw [wS "cnt" (by simp) (by unfold tsRole; omega)]; exact h.cLoaded hh
    cLoaded53 := fun hh => by rw [wS "cnt" (by simp) (by unfold tsRole; omega)]; exact h.cLoaded53 hh
    wTs := fun hh => by rw [ltsL (by unfold inCrit; omega)]; exact h.wTs hh
    wNone := fun hh => by rw [ltsL (by unfold inCrit; omega)]; exact h.wNone hh
    wActive := fun hh => by rw [ltsL (by unfold inCrit; omega)]; exact h.wActive hh
    wSobj := fun hh => by rw [wS "sobj" (by simp) (by unfold tsRole; omega)]; exact h.wSobj hh
    tHead := fun hh => by rw [wS "head" (by simp) (by unfold tsRole; omega)]; exact h.tHead hh
    nNext := fun hh => by rw [tnT (by omega)]; exact h.nNext hh
    popped := fun hh => by
      rw [wS "head" (by simp) (by unfold tsRole; omega), tnT (by omega)]; exact h.popped hh
    t64 := h.t64, more47 := h.more47
    nZero := h.nZero, nSome := h.nSome
    p55 := fun hh hn => by rw [wS "tail" (by simp) (by unfold tsRole; omega)]; exact h.p55 hh hn
    tail56 := fun hh => by
      rw [wS "tail" (by simp) (by unfold tsRole; omega), wS "cnt" (by simp) (by unfold tsRole; omega),
          wS "head" (by simp) (by unfold tsRole; omega)]; exact h.tail56 hh
    lts57 := fun hh => by rw [ltsL (by unfold inCrit; omega)]; exact h.lts57 hh
    deact57 := fun hh l => by
      by_cases e : g' "lts" l = g "lts" l
      · rw [e]; exact h.deact57 hh l
      · exact (hlts l e).2 hh
    sobj58 := fun hh => by rw [wS "sobj" (by simp) (by unfold tsRole; omega)]; exact h.sobj58 hh
    ownT := fun hh => by rw [tsT (by unfold popping; omega)]; exact h.ownT hh
    ownN := fun hh => by rw [tsN (by omega)]; exact h.ownN hh
    mLoaded := fun hh => by rw [tsN (by omega)]; exact h.mLoaded hh
    p62 := fun hh => by
      rw [tsT (by unfold popping; omega), tsN (by omega)]
      refine ⟨(h.p62 hh).1, (h.p62 hh).2.1, fun τ => ?_⟩
      by_cases e : g' "ts" τ = g "ts" τ
      · rw [e]; exact (h.p62 hh).2.2 τ
      · exact hts2 hh τ e
    p63 := fun hh => by
      rw [tsT (by unfold popping; omega), tsN (by omega)]; exact h.p63 hh
    more64 := fun hh => by rw [ltsL (by unfold inCrit; omega)]; exact h.more64 hh
    more59 := h.more59
    blockedT := fun hh => by rw [stT hh]; exact h.blockedT hh
  }

/-- A CPU's lock view at a new pc with the same ticket, read and chain. -/
theorem LockCpu.congr_pc {owner next : Nat} {c c' : Cpu} (h : LockCpu owner next c)
    (htk : c'.l "tk" = c.l "tk") (hsv : c'.l "sv" = c.l "sv")
    (hh : holding c' → holding c) (hf : freshSv c' → freshSv c) (hc : inCrit c' → inCrit c) :
    LockCpu owner next c' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun x => by rw [htk]; exact h1 (hh x), fun x => by rw [hsv]; exact h2 (hf x),
         fun x => by rw [htk]; exact h3 (hc x)⟩

theorem LockCpu.next_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c) :
    LockCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

theorem LockCpu.owner_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c)
    (hne : holding c → c.l "tk" ≠ owner) : LockCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have := hC hc; have := hne (holding_of_inCrit hc); omega

theorem ids_upd (k : Fin n) (c' : Cpu) (h : ∀ c, (s.cpu c).id = c.val) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_apply, hid, h]
  · simp [upd_apply, hck, h]

/-- The other CPUs' clauses survive a change by `k` that stays within
what `CpuOK.congr` allows for each of them. -/
theorem Inv.othersOK (h : Inv s) (k : Fin n) {g' : Store}
    (hcur : ∀ i, i ≠ (s.cpu k).id → g' "current" i = s.g "current" i)
    (hst : ∀ c, c ≠ k → ∀ τ, g' "state" τ ≠ s.g "state" τ →
             τ ≠ (s.cpu c).id + 1 ∧ ¬ (popping (s.cpu c) ∧ τ = (s.cpu c).l "t"))
    (hts : ∀ c, c ≠ k → ∀ τ, g' "ts" τ ≠ s.g "ts" τ →
             (τ = (s.cpu c).id + 1 → spinning (s.cpu c) ∧ 1 ≤ g' "ts" τ ∧ g' "ts" τ ≤ NTHREADS) ∧
             (popping (s.cpu c) → τ ≠ (s.cpu c).l "t") ∧ ((60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63) → τ ≠ (s.cpu c).l "n"))
    (hlts : ∀ c, c ≠ k → ∀ l, g' "lts" l ≠ s.g "lts" l →
             ¬ (inCrit (s.cpu c) ∧ (s.cpu c).l "l" = l) ∧
             ((57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 59) → g' "lts" l ≠ (s.cpu c).l "ts"))
    (hws : ∀ c, c ≠ k → ∀ w, (w = "sobj" ∨ w = "head" ∨ w = "tail" ∨ w = "cnt") →
             ∀ u, g' w u ≠ s.g w u → ¬ (tsRole (s.cpu c) ∧ (s.cpu c).l "ts" = u))
    (hts2 : ∀ c, c ≠ k → (s.cpu c).pc = 62 → ∀ τ, g' "ts" τ ≠ s.g "ts" τ → g' "ts" τ ≠ (s.cpu c).l "ts")
    (htn : ∀ c, c ≠ k → ∀ τ, g' "tnext" τ ≠ s.g "tnext" τ →
             ((24 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 36) → τ ≠ (s.cpu c).id + 1) ∧
             ((50 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 64) → τ ≠ (s.cpu c).l "t") ∧
             ((s.cpu c).pc = 30 → τ ≠ s.g "tail" ((s.cpu c).l "ts"))) :
    ∀ c, c ≠ k → CpuOK g' (s.cpu c) := by
  intro c hck
  have hid' : (s.cpu c).id ≠ (s.cpu k).id := by
    intro heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
  exact CpuOK.congr (hcur _ hid') (hst c hck) (hts c hck) (hlts c hck) (hws c hck) (hts2 c hck) (htn c hck) (h.cpu c)

/-- The lock invariant survives a step that leaves the lock words
alone and keeps `k`'s ticket, if any. -/
theorem Inv.lockLocal (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hg : ∀ b, g' "lk_owner" b = s.g "lk_owner" b ∧ g' "lk_next" b = s.g "lk_next" b)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "b" = (s.cpu k).l "b") :
    (∀ b, g' "lk_owner" b ≤ g' "lk_next" b) ∧
    (∀ c, LockCpu (g' "lk_owner" ((upd s.cpu k c' c).l "b")) (g' "lk_next" ((upd s.cpu k c' c).l "b")) (upd s.cpu k c' c)) ∧
    (∀ c c'', c ≠ c'' → holding (upd s.cpu k c' c) → holding (upd s.cpu k c' c'') →
       (upd s.cpu k c' c).l "b" = (upd s.cpu k c' c'').l "b" →
       (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c'').l "tk") := by
  refine ⟨fun b => ?_, fun c => ?_, fun c c'' hne hc hc'' hb => ?_⟩
  · rw [(hg b).1, (hg b).2]; exact h.lkLe b
  · by_cases hck : c = k
    · subst hck; simp only [upd_same, (hg _).1, (hg _).2]; exact hlk
    · simp only [upd_ne _ _ _ _ hck, (hg _).1, (hg _).2]; exact h.lkCpu c
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc
      rw [htk]; exact h.lkTk _ c'' hne hk hc'' (hbb ▸ hb)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
      obtain ⟨hk, htk, hbb⟩ := hhold hc''
      rw [htk]; exact h.lkTk c _ hne hc hk (hbb ▸ hb)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      exact h.lkTk c c'' hne hc hc'' hb

/-- The role facts the membership clauses need of `k`'s new record. -/
structure rolesCore (c c' : Cpu) : Prop where
  app : appended c' → appended c
  spin : spinning c' → spinning c ∨ appended c
  pop : popping c' ↔ popping c
  lsame : (appended c' ∨ spinning c') → c'.l "l" = c.l "l"
  tsame : popping c' → c'.l "t" = c.l "t"

/-- `k`'s new CPU record enters no role its old one did not have, keeps
every window as it was, and keeps the locals a role reads. Leaving
`appended` or `spinning` is allowed; the facts a departure needs are
`ListsOK.keep`'s extra hypotheses. -/
structure rolesWithin (c c' : Cpu) : Prop where
  app : appended c' → appended c
  spin : spinning c' → spinning c ∨ appended c
  pop : popping c' ↔ popping c
  tailS : ∀ l, tailStale c' l ↔ tailStale c l
  cLow : ∀ l, cntLow c' l ↔ cntLow c l
  cHigh : ∀ l, cntHigh c' l ↔ cntHigh c l
  empt : ∀ l, emptyWin c' l ↔ emptyWin c l
  don : ∀ l, donorWin c' l ↔ donorWin c l
  sob : ∀ u, sobjWin c' u ↔ sobjWin c u
  swp : ∀ τ τ', swapWin c' τ τ' ↔ swapWin c τ τ'
  lsame : (appended c' ∨ spinning c') → c'.l "l" = c.l "l"
  tsame : popping c' → c'.l "t" = c.l "t"
  at30 : c'.pc = 30 → (c.pc = 30 ∨ c.pc = 27) ∧ c'.l "ts" = c.l "ts" ∧ c'.l "l" = c.l "l"
  alive : 3 ≤ c'.pc ↔ 3 ≤ c.pc

theorem rolesWithin.core {c c' : Cpu} (h : rolesWithin c c') : rolesCore c c' :=
  ⟨h.app, h.spin, h.pop, h.lsame, h.tsame⟩

theorem live_upd {k : Fin n} {c' : Cpu} (hal : 3 ≤ c'.pc ↔ 3 ≤ (s.cpu k).pc) (τ : Nat) :
    live { s with cpu := upd s.cpu k c' } τ ↔ live s τ := by
  constructor
  · rintro ⟨c, e, hc⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact ⟨c, e, hal.1 hc⟩
    · simp only [upd_ne _ _ _ _ hck] at hc; exact ⟨c, e, hc⟩
  · rintro ⟨c, e, hc⟩
    by_cases hck : c = k
    · subst hck; exact ⟨c, e, by simp only [upd_same]; exact hal.2 hc⟩
    · exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩

theorem live_upd_g {k : Fin n} {c' : Cpu} {g' : Store} (hal : 3 ≤ c'.pc ↔ 3 ≤ (s.cpu k).pc) (τ : Nat) :
    live { s with g := g', cpu := upd s.cpu k c' } τ ↔ live s τ := by
  constructor
  · rintro ⟨c, e, hc⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact ⟨c, e, hal.1 hc⟩
    · simp only [upd_ne _ _ _ _ hck] at hc; exact ⟨c, e, hc⟩
  · rintro ⟨c, e, hc⟩
    by_cases hck : c = k
    · subst hck; exact ⟨c, e, by simp only [upd_same]; exact hal.2 hc⟩
    · exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩

/-- The structure survives a step by `k` that leaves every structure
word alone, changes no state but `k`'s own, enters no role, and, if
it leaves one, leaves it cleanly: a thread that stops being appended
or asleep is on no FIFO and no waker holds it; a thread that falls
asleep is BLOCKED. -/
theorem ListsOK.keep {L : Nat → List Nat} (h : ListsOK s L) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ w, (w = "head" ∨ w = "tnext" ∨ w = "lts" ∨ w = "tail" ∨ w = "cnt" ∨ w = "sobj" ∨ w = "ts") →
            ∀ i, g' w i = s.g w i)
    (hst : ∀ τ, τ ≠ (s.cpu k).id + 1 → g' "state" τ = s.g "state" τ)
    (hspin : spinning c' → spinning (s.cpu k) → g' "state" ((s.cpu k).id + 1) = s.g "state" ((s.cpu k).id + 1))
    (hspinB : spinning c' → ¬ spinning (s.cpu k) → g' "state" ((s.cpu k).id + 1) = BLOCKED)
    (hleave : (appended (s.cpu k) ∨ spinning (s.cpu k)) → ¬ (appended c' ∨ spinning c') →
                ∀ l, k.val + 1 ∉ L l)
    (hnopop : spinning (s.cpu k) → ¬ spinning c' → ∀ c, popping (s.cpu c) → (s.cpu c).l "t" ≠ k.val + 1)
    (h27 : c'.pc = 30 → (s.cpu k).pc = 27 → g' "tail" (c'.l "ts") = 0)
    (hidk : (s.cpu k).id = k.val)
    (hr : rolesWithin (s.cpu k) c') :
    ListsOK { s with g := g', cpu := upd s.cpu k c' } L := by
  have hhead := hw "head" (by simp); have htn := hw "tnext" (by simp); have hlts := hw "lts" (by simp)
  have htail := hw "tail" (by simp); have hcnt := hw "cnt" (by simp); have hsobj := hw "sobj" (by simp)
  have hts := hw "ts" (by simp)
  have hNxt : ∀ a b, Nxt g' a b ↔ Nxt s.g a b := fun a b => by simp [Nxt, htn]
  have rApp : ∀ c, appended (upd s.cpu k c' c) → appended (s.cpu c) := fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact hr.app hc
    · simpa only [upd_ne _ _ _ _ hck] using hc
  have rSpin : ∀ c, spinning (upd s.cpu k c' c) → spinning (s.cpu c) ∨ appended (s.cpu c) := fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact hr.spin hc
    · simp only [upd_ne _ _ _ _ hck] at hc; exact Or.inl hc
  have rPop : ∀ c, popping (upd s.cpu k c' c) ↔ popping (s.cpu c) := fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hr.pop
    · simp only [upd_ne _ _ _ _ hck]
  have rL : ∀ c, (appended (upd s.cpu k c' c) ∨ spinning (upd s.cpu k c' c)) →
      (upd s.cpu k c' c).l "l" = (s.cpu c).l "l" := fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc ⊢; exact hr.lsame hc
    · simp only [upd_ne _ _ _ _ hck]
  have rT : ∀ c, popping (s.cpu c) → (upd s.cpu k c' c).l "t" = (s.cpu c).l "t" := fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hr.tsame (hr.pop.2 hc)
    · simp only [upd_ne _ _ _ _ hck]
  have rWin : ∀ (P : Cpu → Nat → Prop), (∀ l, P c' l ↔ P (s.cpu k) l) →
      ∀ l, (∀ c, ¬ P (upd s.cpu k c' c) l) ↔ (∀ c, ¬ P (s.cpu c) l) := fun P hP l => by
    constructor
    · intro hno c
      by_cases hck : c = k
      · subst hck; have := hno c; simp only [upd_same] at this; rwa [hP] at this
      · have := hno c; simpa only [upd_ne _ _ _ _ hck] using this
    · intro hno c
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; rw [hP]; exact hno c
      · simp only [upd_ne _ _ _ _ hck]; exact hno c
  have rWin1 : ∀ (P : Cpu → Nat → Prop), (∀ l, P c' l ↔ P (s.cpu k) l) →
      ∀ c l, P (upd s.cpu k c' c) l → P (s.cpu c) l := fun P hP c l hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact (hP l).1 hc
    · simpa only [upd_ne _ _ _ _ hck] using hc
  -- a member's CPU in the new state
  have hmem' : ∀ l τ, τ ∈ L l → ∃ c : Fin n, c.val + 1 = τ ∧ (upd s.cpu k c' c).l "l" = l ∧
      (appended (upd s.cpu k c' c) ∨ spinning (upd s.cpu k c' c)) := fun l τ hm => by
    obtain ⟨c, e, hl, hrole⟩ := h.mem l τ hm
    refine ⟨c, e, ?_⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same]
      by_cases hr' : appended c' ∨ spinning c'
      · exact ⟨by rw [hr.lsame hr']; exact hl, hr'⟩
      · exact absurd (e ▸ hm) (hleave hrole hr' l)
    · simp only [upd_ne _ _ _ _ hck]; exact ⟨hl, hrole⟩
  refine ⟨fun l => ?_, h.nodup, hmem', fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
          fun c hp => ?_, fun c hp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
          fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
          fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
          fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
  · show Chain (Nxt g') (g' "head" (g' "lts" l)) (L l)
    rw [hhead, hlts]; exact (h.chain l).congr_on fun a _ b => (hNxt a b).symm
  · -- memB
    show g' "state" τ = BLOCKED
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hsp
      by_cases hks : spinning (s.cpu c)
      · have hm' := h.memB l τ hm c e hks
        rw [← e] at hm' ⊢
        rw [← hidk, hspin hsp hks, hidk]; exact hm'
      · rw [← e, ← hidk]; exact hspinB hsp hks
    · simp only [upd_ne _ _ _ _ hck] at hsp
      rw [hst τ (fun e' => hck (Fin.ext (by rw [hidk] at e'; omega)))]; exact h.memB l τ hm c e hsp
  · have hc' := rApp c hc
    rw [rL c (Or.inl (by
      by_cases hck : c = k
      · subst hck; simpa only [upd_same] using hc
      · simpa only [upd_ne _ _ _ _ hck] using hc))]
    exact h.appMem c hc'
  · -- spinMem
    show c.val + 1 ∈ L ((upd s.cpu k c' c).l "l") ∨ ∃ c'', popping (upd s.cpu k c' c'') ∧ (upd s.cpu k c' c'').l "t" = c.val + 1
    rw [rL c (Or.inr hsp)]
    rcases rSpin c hsp with hsp' | happ
    · have hb' : s.g "state" (c.val + 1) = BLOCKED := by
        by_cases hck : c = k
        · subst hck
          have e := hspin (by simpa only [upd_same] using hsp) hsp'
          rw [hidk] at e; rw [← e]; exact hb
        · rw [← hst _ (fun e => hck (Fin.ext (by rw [hidk] at e; omega)))]; exact hb
      rcases h.spinMem c hsp' hb' with hm | ⟨c'', hp, ht⟩
      · exact Or.inl hm
      · exact Or.inr ⟨c'', (rPop c'').2 hp, by rw [rT c'' hp]; exact ht⟩
    · exact Or.inl (h.appMem c happ)
  · -- popSpin
    have hp' := (rPop c).1 hp
    obtain ⟨c'', e, hsp⟩ := h.popSpin c hp'
    refine ⟨c'', by rw [rT c hp']; exact e, ?_⟩
    by_cases hck : c'' = k
    · subst hck; simp only [upd_same]
      by_cases hs' : spinning c'
      · exact hs'
      · exact absurd e.symm (hnopop hsp hs' c hp')
    · simp only [upd_ne _ _ _ _ hck]; exact hsp
  · have hp' := (rPop c).1 hp; rw [rT c hp']; exact h.popNot c hp' l
  · have h1' := (rPop c).1 h1; have h2' := (rPop c'').1 h2
    rw [rT c h1', rT c'' h2'] at e; exact h.popU c c'' h1' h2' e
  · show g' "tail" (g' "lts" l) = _
    rw [htail, hlts]; exact h.tailOK l ((rWin tailStale hr.tailS l).1 hno)
  · show g' "tail" ((upd s.cpu k c' c).l "ts") ≠ 0 → g' "tail" ((upd s.cpu k c' c).l "ts") ∈ L ((upd s.cpu k c' c).l "l")
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at h30 ⊢
      obtain ⟨h1, h2, h3⟩ := hr.at30 h30
      rcases h1 with h1 | h1
      · rw [htail, h2, h3]; exact h.tail30 c h1
      · intro hne; exact absurd (h27 h30 h1) hne
    · rw [htail]; simp only [upd_ne _ _ _ _ hck] at h30 ⊢; exact h.tail30 c h30
  · show g' "cnt" (g' "lts" l) = _
    rw [hcnt, hlts]; exact h.cntOK l ((rWin cntLow hr.cLow l).1 h1) ((rWin cntHigh hr.cHigh l).1 h2)
  · show g' "cnt" (g' "lts" l) + 1 = _
    rw [hcnt, hlts]; exact h.cntLowOK c l (rWin1 cntLow hr.cLow c l hc)
  · show g' "cnt" (g' "lts" l) = _
    rw [hcnt, hlts]; exact h.cntHighOK c l (rWin1 cntHigh hr.cHigh c l hc)
  · have hne' : g' "lts" l ≠ 0 := hne
    rw [hlts] at hne'; exact h.actNE l hne' ((rWin emptyWin hr.empt l).1 hno)
  · show g' "ts" hd = g' "lts" l
    rw [hts, hlts]; exact h.donor l hd hh ((rWin donorWin hr.don l).1 hno)
  · have hne' : g' "lts" l ≠ 0 := hne
    have hno' : ∀ c, ¬ sobjWin (upd s.cpu k c' c) (g' "lts" l) := hno
    rw [hlts] at hne' hno'
    show g' "sobj" (g' "lts" l) = l
    rw [hsobj, hlts]; exact h.sobjOK l hne' ((rWin sobjWin hr.sob _).1 hno')
  · show g' "head" u = 0 ∧ g' "tail" u = 0 ∧ g' "cnt" u = 0 ∧ g' "sobj" u = 0
    rw [hhead, htail, hcnt, hsobj]
    exact h.inactive u h1 h2 (fun l => by rw [← hlts l]; exact h3 l) ((rWin sobjWin hr.sob u).1 hno)
  · show g' "ts" τ ≠ g' "ts" τ'
    rw [hts, hts]
    refine h.ownInj τ τ' ((live_upd hr.alive τ).1 l1) ((live_upd hr.alive τ').1 l2) hne fun c hsw => ?_
    apply hno c
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact (hr.swp τ τ').2 hsw
    · simp only [upd_ne _ _ _ _ hck]; exact hsw
  · show live _ (g' "ts" τ)
    rw [hts]; exact (live_upd hr.alive _).2 (h.ownLiveT τ ((live_upd hr.alive τ).1 hl))
  · have hl' : g' "lts" l ≠ 0 := hl
    show live _ (g' "lts" l)
    rw [hlts] at hl' ⊢; exact (live_upd hr.alive _).2 (h.ltsLive l hl')
  · show g' "lts" l ≤ NTHREADS; rw [hlts]; exact h.ltsRange l
  · have h1' : g' "lts" l ≠ 0 := h1
    have h2' : g' "lts" l = g' "lts" l' := h2
    rw [hlts] at h1'; rw [hlts, hlts] at h2'; exact h.ltsInj l l' h1' h2'
  · show g' "head" 0 = 0 ∧ g' "tnext" 0 = 0 ∧ g' "ts" 0 = 0 ∧ g' "tail" 0 = 0 ∧ g' "cnt" 0 = 0
    rw [hhead, htn, hts, htail, hcnt]; exact h.dead
  · show g' "ts" τ = 0; rw [hts]; exact h.ownDead τ (fun hl' => hl ((live_upd hr.alive τ).2 hl'))
  · show g' "lts" l = 0; rw [hlts]; exact h.ltsDead l hl

/-- `Inv` from its fields with the three lock facts bundled. -/
theorem Inv.mk' {s : Sys n}
    (ids : ∀ c, (s.cpu c).id = c.val) (small : n ≤ NTHREADS) (cpu : ∀ c, CpuOK s.g (s.cpu c))
    (lock : (∀ b, s.g "lk_owner" b ≤ s.g "lk_next" b) ∧
            (∀ c, LockCpu (s.g "lk_owner" ((s.cpu c).l "b")) (s.g "lk_next" ((s.cpu c).l "b")) (s.cpu c)) ∧
            (∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
               (s.cpu c).l "b" = (s.cpu c').l "b" → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk"))
    (lists : ∃ L, ListsOK s L) : Inv s :=
  ⟨ids, small, cpu, lock.1, lock.2.1, lock.2.2, lists⟩

/-- A step by `k` that changes only `k`'s own pc and locals and, at
most, `k`'s own `current` and `blk` slots, keeping its roles. -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ name i, ¬ ((name = "current" ∨ name = "blk") ∧ i = (s.cpu k).id) → g' name i = s.g name i)
    (hok : CpuOK g' c')
    (hlk : LockCpu (s.g "lk_owner" (c'.l "b")) (s.g "lk_next" (c'.l "b")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "b" = (s.cpu k).l "b")
    (hr : rolesWithin (s.cpu k) c')
    (hspinB : spinning c' → ¬ spinning (s.cpu k) → g' "state" ((s.cpu k).id + 1) = BLOCKED)
    (hleave : (appended (s.cpu k) ∨ spinning (s.cpu k)) → ¬ (appended c' ∨ spinning c') →
                ∀ L, ListsOK s L → ∀ l, k.val + 1 ∉ L l)
    (hnopop : spinning (s.cpu k) → ¬ spinning c' → ∀ c, popping (s.cpu c) → (s.cpu c).l "t" ≠ k.val + 1)
    (h27 : c'.pc = 30 → (s.cpu k).pc = 27 → g' "tail" (c'.l "ts") = 0) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hid' : ∀ c, c ≠ k → (s.cpu c).id ≠ (s.cpu k).id := by
    intro c hck heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
  have hw : ∀ w, w ≠ "current" → w ≠ "blk" → ∀ i, g' w i = s.g w i := fun w h1 h2 i =>
    hg w i (by simp [h1, h2])
  obtain ⟨L, hL⟩ := h.lists
  refine Inv.mk' (ids_upd k c' h.ids hid) h.small ?_
    (h.lockLocal k c' g' (fun b => ⟨hw _ (by simp) (by simp) b, hw _ (by simp) (by simp) b⟩) hlk hhold)
    ⟨L, hL.keep k c' g' (fun w hw' i => by rcases hw' with e | e | e | e | e | e | e <;> subst e <;> exact hw _ (by simp) (by simp) i)
       (fun τ _ => hw _ (by simp) (by simp) τ) (fun _ _ => hw _ (by simp) (by simp) _) hspinB
       (fun h1 h2 => hleave h1 h2 L hL) hnopop h27 (h.ids k) hr⟩
  intro c; by_cases hck : c = k
  · subst hck; simpa [upd_apply] using hok
  · simp only [upd_apply, hck, ite_false]
    exact CpuOK.congr (hg _ _ (by simp [hid' c hck])) (fun τ e => absurd (hw _ (by simp) (by simp) τ) e)
      (fun τ e => absurd (hw _ (by simp) (by simp) τ) e) (fun l e => absurd (hw _ (by simp) (by simp) l) e)
      (fun w hw' u e => absurd (hw w (by rcases hw' with e' | e' | e' | e' <;> simp [e']) (by rcases hw' with e' | e' | e' | e' <;> simp [e']) u) e)
      (fun _ τ e => absurd (hw _ (by simp) (by simp) τ) e)
      (fun τ e => absurd (hw _ (by simp) (by simp) τ) e) (h.cpu c)

/-! ## The step theorem: closers -/

set_option hygiene false in
macro "k_facts" : tactic =>
  `(tactic| (have hk := h.cpu k
             cases hk
             have hsmall := h.small
             have hidk := h.ids k
             have hklt := k.isLt))

set_option hygiene false in
macro "cpuok_closer " hp:ident : tactic =>
  `(tactic| (k_facts
             constructor <;> (try intro hh) <;> (try intro hh2) <;>
             simp only [$hp:ident, appended, spinning, popping, donating, chain, upd_apply,
                        Store.set_def, String.reduceEq, ↓reduceIte, ite_true, ite_false,
                        true_and, and_true, false_and, and_false, Nat.add_eq,
                        BLOCKED, RUNNING, WAKING, NTHREADS, NLOCKS, NCHAIN] at * <;>
             (try simp_all) <;> omega))

set_option hygiene false in
macro "lock_closer " hp:ident : tactic =>
  `(tactic| (have hl := h.lkCpu k
             simp only [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢
             (try simp_all) <;> omega))

set_option hygiene false in
macro "roles_closer " hp:ident : tactic =>
  `(tactic| (constructor <;>
             simp [appended, spinning, popping, donating, tailStale, cntLow, cntHigh, emptyWin, donorWin,
                   sobjWin, swapWin, $hp:ident, upd_apply] <;> omega))

set_option hygiene false in
macro "ts_close " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?hg ?hok ?hlk ?hhold ?hr ?hspinB ?hleave ?hnopop ?h27
             case hg =>
               intro name i hi
               first
               | (simp [Store.set_def] <;> omega)
               | (simp [Store.set_def]; intro e; exact absurd ⟨by simp [e], rfl⟩ hi)
               | (simp [Store.set_def]; intro e1 e2; exact absurd ⟨by simp [e1], e2⟩ hi)
             case h27 => intro h1 h2; first | omega | exact ((h.cpu k).p27 h2).2.1
             case hlk => lock_closer $hp
             case hhold => simp [holding, $hp:ident, upd_apply] <;> omega
             case hr => roles_closer $hp
             case hspinB => intro h1 h2; simp [spinning, $hp:ident, upd_apply] at h1 h2 <;> omega
             case hleave => intro h1 h2; simp [appended, spinning, $hp:ident, upd_apply] at h1 h2 <;> omega
             case hnopop => intro h1 h2; simp [spinning, $hp:ident, upd_apply] at h1 h2 <;> omega
             case hok => cpuok_closer $hp))

set_option hygiene false in
macro "ts_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, tsOf, tnextOf, ltsOf, sobjOf, headOf, tailOf, cntOf, curOf, blkOf, lkNext, lkOwner]
             ts_close $hp))

set_option hygiene false in
macro "ts_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, tsOf, tnextOf, ltsOf, sobjOf, headOf, tailOf, cntOf, curOf, blkOf, lkNext, lkOwner]
             (try simp only [BLOCKED, RUNNING, WAKING, NTHREADS, NLOCKS] at $hc:ident)
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true,
                        BLOCKED, RUNNING, WAKING, NTHREADS, NLOCKS]
             ts_close $hp))

-- The same, leaving `k`'s CpuOK (`hok`) to the caller: for the pcs where
-- the generic closer's `simp_all` does not terminate (HACKING.md).
set_option hygiene false in
macro "ts_close_man " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?hg ?_ ?hlk ?hhold ?hr ?hspinB ?hleave ?hnopop ?h27
             case hg =>
               intro name i hi
               first
               | (simp [Store.set_def] <;> omega)
               | (simp [Store.set_def]; intro e; exact absurd ⟨by simp [e], rfl⟩ hi)
               | (simp [Store.set_def]; intro e1 e2; exact absurd ⟨by simp [e1], e2⟩ hi)
             case h27 => intro h1 h2; first | omega | exact ((h.cpu k).p27 h2).2.1
             case hlk => lock_closer $hp
             case hhold => simp [holding, $hp:ident, upd_apply] <;> omega
             case hr => roles_closer $hp
             case hspinB => intro h1 h2; simp [spinning, $hp:ident, upd_apply] at h1 h2 <;> omega
             case hleave => intro h1 h2; simp [appended, spinning, $hp:ident, upd_apply] at h1 h2 <;> omega
             case hnopop => intro h1 h2; simp [spinning, $hp:ident, upd_apply] at h1 h2 <;> omega))

set_option hygiene false in
macro "ts_local_man " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, tsOf, tnextOf, ltsOf, sobjOf, headOf, tailOf, cntOf, curOf, blkOf, lkNext, lkOwner]
             ts_close_man $hp))

set_option hygiene false in
macro "ts_branch_man " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, tsOf, tnextOf, ltsOf, sobjOf, headOf, tailOf, cntOf, curOf, blkOf, lkNext, lkOwner]
             (try simp only [BLOCKED, RUNNING, WAKING, NTHREADS, NLOCKS] at $hc:ident)
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true,
                        BLOCKED, RUNNING, WAKING, NTHREADS, NLOCKS]
             ts_close_man $hp))

-- The range-vacuous clauses of a CpuOK goal, by pc arithmetic.
macro "cpuok_ranges" : tactic =>
  `(tactic| all_goals (try (intro hh; simp only [spinning, popping, donating] at hh <;> omega)))

/-! ## Helpers for the special steps -/

theorem set_ne_index {g : Store} {name name' : String} {i j v : Nat}
    (h : g.set name i v name' j ≠ g name' j) : name' = name ∧ j = i := by
  by_cases e : name' = name ∧ j = i
  · exact e
  · simp [Store.set_def, e] at h

/-- No waker holds `k`'s thread while `k` is awake. -/
theorem Inv.not_popped (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hns : ¬ spinning (s.cpu k)) : ∀ c, popping (s.cpu c) → (s.cpu c).l "t" ≠ (s.cpu k).id + 1 := by
  intro c hp e
  obtain ⟨c', e', hsp⟩ := hL.popSpin c hp
  have : c' = k := h.thread_eq (e'.trans e)
  subst this; exact hns hsp

/-- `k`'s thread is on no FIFO while `k` is neither appended nor asleep. -/
theorem Inv.not_member (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hk : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k)) : ∀ l, (s.cpu k).id + 1 ∉ L l := by
  intro l hm
  obtain ⟨c, e, _, hr⟩ := hL.mem l _ hm
  have : c = k := h.thread_eq e
  subst this; rcases hr with hr | hr
  · exact hk.1 hr
  · exact hk.2 hr

/-- Only `k` is in a chain section on `k`'s lock. -/
theorem Inv.inCrit_unique (h : Inv s) (k : Fin n) (hin : inCrit (s.cpu k)) :
    ∀ c, c ≠ k → ¬ (inCrit (s.cpu c) ∧ (s.cpu c).l "l" = (s.cpu k).l "l") :=
  fun c hck ⟨hc, hl⟩ => hck (h.sameLock c k hc hin hl)

theorem tsRole_inCrit {c : Cpu} (h : tsRole c) : inCrit c := by unfold tsRole inCrit at *; omega

/-- Only `k` works on the turnstile `k`'s lock names. -/
theorem Inv.ts_unique (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hin : inCrit (s.cpu k)) (hact : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts") (hne : (s.cpu k).l "ts" ≠ 0) :
    ∀ c, c ≠ k → ¬ (tsRole (s.cpu c) ∧ (s.cpu c).l "ts" = (s.cpu k).l "ts") := by
  intro c hck ⟨hr, hts⟩
  have hc := h.cpu c
  have hcrit := tsRole_inCrit hr
  have same : s.g "lts" ((s.cpu c).l "l") = (s.cpu k).l "ts" → False := fun e => by
    have := hL.ltsInj _ _ (by rw [e]; exact hne) (e.trans hact.symm)
    exact hck (h.sameLock c k hcrit hin this)
  unfold tsRole at hr
  by_cases h57 : 57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 59
  · exact hc.deact57 h57 _ (by rw [hact, hts])
  · by_cases hb : 21 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 36
    · exact same (by rw [← hts]; exact (hc.tsActive hb).1)
    · exact same (by rw [← hts]; exact (hc.wActive (by omega)).1)

set_option hygiene false in
macro "k_start " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             have hidk := h.ids k
             have hsmall := h.small
             have hklt := k.isLt
             step_simp $hp prog_eq with [stateOf, tsOf, tnextOf, ltsOf, sobjOf, headOf, tailOf, cntOf, curOf, blkOf, lkNext, lkOwner]
             (try (have hself0 : (s.cpu k).l "self" = (s.cpu k).id + 1 := hk.self (by omega); simp only [hself0]))))

set_option hygiene false in
macro "k_ok " hp:ident : tactic =>
  `(tactic| (simp only [upd_same]; cpuok_closer $hp))

-- The lock facts for a step that leaves the lock words alone.
set_option hygiene false in
macro "lock_same " hp:ident : tactic =>
  `(tactic| (exact h.lockLocal k _ _ (fun b => ⟨by simp [Store.set_def], by simp [Store.set_def]⟩)
               (by lock_closer $hp) (by simp [holding, $hp:ident, upd_apply]; try omega)))

-- The other CPUs' clauses when no word they could care about moved.
set_option hygiene false in
macro "others_plain" : tactic =>
  `(tactic| exact h.othersOK k (fun i hi => by simp [Store.set_def])
      (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
      (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
      (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) _ ‹_›)

-- The list structure when no structure word moved and `k` keeps its
-- roles, by `ListsOK.keep`.
set_option hygiene false in
macro "lists_same " hp:ident : tactic =>
  `(tactic| (obtain ⟨L, hL⟩ := h.lists
             refine ⟨L, hL.keep k _ _ (fun w hw i => by rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
               (fun τ hτ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
               (fun h1 h2 => by simp [spinning, $hp:ident, upd_apply] at h1 h2 <;> omega)
               (fun h1 h2 => by simp [appended, spinning, $hp:ident, upd_apply] at h1 h2 <;> omega)
               (fun h1 h2 => by simp [spinning, $hp:ident, upd_apply] at h1 h2 <;> omega)
               (fun _ h2 => by omega) (h.ids k) (by roles_closer $hp)⟩))

/-- pc 1: init publishes this CPU's thread RUNNING. -/
theorem Inv.init1 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 1) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp)
    ⟨L, hL.keep k _ _ (fun w hw i => by rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
       (fun τ hτ => by simp [Store.set_def, hτ]) (fun h1 _ => by simp [spinning, hp, upd_apply] at h1)
       (fun h1 h2 => by simp [spinning, hp, upd_apply] at h1 h2)
       (fun h1 h2 => by simp [appended, spinning, hp, upd_apply] at h1 h2)
       (fun h1 h2 => by simp [spinning, hp, upd_apply] at h1 h2) (fun _ h2 => by omega) (h.ids k) (by roles_closer hp)⟩
  intro c; by_cases hck : c = k
  · rw [hck]; k_ok hp
  · simp only [upd_ne _ _ _ _ hck]
    refine h.othersOK k (fun i hi => by simp [Store.set_def]) ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e)
      (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
      (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
    intro c hck τ e
    obtain ⟨-, hτ⟩ := set_ne_index e
    refine ⟨fun e2 => hck (h.thread_eq (by rw [← h.ids c]; exact e2.symm.trans hτ)),
            fun ⟨hp', ht⟩ => h.not_popped hL k hns c hp' (ht.symm.trans hτ)⟩

/-- A CPU reaching pc 3 makes its thread live and nothing else. -/
theorem live_init {k : Fin n} {c' : Cpu} {g' : Store} (hlt : (s.cpu k).pc < 3) (hge : 3 ≤ c'.pc) (τ : Nat) :
    live { s with g := g', cpu := upd s.cpu k c' } τ ↔ live s τ ∨ τ = k.val + 1 := by
  constructor
  · rintro ⟨c, e, hc⟩
    by_cases hck : c = k
    · subst hck; exact Or.inr e.symm
    · simp only [upd_ne _ _ _ _ hck] at hc; exact Or.inl ⟨c, e, hc⟩
  · rintro (⟨c, e, hc⟩ | e)
    · have hck : c ≠ k := fun hck => by subst hck; omega
      exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩
    · exact ⟨k, e.symm, by simp only [upd_same]; exact hge⟩

/-- pc 2: init gives this CPU's thread its own turnstile; the thread
becomes live. -/
theorem Inv.init2 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 2) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hnp : ¬ popping (s.cpu k) := by unfold popping; omega
  have hdead : ¬ live s ((s.cpu k).id + 1) := fun ⟨c, e, hc⟩ => by
    have : c = k := h.thread_eq e; subst this; omega
  have hown0 : s.g "ts" ((s.cpu k).id + 1) = 0 := hL.ownDead _ hdead
  have hnoown : ∀ τ, live s τ → s.g "ts" τ ≠ (s.cpu k).id + 1 := fun τ hτ e => hdead (e ▸ hL.ownLiveT τ hτ)
  have hnomem : ∀ l, (s.cpu k).id + 1 ∉ L l := h.not_member hL k ⟨hna, hns⟩
  have hnopop := h.not_popped hL k hns
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ l e => absurd (by simp [Store.set_def]) e) (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
        ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      · intro c hck τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        refine ⟨fun e2 => absurd (h.thread_eq (by rw [← h.ids c]; exact e2.symm.trans hτ)) hck,
                fun hp' e2 => hnopop c hp' (e2.symm.trans hτ), fun h60 e2 => ?_⟩
        rw [hτ] at e2
        obtain ⟨hp1, hp2, hp3⟩ := (h.cpu c).popped (by omega)
        have hmem : (s.cpu c).l "n" ∈ L ((s.cpu c).l "l") := by
          have hch := hL.chain ((s.cpu c).l "l")
          rw [((h.cpu c).wActive (by omega)).1, hp2] at hch
          exact hch.head_mem (by rw [← e2]; omega)
        exact hnomem _ (e2 ▸ hmem)
      · -- the swap window's turnstile is live, the new thread's was dead
        intro c hck h62 τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        have hact := ((h.cpu c).wActive (by omega)).1
        have hlive := hL.ltsLive _ (by rw [hact]; exact ((h.cpu c).wActive (by omega)).2)
        rw [hact] at hlive
        simp only [Store.set_def, hτ, true_and, ite_true]
        intro e2; exact hdead (e2 ▸ hlive)
  · have hli := live_init (s := s) (k := k) (c' := { s.cpu k with pc := 2 + 1, l := upd (s.cpu k).l "_" (s.g "ts" ((s.cpu k).id + 1)) })
      (g' := s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) (by omega) (by simp)
    refine ⟨fun l => ?_, hL.nodup, fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
            fun c hpp => ?_, fun c hpp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "head" ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l)) (L l)
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      exact (hL.chain l).congr_on fun a _ b => by simp [Nxt, Store.set_def]
    · obtain ⟨c, e, hl, hr⟩ := hL.mem l τ hm
      have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hna hr; exact hns hr
      exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl, by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp
      show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "state" τ = BLOCKED
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact hL.memB l τ hm c e hsp
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, appended] at hc
      simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hL.appMem c hc
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp ⊢
      have hb' : s.g "state" (c.val + 1) = BLOCKED := by simpa [Store.set_def] using hb
      rcases hL.spinMem c hsp hb' with hm | ⟨c'', hpp, ht⟩
      · exact Or.inl hm
      · have hck'' : c'' ≠ k := fun e => by subst e; exact hnp hpp
        exact Or.inr ⟨c'', by simp only [upd_ne _ _ _ _ hck'']; exact hpp, by simp only [upd_ne _ _ _ _ hck'']; exact ht⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      obtain ⟨c'', e, hsp⟩ := hL.popSpin c hpp
      have hck'' : c'' ≠ k := fun e' => by subst e'; exact hns hsp
      exact ⟨c'', e, by simp only [upd_ne _ _ _ _ hck'']; exact hsp⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢; exact hL.popNot c hpp l
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at h1
      have hck'' : c'' ≠ k := fun e => by subst e; simp [upd_same, popping] at h2
      simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck''] at h1 h2 e; exact hL.popU c c'' h1 h2 e
    · show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "tail" ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l) = _
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      refine hL.tailOK l fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact hL.tail30 c h30
    · show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "cnt" ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l) = _
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "cnt" ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l) + 1 = _
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "cnt" ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l) = _
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by simpa [Store.set_def] using hne
      refine hL.actNE l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [emptyWin, donating, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "ts" hd = (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l
      have hdm : hd ∈ L l := by
        cases hL' : L l with
        | nil => simp [hL'] at hh
        | cons x xs => simp [hL'] at hh; subst hh; simp [hL']
      have hne : hd ≠ (s.cpu k).id + 1 := fun e => hnomem l (e ▸ hdm)
      simp only [Store.set_def, String.reduceEq, false_and, ite_false, hne, and_false]
      refine hL.donor l hd hh fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by simpa [Store.set_def] using hne
      show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "sobj" ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l) = l
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c; simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "head" u = 0 ∧ (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "tail" u = 0 ∧ (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "cnt" u = 0 ∧ (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "sobj" u = 0
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]
      refine hL.inactive u h1 h2 (fun l => by simpa [Store.set_def] using h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "ts" τ ≠ (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "ts" τ'
      have hidk' : k.val + 1 = (s.cpu k).id + 1 := by rw [hidk]
      rcases l1 with l1 | e1 <;> rcases l2 with l2 | e2
      · have hτ : τ ≠ (s.cpu k).id + 1 := fun e => hdead (e ▸ l1)
        have hτ' : τ' ≠ (s.cpu k).id + 1 := fun e => hdead (e ▸ l2)
        simp only [Store.set_def, hτ, hτ', and_false, ite_false]
        refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · subst e2; rw [hidk'] at hne ⊢
        have hτ : τ ≠ (s.cpu k).id + 1 := hne
        simp only [Store.set_def, hτ, and_false, ite_false, true_and, ite_true]
        exact hnoown τ l1
      · subst e1; rw [hidk'] at hne ⊢
        have hτ' : τ' ≠ (s.cpu k).id + 1 := Ne.symm hne
        simp only [Store.set_def, hτ', and_false, ite_false, true_and, ite_true]
        exact Ne.symm (hnoown τ' l2)
      · exact absurd (e1.trans e2.symm) hne
    · rw [hli] at hl ⊢
      show live s ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "ts" τ) ∨ (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "ts" τ = k.val + 1
      rcases hl with hl | e
      · have hτ : τ ≠ (s.cpu k).id + 1 := fun e => hdead (e ▸ hl)
        simp only [Store.set_def, hτ, and_false, ite_false]; exact Or.inl (hL.ownLiveT τ hl)
      · subst e; rw [hidk] at *; simp [Store.set_def]
    · have hl' : s.g "lts" l ≠ 0 := by simpa [Store.set_def] using hl
      rw [hli]
      show live s ((s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l) ∨ (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l = k.val + 1
      simp only [Store.set_def, String.reduceEq, false_and, ite_false]; exact Or.inl (hL.ltsLive l hl')
    · show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l ≤ NTHREADS; simpa [Store.set_def] using hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by simpa [Store.set_def] using h1
      have h2' : s.g "lts" l = s.g "lts" l' := by simpa [Store.set_def] using h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).id + 1 := by omega
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      have hτ : τ ≠ (s.cpu k).id + 1 := fun e => hl (Or.inr (by rw [e, hidk]))
      show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "ts" τ = 0
      simp only [Store.set_def, hτ, and_false, ite_false]; exact hL.ownDead τ (fun h' => hl (Or.inl h'))
    · show (s.g.set "ts" ((s.cpu k).id + 1) ((s.cpu k).id + 1)) "lts" l = 0; simpa [Store.set_def] using hL.ltsDead l hl

/-- The lock whose chain `k` holds names at most `k`'s turnstile, and
nobody but `k` is in a window on `k`'s turnstile: the facts behind
every write `k` makes to it. -/
theorem Inv.no_sobjWin (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hin : inCrit (s.cpu k)) (hact : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts") (hne : (s.cpu k).l "ts" ≠ 0) :
    ∀ c, c ≠ k → ¬ sobjWin (s.cpu c) ((s.cpu k).l "ts") := fun c hck ⟨hts, hpc⟩ =>
  h.ts_unique hL k hin hact hne c hck ⟨by unfold tsRole; omega, hts⟩

/-- Only `k`'s thread owns `k`'s turnstile while `k` is awake and not
on a FIFO: the swap window cannot involve it. -/
theorem Inv.own_unique (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hk : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k)) (hpc : 3 ≤ (s.cpu k).pc) :
    ∀ τ, live s τ → s.g "ts" τ = s.g "ts" ((s.cpu k).id + 1) → τ = (s.cpu k).id + 1 := fun τ hτ e => by
  have hlive := live_of h k hpc
  have hnomem := h.not_member hL k hk
  have hnopop := h.not_popped hL k hk.2
  refine Classical.byContradiction fun hne => hL.ownInj τ _ hτ hlive hne (fun c hsw => ?_) e
  obtain ⟨h62, hc⟩ := hsw
  have hp : popping (s.cpu c) := by unfold popping; omega
  rcases hc with ⟨_, hn⟩ | ⟨ht, _⟩
  · have hpp := (h.cpu c).popped (by omega)
    have hch := hL.chain ((s.cpu c).l "l")
    rw [((h.cpu c).wActive (by omega)).1, hpp.2.1] at hch
    have hm := hch.head_mem (by rw [hn]; omega)
    rw [hn] at hm; exact hnomem _ hm
  · exact hnopop c hp ht

/-- A popper whose popped thread owns `k`'s turnstile is popping `k`'s
thread; impossible while `k` is awake. -/
theorem Inv.pop_not_own (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hk : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k)) (hpc : 3 ≤ (s.cpu k).pc) :
    ∀ c, popping (s.cpu c) → s.g "ts" ((s.cpu c).l "t") ≠ s.g "ts" ((s.cpu k).id + 1) := fun c hp e => by
  obtain ⟨c', e', hsp⟩ := hL.popSpin c hp
  have e'' : (s.cpu c').id + 1 = (s.cpu c).l "t" := by rw [h.ids c']; exact e'
  have := h.own_unique hL k hk hpc _ (live_of h c' (by unfold spinning at hsp; omega)) (by rw [e'']; exact e)
  exact h.not_popped hL k hk.2 c hp (by rw [← e'']; exact this)

/-- A thread that is neither appended nor asleep owns a turnstile that
is active for no lock and that no CPU is in a window on; it is empty
and unmarked. -/
theorem Inv.own_fresh (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hk : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k)) (hpc : 3 ≤ (s.cpu k).pc) (hnd : ¬ donating (s.cpu k)) :
    (∀ l, s.g "lts" l ≠ s.g "ts" ((s.cpu k).id + 1)) ∧
    (∀ c, ¬ sobjWin (s.cpu c) (s.g "ts" ((s.cpu k).id + 1))) := by
  have hlive := live_of h k hpc
  have hidk := h.ids k
  have hnomem := h.not_member hL k hk
  have hnopop := h.not_popped hL k hk.2
  have hown := h.own_unique hL k hk hpc
  have popCase : ∀ c, popping (s.cpu c) →
      s.g "ts" ((s.cpu c).l "t") = s.g "ts" ((s.cpu k).id + 1) → False := fun c hp e => h.pop_not_own hL k hk hpc c hp e
  refine ⟨fun l e => ?_, fun c ⟨hts, hpc'⟩ => ?_⟩
  · have hne0 : s.g "lts" l ≠ 0 := by rw [e]; have := (h.cpu k).ownLive hpc; omega
    by_cases hw : ∃ c, emptyWin (s.cpu c) l
    · obtain ⟨c, hl, hc⟩ := hw
      rcases hc with hd | ⟨hr, hn⟩
      · have hact := ((h.cpu c).tsActive (by unfold donating at hd; omega)).1
        have hin : inCrit (s.cpu c) := by unfold inCrit donating at *; omega
        by_cases hh0 : s.g "head" ((s.cpu c).l "ts") = 0
        · have hdn := (h.cpu c).donated hd hh0
          have : c = k := h.thread_eq (by
            rw [← h.ids c]
            exact hown _ (live_of h c (by unfold donating at hd; omega)) (by rw [hdn, ← hact, hl, e]))
          subst this; exact hnd hd
        · -- the FIFO is not empty: its head owns the lock's turnstile
          have hch := hL.chain l
          have hact' : s.g "lts" l = (s.cpu c).l "ts" := by rw [← hl]; exact hact
          rw [hact'] at hch
          obtain ⟨_, L', hL', _, _⟩ := hch.uncons hh0
          have hdw : ∀ c', ¬ donorWin (s.cpu c') l := fun c' ⟨hl', hr', _⟩ => by
            have hin' : inCrit (s.cpu c') := by unfold inCrit; omega
            have := h.sameLock c' c hin' hin (hl'.trans hl.symm)
            subst this; unfold donating at hd; omega
          have hdo := hL.donor l (s.g "head" ((s.cpu c).l "ts")) (by rw [hL']; rfl) hdw
          have hdm : s.g "head" ((s.cpu c).l "ts") ∈ L l := by rw [hL']; exact List.mem_cons_self
          have hdl : live s (s.g "head" ((s.cpu c).l "ts")) := by
            obtain ⟨c', e', _, hr'⟩ := hL.mem l _ hdm
            exact ⟨c', e', by rcases hr' with hr' | hr'; (unfold appended at hr'; omega); (unfold spinning at hr'; omega)⟩
          have := hown _ hdl (hdo.trans e)
          exact hnomem l (this ▸ hdm)
      · have hp : popping (s.cpu c) := by unfold popping; omega
        have hot := (h.cpu c).ownT (by omega)
        have hact := ((h.cpu c).wActive (by omega)).1
        exact popCase c hp (by rw [hot, ← hact, hl, e])
    · have hw' : ∀ c, ¬ emptyWin (s.cpu c) l := fun c hc => hw ⟨c, hc⟩
      have hne' := hL.actNE l hne0 hw'
      obtain ⟨hd, hhd⟩ : ∃ hd, (L l).head? = some hd := by
        cases hL' : L l with
        | nil => exact absurd hL' hne'
        | cons x xs => exact ⟨x, rfl⟩
      have hdm : hd ∈ L l := by
        cases hL' : L l with
        | nil => simp [hL'] at hhd
        | cons x xs => simp [hL'] at hhd; subst hhd; simp
      by_cases hdw : ∃ c, donorWin (s.cpu c) l
      · obtain ⟨c, hl, hr, hn⟩ := hdw
        have hp : popping (s.cpu c) := by unfold popping; omega
        have h59 : ¬ (57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 59) := fun h59 => hn ((h.cpu c).nZero (by omega))
        by_cases h62 : (s.cpu c).pc = 62
        · have hact := ((h.cpu c).wActive (by omega)).1
          exact ((h.cpu c).p62 h62).2.2 _ (by rw [← e, ← hl, hact])
        · have hot := (h.cpu c).ownT (by omega)
          have hact := ((h.cpu c).wActive (by omega)).1
          exact popCase c hp (by rw [hot, ← hact, hl, e])
      · have hdw' : ∀ c, ¬ donorWin (s.cpu c) l := fun c hc => hdw ⟨c, hc⟩
        have hdo := hL.donor l hd hhd hdw'
        have hdl : live s hd := by
          obtain ⟨c, e', _, hr⟩ := hL.mem l hd hdm
          exact ⟨c, e', by rcases hr with hr | hr; (unfold appended at hr; omega); (unfold spinning at hr; omega)⟩
        have := hown hd hdl (hdo.trans e)
        exact hnomem l (this ▸ hdm)
  · rcases hpc' with h21 | h57
    · have hdn := (h.cpu c).donatePath (by omega)
      have : c = k := h.thread_eq (by
        rw [← h.ids c]; exact hown _ (live_of h c (by omega)) (by rw [hdn.2, hts]))
      subst this; exact hnd (by unfold donating; omega)
    · have hp : popping (s.cpu c) := by unfold popping; omega
      have hot := (h.cpu c).ownT (by omega)
      exact popCase c hp (by rw [hot, hts])

/-- pc 8: taking a ticket on chain `b`. -/
theorem Inv.lockTake (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 8) : Inv (step prog s k v) := by
  k_start hp
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ ⟨?_, ?_, ?_⟩ (by lists_same hp)
  · intro c; by_cases hck : c = k
    · rw [hck]; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]; others_plain
  · intro b; simp only [Store.set_def]
    by_cases hb : b = (s.cpu k).l "b"
    · subst hb; simp; have := h.lkLe ((s.cpu k).l "b"); omega
    · simp [hb]; exact h.lkLe b
  · intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have := h.lkLe ((s.cpu c).l "b")
      simp [LockCpu, holding, freshSv, inCrit, hp, Store.set_def] <;> omega
    · simp only [upd_ne _ _ _ _ hck]
      have := h.lkCpu c
      by_cases hb : (s.cpu c).l "b" = (s.cpu k).l "b"
      · simp [Store.set_def, hb]; rw [hb] at this; exact this.next_succ
      · simp [Store.set_def, hb]; exact this
  · intro c c'' hne hc hc'' hb
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
      simp at hb ⊢
      have := ((h.lkCpu c'').1 hc'').2; rw [← hb] at this; omega
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
      simp at hb ⊢
      have := ((h.lkCpu c).1 hc).2; rw [hb] at this; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢; exact h.lkTk c c'' hne hc hc'' hb

/-- pcs 36 and 65: serving chain `b`'s next ticket. At 36 it is the
finisher's serve: the blocker is BLOCKED and on the FIFO, and falls
asleep. -/
theorem Inv.lockServe (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 65) :
    Inv (step prog s k v) := by
  have hk := h.cpu k; have hidk := h.ids k; have hsmall := h.small; have hklt := k.isLt
  have hkh : holding (s.cpu k) := by unfold holding; omega
  have hkc : (s.cpu k).l "tk" = s.g "lk_owner" ((s.cpu k).l "b") := (h.lkCpu k).2.2 (by unfold inCrit; omega)
  have hkn : (s.cpu k).l "tk" < s.g "lk_next" ((s.cpu k).l "b") := ((h.lkCpu k).1 hkh).2
  obtain ⟨L, hL⟩ := h.lists
  rcases hp with hp | hp <;>
  · step_simp hp prog_eq with [stateOf, tsOf, tnextOf, ltsOf, sobjOf, headOf, tailOf, cntOf, curOf, blkOf, lkNext, lkOwner]
    refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ ⟨?_, ?_, ?_⟩
      ⟨L, hL.keep k _ _ (fun w hw i => by rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
         (fun τ hτ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
         (fun h1 h2 => by simp [spinning, hp, upd_apply] at h1 h2; (try simp [Store.set_def]; exact hk.blocked36 hp))
         (fun h1 h2 => by simp [appended, spinning, hp, upd_apply] at h1 h2 <;> omega)
         (fun h1 h2 => by simp [spinning, hp, upd_apply] at h1 h2 <;> omega) (fun _ h2 => by omega) (h.ids k)
         (by roles_closer hp)⟩
    · intro c; by_cases hck : c = k
      · rw [hck]; k_ok hp
      · simp only [upd_ne _ _ _ _ hck]; others_plain
    · intro b; simp only [Store.set_def]
      by_cases hb : b = (s.cpu k).l "b"
      · subst hb; simp; have := h.lkLe ((s.cpu k).l "b"); omega
      · simp [hb]; exact h.lkLe b
    · intro c; by_cases hck : c = k
      · subst hck; simp only [upd_same]
        simp [LockCpu, holding, freshSv, inCrit, hp, Store.set_def]
      · simp only [upd_ne _ _ _ _ hck]
        have := h.lkCpu c
        by_cases hb : (s.cpu c).l "b" = (s.cpu k).l "b"
        · simp [Store.set_def, hb]; rw [hb] at this
          apply this.owner_succ
          intro hh heq
          exact h.lkTk c k hck hh hkh hb (heq.trans hkc.symm)
        · simp [Store.set_def, hb]; exact this
    · intro c c'' hne hc hc'' hb
      by_cases hck : c = k <;> by_cases hck' : c'' = k
      · exact absurd (hck.trans hck'.symm) hne
      · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢
        simp [holding, hp] at hc
      · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hb ⊢
        simp [holding, hp] at hc''
      · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hb ⊢; exact h.lkTk c c'' hne hc hc'' hb

/-- The head of a list, as a member. -/
theorem head_mem_of_head? {L : List Nat} {a : Nat} (h : L.head? = some a) : a ∈ L := by
  cases L with
  | nil => simp at h
  | cons x xs => simp at h; subst h; simp

/-- A member's CPU is live and is not `k` when `k` is neither appended
nor asleep. -/
theorem Inv.mem_ne (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hk : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k)) {l τ : Nat} (hm : τ ∈ L l) : τ ≠ (s.cpu k).id + 1 :=
  fun e => h.not_member hL k hk l (e ▸ hm)

/-- No link `k` could be asked to leave alone is `k`'s own thread's,
for a CPU `c ≠ k`: the popped thread, a FIFO head, or the tail at 30. -/
theorem Inv.tnext_other (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hk : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k)) (c : Fin n) (hck : c ≠ k) :
    ((24 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 36) → (s.cpu k).id + 1 ≠ (s.cpu c).id + 1) ∧
    ((50 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 64) → (s.cpu k).id + 1 ≠ (s.cpu c).l "t") ∧
    ((s.cpu c).pc = 30 → (s.cpu k).id + 1 ≠ s.g "tail" ((s.cpu c).l "ts")) := by
  refine ⟨fun _ e => hck (h.thread_eq (by rw [← h.ids k]; exact e)).symm, fun hr e => ?_, fun h30 e => ?_⟩
  · by_cases hp : popping (s.cpu c)
    · exact h.not_popped hL k hk.2 c hp e.symm
    · -- at 50 or 51 the thread is the head of c's FIFO
      have hpr : (s.cpu c).pc = 50 ∨ (s.cpu c).pc = 51 := by unfold popping at hp; omega
      have hth := (h.cpu c).tHead (by omega)
      have hch := hL.chain ((s.cpu c).l "l")
      rw [((h.cpu c).wActive (by omega)).1, ← hth.1] at hch
      exact h.mem_ne hL k hk (hch.head_mem hth.2) e.symm
  · exact h.mem_ne hL k hk (hL.tail30 c h30 (by rw [← e]; exact Nat.succ_ne_zero _)) e.symm

/-- pc 20: the blocker donates its turnstile to the lock. -/
theorem Inv.donate (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 20) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hlts0⟩ := hk.tsOwn20 hp
  have hl1 := hk.lRange (by omega)
  have hu := hk.ownLive (by omega)
  have hfresh := h.own_fresh hL k hroles (by omega) (by unfold donating; omega)
  obtain ⟨hh0, ht0, hc0, hs0⟩ := hL.inactive _ hu.1 hu.2 hfresh.1 hfresh.2
  have hLnil : L ((s.cpu k).l "l") = [] := by
    have hch := hL.chain ((s.cpu k).l "l"); rw [hlts0, hL.dead.1] at hch; exact hch.zero
  have hliveu := hL.ownLiveT _ (live_of h k (by omega))
  have hown := h.own_unique hL k hroles (by omega)
  rw [← hts] at hh0 ht0 hc0 hs0 hfresh hliveu
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear hown hfresh hliveu hLnil hL; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck l e
      obtain ⟨-, hl⟩ := set_ne_index e
      subst hl
      refine ⟨h.inCrit_unique k hin c hck, fun h57 => ?_⟩
      simp only [Store.set_def, true_and, ite_true]
      intro e2
      have hot := (h.cpu c).ownT (by omega)
      exact h.pop_not_own hL k hroles (by omega) c (by unfold popping; omega) (by rw [hot, ← e2, hts])
  · have hN : ∀ a b, Nxt (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) a b ↔ Nxt s.g a b := by
      simp [Nxt, Store.set_def]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 20 + 1 })
      (g' := s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) (by simp [hp])
    have hnk : ∀ c : Fin n, c ≠ k → upd s.cpu k { s.cpu k with pc := 20 + 1 } c = s.cpu c :=
      fun c hck => upd_ne _ _ _ _ hck
    -- the new lock word
    have hset : ∀ l, (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l =
        if l = (s.cpu k).l "l" then (s.cpu k).l "ts" else s.g "lts" l := fun l => by
      simp [Store.set_def]
    have hW : ∀ w, w ≠ "lts" → ∀ i, (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    refine ⟨fun l => ?_, hL.nodup, fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
            fun c hpp => ?_, fun c hpp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "head" ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l)) (L l)
      rw [hW "head" (by simp), hset l]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [hh0, hLnil]; exact .nil
      · simp only [hl, ite_false]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · obtain ⟨c, e, hl, hr⟩ := hL.mem l τ hm
      have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hroles.1 hr; exact hroles.2 hr
      exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl, by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp
      show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "state" τ = BLOCKED
      rw [hW "state" (by simp)]; exact hL.memB l τ hm c e hsp
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, appended] at hc
      simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hL.appMem c hc
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp ⊢
      have hb' : s.g "state" (c.val + 1) = BLOCKED := by rw [← hW "state" (by simp)]; exact hb
      rcases hL.spinMem c hsp hb' with hm | ⟨c'', hpp, ht⟩
      · exact Or.inl hm
      · have hck'' : c'' ≠ k := fun e => by subst e; unfold popping at hpp; omega
        exact Or.inr ⟨c'', by simp only [upd_ne _ _ _ _ hck'']; exact hpp, by simp only [upd_ne _ _ _ _ hck'']; exact ht⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      obtain ⟨c'', e, hsp⟩ := hL.popSpin c hpp
      have hck'' : c'' ≠ k := fun e' => by subst e'; exact hroles.2 hsp
      exact ⟨c'', e, by simp only [upd_ne _ _ _ _ hck'']; exact hsp⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢; exact hL.popNot c hpp l
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at h1
      have hck'' : c'' ≠ k := fun e => by subst e; simp [upd_same, popping] at h2
      simp only [upd_ne _ _ _ _ hck] at h1 e; simp only [upd_ne _ _ _ _ hck''] at h2 e; exact hL.popU c c'' h1 h2 e
    · show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "tail" ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l) = _
      rw [hW "tail" (by simp), hset l]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [ht0, hLnil]; rfl
      · simp only [hl, ite_false]
        refine hL.tailOK l fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "cnt" ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l) = _
      rw [hW "cnt" (by simp), hset l]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [hc0, hLnil]; rfl
      · simp only [hl, ite_false]
        refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
        · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
          exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
          exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        subst e; have := hL.cntLowOK c _ hc; rw [hLnil] at this; simp at this
      show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "cnt" ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hset l]; simp only [hl, ite_false]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc; have hin' : inCrit (s.cpu c) := by unfold inCrit; omega
        exact hck (h.sameLock c k hin' hin (hl'.trans e))
      show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "cnt" ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l) = _
      rw [hW "cnt" (by simp), hset l]; simp only [hl, ite_false]; exact hL.cntHighOK c l hc
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inl (by simp [donating])⟩) (hno k)
      · have hne0 : (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l ≠ 0 := hne
        rw [hset l] at hne0
        have hne' : s.g "lts" l ≠ 0 := by simpa [hl] using hne0
        refine hL.actNE l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [emptyWin, donating, hp] at hc
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; rw [hLnil] at hh; simp at hh
      · show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "ts" hd = (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l
        rw [hW "ts" (by simp), hset l]; simp only [hl, ite_false]
        refine hL.donor l hd hh fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exfalso; apply hno k
        simp only [upd_same]; exact ⟨by simp [Store.set_def], Or.inl rfl⟩
      · have hne0 : (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l ≠ 0 := hne
        rw [hset l] at hne0
        have hne' : s.g "lts" l ≠ 0 := by simpa [hl] using hne0
        show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "sobj" ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l) = l
        rw [hW "sobj" (by simp), hset l]; simp only [hl, ite_false]
        refine hL.sobjOK l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
        have := hno c; simp only [upd_ne _ _ _ _ hck] at this; rw [hset l] at this; simp only [hl, ite_false] at this; exact this hc
    · have hu' : u ≠ (s.cpu k).l "ts" := fun e => h3 ((s.cpu k).l "l") (by simp [Store.set_def, e])
      show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "head" u = 0 ∧ (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "tail" u = 0 ∧
        (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "cnt" u = 0 ∧ (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => ?_) (fun c hc => ?_)
      · by_cases hl : l = (s.cpu k).l "l"
        · subst hl; rw [hlts0]; omega
        · have h3' : (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l ≠ u := h3 l
          rw [hset l] at h3'; simpa [hl] using h3'
      · have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "ts" τ ≠ (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "ts" τ)
      rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      show live s ((s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l)
      rw [hset l]
      by_cases hl' : l = (s.cpu k).l "l"
      · simp only [hl', ite_true]; exact hliveu
      · simp only [hl', ite_false]
        have hl0 : (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l ≠ 0 := hl
        rw [hset l] at hl0
        have hne' : s.g "lts" l ≠ 0 := by simpa [hl'] using hl0
        exact hL.ltsLive l hne'
    · show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l ≤ NTHREADS
      rw [hset l]; by_cases hl : l = (s.cpu k).l "l"
      · simp only [hl, ite_true]; rw [hts]; exact hu.2
      · simp only [hl, ite_false]; exact hL.ltsRange l
    · have h1' : (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l ≠ 0 := h1
      have h2' : (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l = (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l' := h2
      show l = l'
      rw [hset l] at h1' h2'; rw [hset l'] at h2'
      by_cases hl : l = (s.cpu k).l "l" <;> by_cases hl' : l' = (s.cpu k).l "l"
      · rw [hl, hl']
      · simp only [hl, hl', ite_true, ite_false] at h2'; exact absurd h2'.symm (hfresh.1 l')
      · simp only [hl, hl', ite_true, ite_false] at h2'; exact absurd h2' (hfresh.1 l)
      · simp only [hl, hl', ite_false] at h1' h2'; exact hL.ltsInj l l' h1' h2'
    · simpa [Store.set_def] using hL.dead
    · rw [hli] at hl
      show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "ts" τ = 0
      rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "lts" ((s.cpu k).l "l") ((s.cpu k).l "ts")) "lts" l = 0
      rw [hset l]
      have hl' : l ≠ (s.cpu k).l "l" := fun e => by subst e; omega
      simp only [hl', ite_false]; exact hL.ltsDead l hl

/-- A thread is on at most one FIFO. -/
theorem ListsOK.mem_unique {L : Nat → List Nat} (hL : ListsOK s L) {l l' τ : Nat}
    (h1 : τ ∈ L l) (h2 : τ ∈ L l') : l = l' := by
  obtain ⟨c, e, hl, _⟩ := hL.mem l τ h1
  obtain ⟨c', e', hl', _⟩ := hL.mem l' τ h2
  have : c = c' := Fin.ext (by omega)
  subst this; rw [← hl, ← hl']

/-- In a chain, a node whose successor is 0 is the last node. -/
theorem Chain.last_of_succ_zero {R : Nat → Nat → Prop} (hf : ∀ a b b', R a b → R a b' → b = b')
    {h : Nat} {L : List Nat} (hc : Chain R h L) {a : Nat} (ha : a ∈ L) (h0 : R a 0) :
    L.getLast? = some a := by
  induction hc with
  | nil => simp at ha
  | cons hh hr hc' ih =>
    rename_i h h' L'
    rcases List.mem_cons.1 ha with e | ha'
    · subst e
      have : h' = 0 := hf _ _ _ hr h0
      subst this
      rw [hc'.zero]; rfl
    · have hne : L' ≠ [] := fun e => by simp [e] at ha'
      rw [List.getLast?_cons, ih ha']
      cases L' with
      | nil => exact absurd rfl hne
      | cons y ys => rfl

/-- The FIFO of a lock whose chain `k` holds, read with no window open
on it. -/
theorem Inv.clean_fifo (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hin : inCrit (s.cpu k)) (hk : ¬ tailStale (s.cpu k) ((s.cpu k).l "l")) (hkl : ¬ cntLow (s.cpu k) ((s.cpu k).l "l"))
    (hkh : ¬ cntHigh (s.cpu k) ((s.cpu k).l "l")) :
    s.g "tail" (s.g "lts" ((s.cpu k).l "l")) = (L ((s.cpu k).l "l")).getLast?.getD 0 ∧
    s.g "cnt" (s.g "lts" ((s.cpu k).l "l")) = (L ((s.cpu k).l "l")).length := by
  have hw : ∀ (P : Cpu → Nat → Prop), (∀ c l, P c l → inCrit c ∧ c.l "l" = l) → ¬ P (s.cpu k) ((s.cpu k).l "l") →
      ∀ c, ¬ P (s.cpu c) ((s.cpu k).l "l") := fun P hP hkP c hc => by
    by_cases hck : c = k
    · subst hck; exact hkP hc
    · exact h.inCrit_unique k hin c hck (hP _ _ hc)
  exact ⟨hL.tailOK _ (hw tailStale (fun c l ⟨hl, hr⟩ => ⟨by unfold inCrit; omega, hl⟩) hk),
         hL.cntOK _ (hw cntLow (fun c l ⟨hl, hr⟩ => ⟨by unfold inCrit; omega, hl⟩) hkl)
                    (hw cntHigh (fun c l ⟨hl, hr⟩ => ⟨by unfold inCrit; omega, hl⟩) hkh)⟩

/-- The count alone, when this CPU is in neither count window. -/
theorem Inv.clean_cnt (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hin : inCrit (s.cpu k)) (hkl : ¬ cntLow (s.cpu k) ((s.cpu k).l "l"))
    (hkh : ¬ cntHigh (s.cpu k) ((s.cpu k).l "l")) :
    s.g "cnt" (s.g "lts" ((s.cpu k).l "l")) = (L ((s.cpu k).l "l")).length := by
  have hw : ∀ (P : Cpu → Nat → Prop), (∀ c l, P c l → inCrit c ∧ c.l "l" = l) → ¬ P (s.cpu k) ((s.cpu k).l "l") →
      ∀ c, ¬ P (s.cpu c) ((s.cpu k).l "l") := fun P hP hkP c hc => by
    by_cases hck : c = k
    · subst hck; exact hkP hc
    · exact h.inCrit_unique k hin c hck (hP _ _ hc)
  exact hL.cntOK _ (hw cntLow (fun c l ⟨hl, hr⟩ => ⟨by unfold inCrit; omega, hl⟩) hkl)
                   (hw cntHigh (fun c l ⟨hl, hr⟩ => ⟨by unfold inCrit; omega, hl⟩) hkh)

/-- pc 21: the donor marks its turnstile with the lock. -/
theorem Inv.markSobj (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 21) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.tsActive (by omega)
  have htsu := h.ts_unique hL k hin hact hne0
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear htsu hL; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck w hw u e
      obtain ⟨hw', hu⟩ := set_ne_index e
      subst hu; exact htsu c hck
  · have hW : ∀ w, w ≠ "sobj" → ∀ i, (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 21 + 1 })
      (g' := s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) a b ↔ Nxt s.g a b := by
      simp [Nxt, Store.set_def]
    refine ⟨fun l => ?_, hL.nodup, fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
            fun c hpp => ?_, fun c hpp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "head" ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · obtain ⟨c, e, hl, hr⟩ := hL.mem l τ hm
      have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hroles.1 hr; exact hroles.2 hr
      exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl, by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp
      show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "state" τ = BLOCKED
      rw [hW "state" (by simp)]; exact hL.memB l τ hm c e hsp
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, appended] at hc
      simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hL.appMem c hc
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp ⊢
      have hb' : s.g "state" (c.val + 1) = BLOCKED := by rw [← hW "state" (by simp)]; exact hb
      rcases hL.spinMem c hsp hb' with hm | ⟨c'', hpp, ht⟩
      · exact Or.inl hm
      · have hck'' : c'' ≠ k := fun e => by subst e; unfold popping at hpp; omega
        exact Or.inr ⟨c'', by simp only [upd_ne _ _ _ _ hck'']; exact hpp, by simp only [upd_ne _ _ _ _ hck'']; exact ht⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      obtain ⟨c'', e, hsp⟩ := hL.popSpin c hpp
      have hck'' : c'' ≠ k := fun e' => by subst e'; exact hroles.2 hsp
      exact ⟨c'', e, by simp only [upd_ne _ _ _ _ hck'']; exact hsp⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢; exact hL.popNot c hpp l
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at h1
      have hck'' : c'' ≠ k := fun e => by subst e; simp [upd_same, popping] at h2
      simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck''] at h1 h2 e; exact hL.popU c c'' h1 h2 e
    · show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "tail" ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l) = _
      rw [hW "tail" (by simp), hW "lts" (by simp)]
      refine hL.tailOK l fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "cnt" ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "cnt" ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "cnt" ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntHighOK c l hc
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inl (by simp [donating])⟩) (hno k)
      · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
        refine hL.actNE l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "ts" hd = (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l
      rw [hW "ts" (by simp), hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "sobj" ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l) = l
      rw [hW "lts" (by simp)]
      by_cases hl : s.g "lts" l = (s.cpu k).l "ts"
      · have : l = (s.cpu k).l "l" := hL.ltsInj l _ hne' (hl.trans hact.symm)
        subst this; rw [hl]; simp [Store.set_def]
      · simp only [Store.set_def, hl, and_false, ite_false]
        refine hL.sobjOK l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        have := hno c
        simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
        exact this hc
    · have hu : u ≠ (s.cpu k).l "ts" := fun e => h3 ((s.cpu k).l "l")
        (by simp only [Store.set_def, String.reduceEq, false_and, ite_false]; rw [hact, e])
      show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "head" u = 0 ∧ (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "tail" u = 0 ∧
        (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "cnt" u = 0 ∧ (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp)]
      simp only [Store.set_def, hu, and_false, ite_false]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; exact hu hc.1.symm
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "ts" τ ≠ (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · simpa [Store.set_def] using hL.dead
    · rw [hli] at hl
      show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "sobj" ((s.cpu k).l "ts") ((s.cpu k).l "l")) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- pc 23: the blocker clears its own link before joining. -/
theorem Inv.clearLink (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 23) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hnomem := h.not_member hL k hroles
  have hother := h.tnext_other hL k hroles
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear hother hnomem hL; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) ?_ c hck
      intro c hck τ e
      obtain ⟨-, hτ⟩ := set_ne_index e
      subst hτ; exact hother c hck
  · have hW : ∀ w, w ≠ "tnext" → ∀ i, (s.g.set "tnext" ((s.cpu k).id + 1) 0) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 23 + 1 })
      (g' := s.g.set "tnext" ((s.cpu k).id + 1) 0) (by simp [hp])
    have hN : ∀ a, a ≠ (s.cpu k).id + 1 → ∀ b, Nxt (s.g.set "tnext" ((s.cpu k).id + 1) 0) a b ↔ Nxt s.g a b :=
      fun a ha b => by simp [Nxt, Store.set_def, ha]
    refine ⟨fun l => ?_, hL.nodup, fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
            fun c hpp => ?_, fun c hpp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "head" ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]
      exact (hL.chain l).congr_on fun a ha b => (hN a (fun e => hnomem l (e ▸ ha)) b).symm
    · obtain ⟨c, e, hl, hr⟩ := hL.mem l τ hm
      have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hroles.1 hr; exact hroles.2 hr
      exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl, by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp
      show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "state" τ = BLOCKED
      rw [hW "state" (by simp)]; exact hL.memB l τ hm c e hsp
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, appended] at hc
      simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hL.appMem c hc
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp ⊢
      have hb' : s.g "state" (c.val + 1) = BLOCKED := by rw [← hW "state" (by simp)]; exact hb
      rcases hL.spinMem c hsp hb' with hm | ⟨c'', hpp, ht⟩
      · exact Or.inl hm
      · have hck'' : c'' ≠ k := fun e => by subst e; unfold popping at hpp; omega
        exact Or.inr ⟨c'', by simp only [upd_ne _ _ _ _ hck'']; exact hpp, by simp only [upd_ne _ _ _ _ hck'']; exact ht⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      obtain ⟨c'', e, hsp⟩ := hL.popSpin c hpp
      have hck'' : c'' ≠ k := fun e' => by subst e'; exact hroles.2 hsp
      exact ⟨c'', e, by simp only [upd_ne _ _ _ _ hck'']; exact hsp⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢; exact hL.popNot c hpp l
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at h1
      have hck'' : c'' ≠ k := fun e => by subst e; simp [upd_same, popping] at h2
      simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck''] at h1 h2 e; exact hL.popU c c'' h1 h2 e
    · show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "tail" ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l) = _
      rw [hW "tail" (by simp), hW "lts" (by simp)]
      refine hL.tailOK l fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "tnext" ((s.cpu k).id + 1) 0) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "cnt" ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "cnt" ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "cnt" ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntHighOK c l hc
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inl (by simp [donating])⟩) (hno k)
      · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
        refine hL.actNE l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "ts" hd = (s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l
      rw [hW "ts" (by simp), hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "sobj" ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "head" u = 0 ∧ (s.g.set "tnext" ((s.cpu k).id + 1) 0) "tail" u = 0 ∧
        (s.g.set "tnext" ((s.cpu k).id + 1) 0) "cnt" u = 0 ∧ (s.g.set "tnext" ((s.cpu k).id + 1) 0) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "ts" τ ≠ (s.g.set "tnext" ((s.cpu k).id + 1) 0) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).id + 1 := by omega
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "tnext" ((s.cpu k).id + 1) 0) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- The membership clauses of `ListsOK` after a step by `k` that
changes no state but `k`'s own, enters no role and leaves roles
cleanly; the witness `L` is unchanged. -/
theorem ListsOK.roles_keep {L : Nat → List Nat} (h : ListsOK s L) (k : Fin n) (c' : Cpu) (g' : Store)
    (hst : ∀ τ, τ ≠ (s.cpu k).id + 1 → g' "state" τ = s.g "state" τ)
    (hspin : spinning c' → spinning (s.cpu k) → g' "state" ((s.cpu k).id + 1) = s.g "state" ((s.cpu k).id + 1))
    (hspinB : spinning c' → ¬ spinning (s.cpu k) → g' "state" ((s.cpu k).id + 1) = BLOCKED)
    (hleave : (appended (s.cpu k) ∨ spinning (s.cpu k)) → ¬ (appended c' ∨ spinning c') →
                ∀ l, k.val + 1 ∉ L l)
    (hnopop : spinning (s.cpu k) → ¬ spinning c' → ∀ c, popping (s.cpu c) → (s.cpu c).l "t" ≠ k.val + 1)
    (hidk : (s.cpu k).id = k.val)
    (hr : rolesCore (s.cpu k) c') :
    (∀ l τ, τ ∈ L l → ∃ c : Fin n, c.val + 1 = τ ∧ (upd s.cpu k c' c).l "l" = l ∧
          (appended (upd s.cpu k c' c) ∨ spinning (upd s.cpu k c' c))) ∧
    (∀ l τ, τ ∈ L l → ∀ c : Fin n, c.val + 1 = τ → spinning (upd s.cpu k c' c) → g' "state" τ = BLOCKED) ∧
    (∀ c : Fin n, appended (upd s.cpu k c' c) → c.val + 1 ∈ L ((upd s.cpu k c' c).l "l")) ∧
    (∀ c : Fin n, spinning (upd s.cpu k c' c) → g' "state" (c.val + 1) = BLOCKED →
        c.val + 1 ∈ L ((upd s.cpu k c' c).l "l") ∨
        ∃ c'', popping (upd s.cpu k c' c'') ∧ (upd s.cpu k c' c'').l "t" = c.val + 1) ∧
    (∀ c : Fin n, popping (upd s.cpu k c' c) → ∃ c'' : Fin n, c''.val + 1 = (upd s.cpu k c' c).l "t" ∧
        spinning (upd s.cpu k c' c'')) ∧
    (∀ c : Fin n, popping (upd s.cpu k c' c) → ∀ l, (upd s.cpu k c' c).l "t" ∉ L l) ∧
    (∀ c c'' : Fin n, popping (upd s.cpu k c' c) → popping (upd s.cpu k c' c'') →
        (upd s.cpu k c' c).l "t" = (upd s.cpu k c' c'').l "t" → c = c'') := by
  have rApp : ∀ c, appended (upd s.cpu k c' c) → appended (s.cpu c) := fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact hr.app hc
    · simpa only [upd_ne _ _ _ _ hck] using hc
  have rSpin : ∀ c, spinning (upd s.cpu k c' c) → spinning (s.cpu c) ∨ appended (s.cpu c) := fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact hr.spin hc
    · simp only [upd_ne _ _ _ _ hck] at hc; exact Or.inl hc
  have rPop : ∀ c, popping (upd s.cpu k c' c) ↔ popping (s.cpu c) := fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hr.pop
    · simp only [upd_ne _ _ _ _ hck]
  have rL : ∀ c, (appended (upd s.cpu k c' c) ∨ spinning (upd s.cpu k c' c)) →
      (upd s.cpu k c' c).l "l" = (s.cpu c).l "l" := fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc ⊢; exact hr.lsame hc
    · simp only [upd_ne _ _ _ _ hck]
  have rT : ∀ c, popping (s.cpu c) → (upd s.cpu k c' c).l "t" = (s.cpu c).l "t" := fun c hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hr.tsame (hr.pop.2 hc)
    · simp only [upd_ne _ _ _ _ hck]
  refine ⟨fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_, fun c hp => ?_,
          fun c hp l => ?_, fun c c'' h1 h2 e => ?_⟩
  · obtain ⟨c, e, hl, hrole⟩ := h.mem l τ hm
    refine ⟨c, e, ?_⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same]
      by_cases hr' : appended c' ∨ spinning c'
      · exact ⟨by rw [hr.lsame hr']; exact hl, hr'⟩
      · exact absurd (e ▸ hm) (hleave hrole hr' l)
    · simp only [upd_ne _ _ _ _ hck]; exact ⟨hl, hrole⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hsp
      by_cases hks : spinning (s.cpu c)
      · have hm' := h.memB l τ hm c e hks
        rw [← e] at hm' ⊢
        rw [← hidk, hspin hsp hks, hidk]; exact hm'
      · rw [← e, ← hidk]; exact hspinB hsp hks
    · simp only [upd_ne _ _ _ _ hck] at hsp
      rw [hst τ (fun e' => hck (Fin.ext (by rw [hidk] at e'; omega)))]; exact h.memB l τ hm c e hsp
  · have hc' := rApp c hc
    rw [rL c (Or.inl hc)]; exact h.appMem c hc'
  · rw [rL c (Or.inr hsp)]
    rcases rSpin c hsp with hsp' | happ
    · have hb' : s.g "state" (c.val + 1) = BLOCKED := by
        by_cases hck : c = k
        · subst hck
          have e := hspin (by simpa only [upd_same] using hsp) hsp'
          rw [hidk] at e; rw [← e]; exact hb
        · rw [← hst _ (fun e => hck (Fin.ext (by rw [hidk] at e; omega)))]; exact hb
      rcases h.spinMem c hsp' hb' with hm | ⟨c'', hp, ht⟩
      · exact Or.inl hm
      · exact Or.inr ⟨c'', (rPop c'').2 hp, by rw [rT c'' hp]; exact ht⟩
    · exact Or.inl (h.appMem c happ)
  · have hp' := (rPop c).1 hp
    obtain ⟨c'', e, hsp⟩ := h.popSpin c hp'
    refine ⟨c'', by rw [rT c hp']; exact e, ?_⟩
    by_cases hck : c'' = k
    · subst hck; simp only [upd_same]
      by_cases hs' : spinning c'
      · exact hs'
      · exact absurd e.symm (hnopop hsp hs' c hp')
    · simp only [upd_ne _ _ _ _ hck]; exact hsp
  · have hp' := (rPop c).1 hp; rw [rT c hp']; exact h.popNot c hp' l
  · have h1' := (rPop c).1 h1; have h2' := (rPop c'').1 h2
    rw [rT c h1', rT c'' h2'] at e; exact h.popU c c'' h1' h2' e

/-- Links another CPU may not have `k` touch, when `k` writes the link
of a member of its own lock's FIFO. -/
theorem Inv.tnext_other_mem (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hin : inCrit (s.cpu k)) {τ : Nat} (hτ : τ ∈ L ((s.cpu k).l "l")) (c : Fin n) (hck : c ≠ k) :
    ((24 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 36) → τ ≠ (s.cpu c).id + 1) ∧
    ((50 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 64) → τ ≠ (s.cpu c).l "t") ∧
    ((s.cpu c).pc = 30 → τ ≠ s.g "tail" ((s.cpu c).l "ts")) := by
  have hother : inCrit (s.cpu c) → ∀ τ', τ' ∈ L ((s.cpu c).l "l") → τ ≠ τ' := fun hc τ' hm e => by
    subst e; exact hck (h.sameLock c k hc hin (hL.mem_unique hm hτ))
  refine ⟨fun hr e => ?_, fun hr e => ?_, fun h30 e => ?_⟩
  · by_cases happ : appended (s.cpu c)
    · exact hother (by unfold inCrit; omega) _ (hL.appMem c happ) (by rw [e, h.ids c])
    · obtain ⟨c', e', hl, hr'⟩ := hL.mem _ τ hτ
      have : c' = c := h.thread_eq (e'.trans e)
      subst this
      rcases hr' with hr' | hr'
      · exact happ hr'
      · unfold spinning at hr'; omega
  · by_cases hp : popping (s.cpu c)
    · exact hL.popNot c hp _ (e ▸ hτ)
    · have hth := (h.cpu c).tHead (by unfold popping at hp; omega)
      have hch := hL.chain ((s.cpu c).l "l")
      rw [((h.cpu c).wActive (by unfold popping at hp; omega)).1, ← hth.1] at hch
      exact hother (by unfold inCrit; omega) _ (hch.head_mem hth.2) e
  · exact hother (by unfold inCrit; omega) _ (hL.tail30 c h30 (by rw [← e]; exact Chain.mem_ne_zero (hL.chain _) hτ)) e

/-- A FIFO that is not empty keeps its head under an append. -/
theorem head?_append_of_ne_nil {L : List Nat} {a : Nat} (h : L ≠ []) : (L ++ [a]).head? = L.head? := by
  cases L with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- pc 26: the first blocker becomes the FIFO's head. -/
theorem Inv.headStore (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 26) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.tsActive (by omega)
  have hh0 : s.g "head" ((s.cpu k).l "ts") = 0 := by rw [← hk.hLoaded (by omega)]; exact hk.hNone26 hp
  have hown := hk.donated (by unfold donating; omega) hh0
  have htn0 := hk.tnextSelf (by omega)
  obtain ⟨htl, hcnt⟩ := h.clean_fifo hL k hin (by simp [tailStale, hp]) (by simp [cntLow, hp]) (by simp [cntHigh, hp])
  have hLnil : L ((s.cpu k).l "l") = [] := by
    have hch := hL.chain ((s.cpu k).l "l"); rw [hact, hh0] at hch; exact hch.zero
  rw [hLnil, hact] at htl hcnt; simp at htl hcnt
  have htsu := h.ts_unique hL k hin hact hne0
  have hnomem := h.not_member hL k hroles
  have hnopop := h.not_popped hL k hroles.2
  have hself1 : (s.cpu k).id + 1 ≠ 0 := by omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp)
    ⟨fun l => if l = (s.cpu k).l "l" then [(s.cpu k).id + 1] else L l, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear htsu hnomem hnopop hL hLnil; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck w hw u e
      obtain ⟨hw', hu⟩ := set_ne_index e
      subst hu; exact htsu c hck
  · have hW : ∀ w, w ≠ "head" → ∀ i, (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hHd : ∀ u, u ≠ (s.cpu k).l "ts" → (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "head" u = s.g "head" u :=
      fun u hu => by simp [Store.set_def, hu]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 26 + 1 })
      (g' := s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) a b ↔ Nxt s.g a b := by
      simp [Nxt, Store.set_def]
    -- another lock's turnstile is not k's
    have hoth : ∀ l, l ≠ (s.cpu k).l "l" → s.g "lts" l ≠ (s.cpu k).l "ts" := fun l hl e =>
      hl (hL.ltsInj l _ (by rw [e]; exact hne0) (e.trans hact.symm))
    -- the roles of the other CPUs are untouched; k is appended now
    have hrk : ∀ c : Fin n, c ≠ k → upd s.cpu k { s.cpu k with pc := 26 + 1 } c = s.cpu c := fun c hck => upd_ne _ _ _ _ hck
    refine ⟨fun l => ?_, fun l => ?_, fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
            fun c hpp => ?_, fun c hpp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "head" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l)) _
      rw [hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [hact]; simp only [Store.set_def, true_and, ite_true]
        exact .cons hself1 (show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tnext" _ = 0 by rw [hW "tnext" (by simp)]; exact htn0) .nil
      · simp only [hl, ite_false]; rw [hHd _ (hoth l hl)]
        exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · by_cases hl : l = (s.cpu k).l "l"
      · simp [hl]
      · simp only [hl, ite_false]; exact hL.nodup l
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true, List.mem_singleton] at hm; subst hm
        exact ⟨k, by rw [hidk], by simp only [upd_same], Or.inl (by simp [upd_same, appended])⟩
      · simp only [hl, ite_false] at hm
        obtain ⟨c, e, hl', hr⟩ := hL.mem l τ hm
        have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hroles.1 hr; exact hroles.2 hr
        exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl', by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
    · by_cases hck : c = k
      · subst hck; simp [upd_same, spinning] at hsp
      · simp only [upd_ne _ _ _ _ hck] at hsp
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "state" τ = BLOCKED
        rw [hW "state" (by simp)]
        by_cases hl : l = (s.cpu k).l "l"
        · subst hl; simp only [ite_true, List.mem_singleton] at hm; subst hm
          exact absurd (h.thread_eq e) hck
        · simp only [hl, ite_false] at hm; exact hL.memB l τ hm c e hsp
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; simp [hidk]
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        have hl : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e =>
          hck (h.sameLock c k (by unfold inCrit appended at *; omega) hin e)
        simp only [hl, ite_false]; exact hL.appMem c hc
    · by_cases hck : c = k
      · subst hck; simp [upd_same, spinning] at hsp
      · simp only [upd_ne _ _ _ _ hck] at hsp ⊢
        have hb' : s.g "state" (c.val + 1) = BLOCKED := by rw [← hW "state" (by simp)]; exact hb
        rcases hL.spinMem c hsp hb' with hm | ⟨c'', hpp, ht⟩
        · by_cases hl : (s.cpu c).l "l" = (s.cpu k).l "l"
          · rw [hl, hLnil] at hm; simp at hm
          · simp only [hl, ite_false]; exact Or.inl hm
        · have hck'' : c'' ≠ k := fun e => by subst e; unfold popping at hpp; omega
          exact Or.inr ⟨c'', by simp only [upd_ne _ _ _ _ hck'']; exact hpp, by simp only [upd_ne _ _ _ _ hck'']; exact ht⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      obtain ⟨c'', e, hsp⟩ := hL.popSpin c hpp
      have hck'' : c'' ≠ k := fun e' => by subst e'; exact hroles.2 hsp
      exact ⟨c'', e, by simp only [upd_ne _ _ _ _ hck'']; exact hsp⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true, List.mem_singleton]; exact hnopop c hpp
      · simp only [hl, ite_false]; exact hL.popNot c hpp l
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at h1
      have hck'' : c'' ≠ k := fun e => by subst e; simp [upd_same, popping] at h2
      simp only [upd_ne _ _ _ _ hck] at h1 e; simp only [upd_ne _ _ _ _ hck''] at h2 e; exact hL.popU c c'' h1 h2 e
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inl rfl⟩) (hno k)
      · show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) = _
        rw [hW "tail" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]
        refine hL.tailOK l fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      have hl : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e =>
        hck (h.sameLock c k (by unfold inCrit; omega) hin e)
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" ((s.cpu c).l "ts") ∈ _
      rw [hW "tail" (by simp)]; simp only [hl, ite_false]; exact hL.tail30 c h30
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inl rfl⟩) (h1 k)
      · show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) = _
        rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]
        refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
        · have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
          exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
          exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hck : c = k
      · rw [hck] at hc; simp only [upd_same] at hc
        have hl : l = (s.cpu k).l "l" := hc.1.symm
        subst hl; simp only [ite_true, List.length_singleton]
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" ((s.cpu k).l "l")) + 1 = 1
        rw [hW "cnt" (by simp), hW "lts" (by simp), hact, hcnt]
      · simp only [upd_ne _ _ _ _ hck] at hc
        have hl : l ≠ (s.cpu k).l "l" := fun e => by
          obtain ⟨hl', hr⟩ := hc
          exact hck (h.sameLock c k (by unfold inCrit; omega) hin (hl'.trans e))
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) + 1 = _
        rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc
        exact hck (h.sameLock c k (by unfold inCrit; omega) hin (hl'.trans e))
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]; exact hL.cntHighOK c l hc
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp
      · simp only [hl, ite_false]
        have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
        refine hL.actNE l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true, List.head?_cons, Option.some.injEq] at hh; subst hh
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" _ = (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" _
        rw [hW "ts" (by simp), hW "lts" (by simp), hact]; exact hown
      · simp only [hl, ite_false] at hh
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" hd = (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l
        rw [hW "ts" (by simp), hW "lts" (by simp)]
        refine hL.donor l hd hh fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "sobj" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · have hu : u ≠ (s.cpu k).l "ts" := fun e => h3 ((s.cpu k).l "l")
        (by simp only [Store.set_def, String.reduceEq, false_and, ite_false]; rw [hact, e])
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "head" u = 0 ∧ (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" u = 0 ∧
        (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" u = 0 ∧ (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "sobj" u = 0
      rw [hHd u hu, hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" τ ≠ (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "ts" := Ne.symm hne0
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

set_option hygiene false in
macro "core_closer " hp:ident : tactic =>
  `(tactic| (constructor <;> simp [appended, spinning, popping, $hp:ident, upd_apply] <;> omega))

/-- pc 29: the blocker links itself after the tail. -/
theorem Inv.linkTail (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.tsActive (by omega)
  have htl := hk.tlLoaded hp
  have hhd : s.g "head" ((s.cpu k).l "ts") ≠ 0 := by rw [← hk.hLoaded (by omega)]; exact hk.hSome28 (by omega)
  have htn0 := hk.tnextSelf (by omega)
  obtain ⟨htail, hcnt⟩ := h.clean_fifo hL k hin (by simp [tailStale, hp]) (by simp [cntLow, hp]) (by simp [cntHigh, hp])
  rw [hact] at htail hcnt
  have hch0 := hL.chain ((s.cpu k).l "l")
  rw [hact] at hch0
  have hLne : L ((s.cpu k).l "l") ≠ [] := fun e => by
    have := hch0.head_cases; rw [e] at this; rcases this with e' | e'; exact hhd e'; simp at e'
  have hlast : (L ((s.cpu k).l "l")).getLast? = some ((s.cpu k).l "tl") := by
    rw [htl, htail]
    cases hL' : (L ((s.cpu k).l "l")).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hL') hLne
    | some a => rfl
  have htlm : (s.cpu k).l "tl" ∈ L ((s.cpu k).l "l") := mem_of_getLast? hlast
  have htl0 : (s.cpu k).l "tl" ≠ 0 := hch0.mem_ne_zero htlm
  have hnomem := h.not_member hL k hroles
  have hnopop := h.not_popped hL k hroles.2
  have hself1 : (s.cpu k).id + 1 ≠ 0 := by omega
  have hselftl : (s.cpu k).id + 1 ≠ (s.cpu k).l "tl" := fun e => hnomem _ (e ▸ htlm)
  have hother := h.tnext_other_mem hL k hin htlm
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp)
    ⟨fun l => if l = (s.cpu k).l "l" then L l ++ [(s.cpu k).id + 1] else L l, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear hother hnomem hnopop hL hch0 hlast htlm; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) ?_ c hck
      intro c hck τ e
      obtain ⟨-, hτ⟩ := set_ne_index e
      subst hτ; exact hother c hck
  · have hW : ∀ w, w ≠ "tnext" → ∀ i, (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hN : ∀ a, a ≠ (s.cpu k).l "tl" → ∀ b,
        Nxt (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) a b ↔ Nxt s.g a b :=
      fun a ha b => by simp [Nxt, Store.set_def, ha]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 29 + 1 })
      (g' := s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) (by simp [hp])
    have hoth : ∀ l, l ≠ (s.cpu k).l "l" → ∀ a, a ∈ L l → a ≠ (s.cpu k).l "tl" := fun l hl a ha e =>
      hl (hL.mem_unique ha (e ▸ htlm))
    have hcrit : ∀ c : Fin n, c ≠ k → inCrit (s.cpu c) → (s.cpu c).l "l" ≠ (s.cpu k).l "l" :=
      fun c hck hc e => hck (h.sameLock c k hc hin e)
    refine ⟨fun l => ?_, fun l => ?_, fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
            fun c hpp => ?_, fun c hpp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "head" ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l)) _
      rw [hW "head" (by simp), hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [hact]
        refine hch0.append_last (hL.nodup _) hlast (fun x hx hxa b => (hN x hxa b).symm) ?_ hself1 ?_
        · show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "tnext" ((s.cpu k).l "tl") = (s.cpu k).id + 1
          simp [Store.set_def]
        · show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "tnext" ((s.cpu k).id + 1) = 0
          simp only [Store.set_def, hselftl, true_and, ite_false]; exact htn0
      · simp only [hl, ite_false]
        exact (hL.chain l).congr_on fun a ha b => (hN a (hoth l hl a ha) b).symm
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]
        refine List.nodup_append.2 ⟨hL.nodup _, by simp, fun x hx y hy e => ?_⟩
        simp at hy; subst hy; exact hnomem _ (e ▸ hx)
      · simp only [hl, ite_false]; exact hL.nodup l
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true] at hm
        rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨c, e, hl', hr⟩ := hL.mem _ τ hm
          have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hroles.1 hr; exact hroles.2 hr
          exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl', by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
        · simp at hm; subst hm
          exact ⟨k, by rw [hidk], by simp only [upd_same], Or.inl (by simp [upd_same, appended])⟩
      · simp only [hl, ite_false] at hm
        obtain ⟨c, e, hl', hr⟩ := hL.mem l τ hm
        have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hroles.1 hr; exact hroles.2 hr
        exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl', by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
    · by_cases hck : c = k
      · subst hck; simp [upd_same, spinning] at hsp
      · simp only [upd_ne _ _ _ _ hck] at hsp
        show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "state" τ = BLOCKED
        rw [hW "state" (by simp)]
        by_cases hl : l = (s.cpu k).l "l"
        · subst hl; simp only [ite_true] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact hL.memB _ τ hm c e hsp
          · simp at hm; subst hm; exact absurd (h.thread_eq e) hck
        · simp only [hl, ite_false] at hm; exact hL.memB l τ hm c e hsp
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; simp [hidk]
      · simp only [upd_ne _ _ _ _ hck] at hc ⊢
        have hl := hcrit c hck (by unfold inCrit appended at *; omega)
        simp only [hl, ite_false]; exact hL.appMem c hc
    · by_cases hck : c = k
      · subst hck; simp [upd_same, spinning] at hsp
      · simp only [upd_ne _ _ _ _ hck] at hsp ⊢
        have hb' : s.g "state" (c.val + 1) = BLOCKED := by rw [← hW "state" (by simp)]; exact hb
        rcases hL.spinMem c hsp hb' with hm | ⟨c'', hpp, ht⟩
        · left; by_cases hl : (s.cpu c).l "l" = (s.cpu k).l "l"
          · simp only [hl, ite_true]; rw [hl] at hm; exact List.mem_append_left _ hm
          · simp only [hl, ite_false]; exact hm
        · have hck'' : c'' ≠ k := fun e => by subst e; unfold popping at hpp; omega
          exact Or.inr ⟨c'', by simp only [upd_ne _ _ _ _ hck'']; exact hpp, by simp only [upd_ne _ _ _ _ hck'']; exact ht⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      obtain ⟨c'', e, hsp⟩ := hL.popSpin c hpp
      have hck'' : c'' ≠ k := fun e' => by subst e'; exact hroles.2 hsp
      exact ⟨c'', e, by simp only [upd_ne _ _ _ _ hck'']; exact hsp⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hL.popNot c hpp _, hnopop c hpp⟩
      · simp only [hl, ite_false]; exact hL.popNot c hpp l
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at h1
      have hck'' : c'' ≠ k := fun e => by subst e; simp [upd_same, popping] at h2
      simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck''] at h1 h2 e; exact hL.popU c c'' h1 h2 e
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩) (hno k)
      · show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "tail" ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l) = _
        rw [hW "tail" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]
        refine hL.tailOK l fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hck : c = k
      · rw [hck]; simp only [upd_same, ite_true]
        show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "tail" ((s.cpu k).l "ts") ≠ 0 → _ ∈ _
        rw [hW "tail" (by simp), ← htl]; exact fun _ => List.mem_append_left _ htlm
      · simp only [upd_ne _ _ _ _ hck] at h30 ⊢
        have hl := hcrit c hck (by unfold inCrit; omega)
        show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "tail" ((s.cpu c).l "ts") ∈ _
        rw [hW "tail" (by simp)]; simp only [hl, ite_false]; exact hL.tail30 c h30
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inr (by simp)⟩) (h1 k)
      · show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "cnt" ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l) = _
        rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]
        refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
        · have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
          exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
          exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hck : c = k
      · rw [hck] at hc; simp only [upd_same] at hc
        have hl : l = (s.cpu k).l "l" := hc.1.symm
        subst hl; simp only [ite_true, List.length_append, List.length_singleton]
        show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "cnt" ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" ((s.cpu k).l "l")) + 1 = _
        rw [hW "cnt" (by simp), hW "lts" (by simp), hact, hcnt]
      · simp only [upd_ne _ _ _ _ hck] at hc
        have hl : l ≠ (s.cpu k).l "l" := fun e => by
          obtain ⟨hl', hr⟩ := hc; exact hcrit c hck (by unfold inCrit; omega) (hl'.trans e)
        show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "cnt" ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l) + 1 = _
        rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc; exact hcrit c hck (by unfold inCrit; omega) (hl'.trans e)
      show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "cnt" ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]; exact hL.cntHighOK c l hc
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp
      · simp only [hl, ite_false]
        have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
        refine hL.actNE l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true] at hh
        rw [head?_append_of_ne_nil hLne] at hh
        show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "ts" hd = (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" _
        rw [hW "ts" (by simp), hW "lts" (by simp)]
        refine hL.donor _ hd hh fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
        exact hck (h.sameLock c k (by unfold inCrit donorWin at *; omega) hin hc.1)
      · simp only [hl, ite_false] at hh
        show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "ts" hd = (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l
        rw [hW "ts" (by simp), hW "lts" (by simp)]
        refine hL.donor l hd hh fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "sobj" ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "head" u = 0 ∧ (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "tail" u = 0 ∧
        (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "cnt" u = 0 ∧ (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "ts" τ ≠ (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "tl" := Ne.symm htl0
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).id + 1)) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- The structural clauses other than the one a step touches, for a
step by `k` that keeps its roles and changes one word of its own
active turnstile or lock: the common part of the tail, count and
mark stores. Stated as what each such lemma proves by hand. -/
theorem Inv.lts_other (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hact : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts") (hne0 : (s.cpu k).l "ts" ≠ 0) :
    ∀ l, l ≠ (s.cpu k).l "l" → s.g "lts" l ≠ (s.cpu k).l "ts" := fun l hl e =>
  hl (hL.ltsInj l _ (by rw [e]; exact hne0) (e.trans hact.symm))

/-- pc 30: the tail word catches up with the FIFO. -/
theorem Inv.tailStore (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 30) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have happ : appended (s.cpu k) := by unfold appended; omega
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.tsActive (by omega)
  have htn0 := hk.tnextSelf (by omega)
  have hmem := hL.appMem k happ
  rw [← hidk] at hmem
  have hch0 := hL.chain ((s.cpu k).l "l")
  rw [hact] at hch0
  have hlast : (L ((s.cpu k).l "l")).getLast? = some ((s.cpu k).id + 1) :=
    Chain.last_of_succ_zero (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hch0 hmem htn0
  have htsu := h.ts_unique hL k hin hact hne0
  have hoth := h.lts_other hL k hact hne0
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear htsu hoth hL hch0 hlast hmem; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck w hw u e
      obtain ⟨hw', hu⟩ := set_ne_index e
      subst hu; exact htsu c hck
  · have hW : ∀ w, w ≠ "tail" → ∀ i, (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hTl : ∀ u, u ≠ (s.cpu k).l "ts" → (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" u = s.g "tail" u :=
      fun u hu => by simp [Store.set_def, hu]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 30 + 1 })
      (g' := s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) a b ↔ Nxt s.g a b := by
      simp [Nxt, Store.set_def]
    have hcrit : ∀ c : Fin n, c ≠ k → inCrit (s.cpu c) → (s.cpu c).l "l" ≠ (s.cpu k).l "l" :=
      fun c hck hc e => hck (h.sameLock c k hc hin e)
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { s.cpu k with pc := 30 + 1 }
      (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1))
      (fun τ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun h1 _ => by simp [spinning] at h1) (fun _ h2 => absurd (Or.inl (by simp [appended])) h2)
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨fun l => ?_, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "head" ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) = _
      rw [hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; rw [hact]; simp only [Store.set_def, true_and, ite_true]; rw [hlast]; rfl
      · rw [hTl _ (hoth l hl)]
        refine hL.tailOK l fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      have hts : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := fun e => htsu c hck ⟨by unfold tsRole; omega, e⟩
      rw [hTl _ hts]; exact hL.tail30 c h30
    · show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inr (by simp)⟩) (h1 k)
      · refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
        · have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
          exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
          exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      by_cases hck : c = k
      · rw [hck] at hc; simp only [upd_same] at hc
        exact hL.cntLowOK k l ⟨hc.1, by simp [hp]⟩
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      refine hL.actNE l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; unfold emptyWin donating at hc; omega
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" hd = (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l
      rw [hW "ts" (by simp), hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "sobj" ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · have hu : u ≠ (s.cpu k).l "ts" := fun e => h3 ((s.cpu k).l "l")
        (by simp only [Store.set_def, String.reduceEq, false_and, ite_false]; rw [hact, e])
      show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "head" u = 0 ∧ (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "tail" u = 0 ∧
        (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "cnt" u = 0 ∧ (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "sobj" u = 0
      rw [hW "head" (by simp), hTl u hu, hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" τ ≠ (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "ts" := Ne.symm hne0
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "tail" ((s.cpu k).l "ts") ((s.cpu k).id + 1)) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- pc 32: the count catches up with the FIFO. -/
theorem Inv.cntStore (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 32) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have happ : appended (s.cpu k) := by unfold appended; omega
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.tsActive (by omega)
  have hcl := hk.cLoaded hp
  have hlow := hL.cntLowOK k _ ⟨rfl, by simp [hp]⟩
  rw [hact] at hlow
  have htsu := h.ts_unique hL k hin hact hne0
  have hoth := h.lts_other hL k hact hne0
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear htsu hoth hL hlow; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck w hw u e
      obtain ⟨hw', hu⟩ := set_ne_index e
      subst hu; exact htsu c hck
  · have hW : ∀ w, w ≠ "cnt" → ∀ i, (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hCn : ∀ u, u ≠ (s.cpu k).l "ts" → (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "cnt" u = s.g "cnt" u :=
      fun u hu => by simp [Store.set_def, hu]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 32 + 1 })
      (g' := s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) a b ↔ Nxt s.g a b := by
      simp [Nxt, Store.set_def]
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { s.cpu k with pc := 32 + 1 }
      (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1))
      (fun τ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun h1 _ => by simp [spinning] at h1) (fun _ h2 => absurd (Or.inl (by simp [appended])) h2)
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨fun l => ?_, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "head" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "tail" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l) = _
      rw [hW "tail" (by simp), hW "lts" (by simp)]
      refine hL.tailOK l fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "cnt" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l) = _
      rw [hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; rw [hact]; simp only [Store.set_def, true_and, ite_true]; rw [hcl]; exact hlow
      · rw [hCn _ (hoth l hl)]
        refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
        · have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
          exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
          exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc; exact hck (h.sameLock c k (by unfold inCrit; omega) hin (hl'.trans e))
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "cnt" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l) + 1 = _
      rw [hW "lts" (by simp), hCn _ (hoth l hl)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc; exact hck (h.sameLock c k (by unfold inCrit; omega) hin (hl'.trans e))
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "cnt" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l) = _
      rw [hW "lts" (by simp), hCn _ (hoth l hl)]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      refine hL.actNE l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; unfold emptyWin donating at hc; omega
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "ts" hd = (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l
      rw [hW "ts" (by simp), hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "sobj" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · have hu : u ≠ (s.cpu k).l "ts" := fun e => h3 ((s.cpu k).l "l")
        (by simp only [Store.set_def, String.reduceEq, false_and, ite_false]; rw [hact, e])
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "head" u = 0 ∧ (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "tail" u = 0 ∧
        (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "cnt" u = 0 ∧ (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hCn u hu, hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "ts" τ ≠ (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "ts" := Ne.symm hne0
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" + 1)) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- pc 35: the blocker publishes BLOCKED, chain lock still held. -/
theorem Inv.publishBlocked (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 35) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp)
    ⟨L, hL.keep k _ _ (fun w hw i => by rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
       (fun τ hτ => by simp [Store.set_def, hτ]) (fun h1 _ => by simp [spinning, hp, upd_apply] at h1)
       (fun h1 h2 => by simp [spinning, hp, upd_apply] at h1 h2)
       (fun h1 h2 => by simp [appended, spinning, hp, upd_apply] at h1 h2)
       (fun h1 h2 => by simp [spinning, hp, upd_apply] at h1 h2) (fun _ h2 => by omega) (h.ids k) (by roles_closer hp)⟩
  intro c; by_cases hck : c = k
  · rw [hck]; k_ok hp
  · simp only [upd_ne _ _ _ _ hck]
    refine h.othersOK k (fun i hi => by simp [Store.set_def]) ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e)
      (fun c _ l e => absurd (by simp [Store.set_def]) e)
      (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
      (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
    intro c hck τ e
    obtain ⟨-, hτ⟩ := set_ne_index e
    refine ⟨fun e2 => hck (h.thread_eq (by rw [← h.ids c]; exact e2.symm.trans hτ)),
            fun ⟨hp', ht⟩ => h.not_popped hL k hns c hp' (ht.symm.trans hτ)⟩

/-- pc 42: the woken thread runs again. -/
theorem Inv.resume (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 42) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hns : ¬ spinning (s.cpu k) := by unfold spinning; omega
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp)
    ⟨L, hL.keep k _ _ (fun w hw i => by rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
       (fun τ hτ => by simp [Store.set_def, hτ]) (fun h1 _ => by simp [spinning, hp, upd_apply] at h1)
       (fun h1 h2 => by simp [spinning, hp, upd_apply] at h1 h2)
       (fun h1 h2 => by simp [appended, spinning, hp, upd_apply] at h1 h2)
       (fun h1 h2 => by simp [spinning, hp, upd_apply] at h1 h2) (fun _ h2 => by omega) (h.ids k) (by roles_closer hp)⟩
  intro c; by_cases hck : c = k
  · rw [hck]; k_ok hp
  · simp only [upd_ne _ _ _ _ hck]
    refine h.othersOK k (fun i hi => by simp [Store.set_def]) ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e)
      (fun c _ l e => absurd (by simp [Store.set_def]) e)
      (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
      (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
    intro c hck τ e
    obtain ⟨-, hτ⟩ := set_ne_index e
    refine ⟨fun e2 => hck (h.thread_eq (by rw [← h.ids c]; exact e2.symm.trans hτ)),
            fun ⟨hp', ht⟩ => h.not_popped hL k hns c hp' (ht.symm.trans hτ)⟩

/-- pc 38, the exit: the sleeper reads a state other than BLOCKED and
leaves the spin. It was WAKING, so it is on no FIFO and no waker holds
it. -/
theorem Inv.wakeExit (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 38)
    (hc : ¬ (s.cpu k).l "st2" = BLOCKED) : Inv (step prog s k v) := by
  have hk := h.cpu k; have hidk := h.ids k
  have hw : s.g "state" ((s.cpu k).id + 1) = WAKING := hk.st2 (Or.inl hp) hc
  step_simp hp prog_eq with [stateOf, tsOf, tnextOf, ltsOf, sobjOf, headOf, tailOf, cntOf, curOf, blkOf, lkNext, lkOwner]
  simp only [BLOCKED] at hc
  simp only [hc, beq_iff_eq, ↓reduceIte, ite_true, ite_false, decide_eq_true_eq, ne_eq, not_false_eq_true]
  refine Inv.local k _ _ h rfl ?hg ?hok ?hlk ?hhold ?hr ?hspinB ?hleave ?hnopop ?h27
  case hg => intro name i hi; rfl
  case h27 => intro _ h2; omega
  case hlk => lock_closer hp
  case hhold => simp [holding, hp, upd_apply] <;> omega
  case hr => roles_closer hp
  case hspinB => intro h1 _; simp [spinning] at h1
  case hleave =>
    intro _ _ L' hL' l hm
    have := hL'.memB l _ hm k rfl (by unfold spinning; omega)
    rw [← hidk] at this; rw [this] at hw; simp [BLOCKED, WAKING] at hw
  case hnopop =>
    intro _ _ c hp' e
    have := (h.cpu c).blockedT hp'
    rw [e, ← hidk] at this; rw [this] at hw; simp [BLOCKED, WAKING] at hw
  case hok => cpuok_closer hp

/-- pc 51: the waker pops the head. -/
theorem Inv.popHead (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 51) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.wActive (by omega)
  obtain ⟨hth, ht0⟩ := hk.tHead (by omega)
  have hnn := hk.nNext hp
  have hch0 := hL.chain ((s.cpu k).l "l")
  rw [hact, ← hth] at hch0
  obtain ⟨n', rest, hL', hR, hch'⟩ := hch0.uncons ht0
  have hn' : n' = (s.cpu k).l "n" := by rw [hnn]; exact hR.symm
  subst hn'
  obtain ⟨htail, hcnt⟩ := h.clean_fifo hL k hin (by simp [tailStale, hp]) (by simp [cntLow, hp]) (by simp [cntHigh, hp])
  rw [hact, hL'] at htail hcnt
  have hnd := hL.nodup ((s.cpu k).l "l"); rw [hL'] at hnd
  have htm : (s.cpu k).l "t" ∈ L ((s.cpu k).l "l") := by rw [hL']; exact List.mem_cons_self
  have htnr : (s.cpu k).l "t" ∉ rest := (List.nodup_cons.1 hnd).1
  have hnomem := h.not_member hL k hroles
  have hnopop := h.not_popped hL k hroles.2
  -- the popped thread's CPU is asleep and BLOCKED
  obtain ⟨ct, hct, hctl, hctr⟩ := hL.mem _ _ htm
  have hctk : ct ≠ k := fun e => by subst e; exact hnomem _ (by rw [hidk, hct]; exact htm)
  have hcts : spinning (s.cpu ct) := by
    rcases hctr with hr | hr
    · exact absurd (h.sameLock ct k (by unfold inCrit appended at *; omega) hin hctl) hctk
    · exact hr
  have hbl : s.g "state" ((s.cpu k).l "t") = BLOCKED := hL.memB _ _ htm ct hct hcts
  -- the popped thread owns the turnstile
  have hown : s.g "ts" ((s.cpu k).l "t") = (s.cpu k).l "ts" := by
    rw [← hact]
    refine hL.donor _ _ (by rw [hL']; rfl) fun c hc => ?_
    by_cases hck : c = k
    · subst hck; simp [donorWin, hp] at hc
    · exact hck (h.sameLock c k (by unfold inCrit donorWin at *; omega) hin hc.1)
  have hn0 : (s.cpu k).l "n" = 0 → rest = [] := fun e => by rw [e] at hch'; exact hch'.zero
  have htl0 : (s.cpu k).l "n" = 0 → s.g "tail" ((s.cpu k).l "ts") = (s.cpu k).l "t" := fun e => by
    rw [htail, hn0 e]; rfl
  have htsu := h.ts_unique hL k hin hact hne0
  have hoth := h.lts_other hL k hact hne0
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp)
    ⟨fun l => if l = (s.cpu k).l "l" then rest else L l, ?_⟩
  · intro c; by_cases hck : c = k
    · -- the pc-51 facts make `simp_all` loop; discharge the clauses by hand
      rw [hck]; simp only [upd_same]
      constructor
      all_goals (try (intro hh; simp only [spinning, popping, donating] at hh <;> omega))
      case pcMax => show 51 + 1 ≤ 67; omega
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
      case ownLive => intro _; simpa [Store.set_def] using hk.ownLive (by omega)
      case running => intro _; simpa [Store.set_def] using hk.running (Or.inr (by omega))
      case wActive => intro _; simpa [Store.set_def] using hk.wActive (Or.inl (by omega))
      case wSobj => intro _; simpa [Store.set_def] using hk.wSobj (Or.inl (by omega))
      case popped => intro _; exact ⟨ht0, by simp [Store.set_def], by simp [Store.set_def]; exact hnn.symm⟩
      case p55 => intro _ hn; simpa [Store.set_def] using htl0 hn
      case ownT => intro _; simpa [Store.set_def] using hown
      case blockedT => intro _; simpa [Store.set_def] using hbl
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck w hw u e
      obtain ⟨hw', hu⟩ := set_ne_index e
      subst hu; exact htsu c hck
  · have hW : ∀ w, w ≠ "head" → ∀ i, (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hHd : ∀ u, u ≠ (s.cpu k).l "ts" → (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "head" u = s.g "head" u :=
      fun u hu => by simp [Store.set_def, hu]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 51 + 1 })
      (g' := s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) a b ↔ Nxt s.g a b := by
      simp [Nxt, Store.set_def]
    have hcrit : ∀ c : Fin n, c ≠ k → inCrit (s.cpu c) → (s.cpu c).l "l" ≠ (s.cpu k).l "l" :=
      fun c hck hc e => hck (h.sameLock c k hc hin e)
    have hsub : ∀ τ, τ ∈ rest → τ ∈ L ((s.cpu k).l "l") := fun τ hτ => by rw [hL']; exact List.mem_cons_of_mem _ hτ
    refine ⟨fun l => ?_, fun l => ?_, fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
            fun c hpp => ?_, fun c hpp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "head" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l)) _
      rw [hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [hact]; simp only [Store.set_def, true_and, ite_true]
        exact hch'.congr_on fun a _ b => (hN a b).symm
      · simp only [hl, ite_false]; rw [hHd _ (hoth l hl)]
        exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · by_cases hl : l = (s.cpu k).l "l"
      · simp only [hl, ite_true]; exact (List.nodup_cons.1 hnd).2
      · simp only [hl, ite_false]; exact hL.nodup l
    · have hm' : τ ∈ L l := by
        by_cases hl : l = (s.cpu k).l "l"
        · subst hl; simp only [ite_true] at hm; exact hsub τ hm
        · simpa only [hl, ite_false] using hm
      obtain ⟨c, e, hl', hr⟩ := hL.mem l τ hm'
      have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hroles.1 hr; exact hroles.2 hr
      exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl', by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp
      have hm' : τ ∈ L l := by
        by_cases hl : l = (s.cpu k).l "l"
        · subst hl; simp only [ite_true] at hm; exact hsub τ hm
        · simpa only [hl, ite_false] using hm
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "state" τ = BLOCKED
      rw [hW "state" (by simp)]; exact hL.memB l τ hm' c e hsp
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, appended] at hc
      simp only [upd_ne _ _ _ _ hck] at hc ⊢
      have hl := hcrit c hck (by unfold inCrit appended at *; omega)
      simp only [hl, ite_false]; exact hL.appMem c hc
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp ⊢
      have hb' : s.g "state" (c.val + 1) = BLOCKED := by rw [← hW "state" (by simp)]; exact hb
      rcases hL.spinMem c hsp hb' with hm | ⟨c'', hpp, ht⟩
      · by_cases hl : (s.cpu c).l "l" = (s.cpu k).l "l"
        · simp only [hl, ite_true]; rw [hl, hL'] at hm
          rcases List.mem_cons.1 hm with e | hm
          · exact Or.inr ⟨k, by simp only [upd_same]; unfold popping; constructor <;> simp, by simp only [upd_same]; exact e.symm⟩
          · exact Or.inl hm
        · simp only [hl, ite_false]; exact Or.inl hm
      · have hck'' : c'' ≠ k := fun e => by subst e; unfold popping at hpp; omega
        exact Or.inr ⟨c'', by simp only [upd_ne _ _ _ _ hck'']; exact hpp, by simp only [upd_ne _ _ _ _ hck'']; exact ht⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]
        exact ⟨ct, hct, by simp only [upd_ne _ _ _ _ hctk]; exact hcts⟩
      · simp only [upd_ne _ _ _ _ hck] at hpp ⊢
        obtain ⟨c'', e, hsp⟩ := hL.popSpin c hpp
        have hck'' : c'' ≠ k := fun e' => by subst e'; exact hroles.2 hsp
        exact ⟨c'', e, by simp only [upd_ne _ _ _ _ hck'']; exact hsp⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]
        by_cases hl : l = (s.cpu c).l "l"
        · subst hl; simp only [ite_true]; exact htnr
        · simp only [hl, ite_false]; intro hm; exact hl (hL.mem_unique hm htm)
      · simp only [upd_ne _ _ _ _ hck] at hpp ⊢
        by_cases hl : l = (s.cpu k).l "l"
        · subst hl; simp only [ite_true]; intro hm; exact hL.popNot c hpp _ (hsub _ hm)
        · simp only [hl, ite_false]; exact hL.popNot c hpp l
    · by_cases hck : c = k <;> by_cases hck'' : c'' = k
      · rw [hck, hck'']
      · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck''] at h2 e
        exact absurd (e ▸ htm) (hL.popNot c'' h2 _)
      · subst hck''; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 e
        exact absurd (e ▸ htm) (hL.popNot c h1 _)
      · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck''] at h1 h2 e; exact hL.popU c c'' h1 h2 e
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]
        by_cases hn : (s.cpu k).l "n" = 0
        · exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inr (Or.inr ⟨by simp, hn⟩)⟩) (hno k)
        · show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "tail" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" _) = _
          rw [hW "tail" (by simp), hW "lts" (by simp), hact, htail]
          have hrne : rest ≠ [] := fun e => hn (by rw [e] at hch'; exact (hch'.head_cases).elim id (by simp))
          cases rest with
          | nil => exact absurd rfl hrne
          | cons y ys => rfl
      · simp only [hl, ite_false]
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "tail" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l) = _
        rw [hW "tail" (by simp), hW "lts" (by simp)]
        refine hL.tailOK l fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      have hl := hcrit c hck (by unfold inCrit; omega)
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "tail" ((s.cpu c).l "ts") ∈ _
      rw [hW "tail" (by simp)]; simp only [hl, ite_false]; exact hL.tail30 c h30
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact absurd (by simp only [upd_same]; exact ⟨rfl, by simp⟩) (h2 k)
      · show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "cnt" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l) = _
        rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]
        refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
        · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
          exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
          exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc; exact hcrit c hck (by unfold inCrit; omega) (hl'.trans e)
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "cnt" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]; exact hL.cntLowOK c l hc
    · by_cases hck : c = k
      · rw [hck] at hc; simp only [upd_same] at hc
        have hl : l = (s.cpu k).l "l" := hc.1.symm
        subst hl; simp only [ite_true]
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "cnt" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" ((s.cpu k).l "l")) = _
        rw [hW "cnt" (by simp), hW "lts" (by simp), hact, hcnt]; rfl
      · simp only [upd_ne _ _ _ _ hck] at hc
        have hl : l ≠ (s.cpu k).l "l" := fun e => by
          obtain ⟨hl', hr⟩ := hc; exact hcrit c hck (by unfold inCrit; omega) (hl'.trans e)
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "cnt" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l) = _
        rw [hW "cnt" (by simp), hW "lts" (by simp)]; simp only [hl, ite_false]; exact hL.cntHighOK c l hc
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]
        by_cases hn : (s.cpu k).l "n" = 0
        · exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inr ⟨by simp, hn⟩⟩) (hno k)
        · intro e; rw [e] at hch'; exact hn ((hch'.head_cases).elim id (by simp))
      · simp only [hl, ite_false]
        have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
        refine hL.actNE l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true] at hh
        by_cases hn : (s.cpu k).l "n" = 0
        · rw [hn0 hn] at hh; simp at hh
        · exact absurd (by simp only [upd_same]; exact ⟨rfl, by simp, hn⟩) (hno k)
      · simp only [hl, ite_false] at hh
        show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "ts" hd = (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l
        rw [hW "ts" (by simp), hW "lts" (by simp)]
        refine hL.donor l hd hh fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "sobj" ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · have hu : u ≠ (s.cpu k).l "ts" := fun e => h3 ((s.cpu k).l "l")
        (by simp only [Store.set_def, String.reduceEq, false_and, ite_false]; rw [hact, e])
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "head" u = 0 ∧ (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "tail" u = 0 ∧
        (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "cnt" u = 0 ∧ (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "sobj" u = 0
      rw [hHd u hu, hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "ts" τ ≠ (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "ts" := Ne.symm hne0
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "head" ((s.cpu k).l "ts") ((s.cpu k).l "n")) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- pc 53: the count catches up after the pop. -/
theorem Inv.cntDown (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 53) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.wActive (by omega)
  have hcl := hk.cLoaded53 hp
  have hhigh := hL.cntHighOK k _ ⟨rfl, by simp [hp]⟩
  rw [hact] at hhigh
  have htsu := h.ts_unique hL k hin hact hne0
  have hoth := h.lts_other hL k hact hne0
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear htsu hoth hL hhigh; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck w hw u e
      obtain ⟨hw', hu⟩ := set_ne_index e
      subst hu; exact htsu c hck
  · have hW : ∀ w, w ≠ "cnt" → ∀ i, (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hCn : ∀ u, u ≠ (s.cpu k).l "ts" → (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "cnt" u = s.g "cnt" u :=
      fun u hu => by simp [Store.set_def, hu]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 53 + 1 })
      (g' := s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) a b ↔ Nxt s.g a b := by
      simp [Nxt, Store.set_def]
    have hcrit : ∀ c : Fin n, c ≠ k → inCrit (s.cpu c) → (s.cpu c).l "l" ≠ (s.cpu k).l "l" :=
      fun c hck hc e => hck (h.sameLock c k hc hin e)
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { s.cpu k with pc := 53 + 1 }
      (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1))
      (fun τ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun h1 _ => by simp [spinning] at h1) (fun h1 => absurd h1 (by unfold appended spinning; omega))
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨fun l => ?_, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "head" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "tail" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l) = _
      rw [hW "tail" (by simp), hW "lts" (by simp)]
      refine hL.tailOK l fun c hc => ?_
      by_cases hck : c = k
      · subst hck; have := hno c; simp only [upd_same] at this
        exact this ⟨hc.1, by rcases hc.2 with h | h | ⟨h, hn⟩; omega; omega; exact Or.inr (Or.inr ⟨by simp, hn⟩)⟩
      · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "cnt" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l) = _
      rw [hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; rw [hact]; simp only [Store.set_def, true_and, ite_true]; rw [hcl]; omega
      · rw [hCn _ (hoth l hl)]
        refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
        · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
          exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
          exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc; exact hcrit c hck (by unfold inCrit; omega) (hl'.trans e)
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "cnt" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l) + 1 = _
      rw [hW "lts" (by simp), hCn _ (hoth l hl)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc; exact hcrit c hck (by unfold inCrit; omega) (hl'.trans e)
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "cnt" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l) = _
      rw [hW "lts" (by simp), hCn _ (hoth l hl)]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      refine hL.actNE l hne' fun c hc => ?_
      by_cases hck : c = k
      · subst hck; have := hno c; simp only [upd_same] at this
        exact this ⟨hc.1, by rcases hc.2 with h | ⟨h, hn⟩; (unfold donating at h; omega); exact Or.inr ⟨by simp, hn⟩⟩
      · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "ts" hd = (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l
      rw [hW "ts" (by simp), hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      by_cases hck : c = k
      · subst hck; have := hno c; simp only [upd_same] at this
        exact this ⟨hc.1, by simp, hc.2.2⟩
      · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "sobj" ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · have hu : u ≠ (s.cpu k).l "ts" := fun e => h3 ((s.cpu k).l "l")
        (by simp only [Store.set_def, String.reduceEq, false_and, ite_false]; rw [hact, e])
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "head" u = 0 ∧ (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "tail" u = 0 ∧
        (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "cnt" u = 0 ∧ (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hCn u hu, hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "ts" τ ≠ (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "ts" := Ne.symm hne0
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "cnt" ((s.cpu k).l "ts") ((s.cpu k).l "c" - 1)) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- pc 55: the last waiter is gone; the tail word is cleared. -/
theorem Inv.tailClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 55) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.wActive (by omega)
  have hn0 := hk.nZero (by omega)
  obtain ⟨_, hhd, _⟩ := hk.popped (by omega)
  rw [hn0] at hhd
  have hLnil : L ((s.cpu k).l "l") = [] := by
    have hch := hL.chain ((s.cpu k).l "l"); rw [hact, hhd] at hch; exact hch.zero
  have hcnt0 : s.g "cnt" ((s.cpu k).l "ts") = 0 := by
    have := h.clean_cnt hL k hin (by simp [cntLow, hp]) (by simp [cntHigh, hp])
    rw [hact, hLnil] at this; exact this
  have htsu := h.ts_unique hL k hin hact hne0
  have hoth := h.lts_other hL k hact hne0
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; clear htsu hoth hL hLnil; k_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck w hw u e
      obtain ⟨hw', hu⟩ := set_ne_index e
      subst hu; exact htsu c hck
  · have hW : ∀ w, w ≠ "tail" → ∀ i, (s.g.set "tail" ((s.cpu k).l "ts") 0) w i = s.g w i :=
      fun w hw i => by simp [Store.set_def, hw]
    have hTl : ∀ u, u ≠ (s.cpu k).l "ts" → (s.g.set "tail" ((s.cpu k).l "ts") 0) "tail" u = s.g "tail" u :=
      fun u hu => by simp [Store.set_def, hu]
    have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 55 + 1 })
      (g' := s.g.set "tail" ((s.cpu k).l "ts") 0) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "tail" ((s.cpu k).l "ts") 0) a b ↔ Nxt s.g a b := by
      simp [Nxt, Store.set_def]
    have hcrit : ∀ c : Fin n, c ≠ k → inCrit (s.cpu c) → (s.cpu c).l "l" ≠ (s.cpu k).l "l" :=
      fun c hck hc e => hck (h.sameLock c k hc hin e)
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { s.cpu k with pc := 55 + 1 }
      (s.g.set "tail" ((s.cpu k).l "ts") 0)
      (fun τ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun h1 _ => by simp [spinning] at h1) (fun h1 => absurd h1 (by unfold appended spinning; omega))
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨fun l => ?_, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "tail" ((s.cpu k).l "ts") 0) "head" ((s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · show (s.g.set "tail" ((s.cpu k).l "ts") 0) "tail" ((s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l) = _
      rw [hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; rw [hact]; simp only [Store.set_def, true_and, ite_true]; rw [hLnil]; rfl
      · rw [hTl _ (hoth l hl)]
        refine hL.tailOK l fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "tail" ((s.cpu k).l "ts") 0) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "tail" ((s.cpu k).l "ts") 0) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      have hts : (s.cpu c).l "ts" ≠ (s.cpu k).l "ts" := fun e => htsu c hck ⟨by unfold tsRole; omega, e⟩
      rw [hTl _ hts]; exact hL.tail30 c h30
    · show (s.g.set "tail" ((s.cpu k).l "ts") 0) "cnt" ((s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "tail" ((s.cpu k).l "ts") 0) "cnt" ((s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "tail" ((s.cpu k).l "ts") 0) "cnt" ((s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      refine hL.actNE l hne' fun c hc => ?_
      by_cases hck : c = k
      · subst hck; have := hno c; simp only [upd_same] at this
        exact this ⟨hc.1, by rcases hc.2 with h | ⟨h, hn⟩; (unfold donating at h; omega); exact Or.inr ⟨by simp, hn⟩⟩
      · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "tail" ((s.cpu k).l "ts") 0) "ts" hd = (s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l
      rw [hW "ts" (by simp), hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; exact hc.2.2 hn0
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "tail" ((s.cpu k).l "ts") 0) "sobj" ((s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · have hu : u ≠ (s.cpu k).l "ts" := fun e => h3 ((s.cpu k).l "l")
        (by simp only [Store.set_def, String.reduceEq, false_and, ite_false]; rw [hact, e])
      show (s.g.set "tail" ((s.cpu k).l "ts") 0) "head" u = 0 ∧ (s.g.set "tail" ((s.cpu k).l "ts") 0) "tail" u = 0 ∧
        (s.g.set "tail" ((s.cpu k).l "ts") 0) "cnt" u = 0 ∧ (s.g.set "tail" ((s.cpu k).l "ts") 0) "sobj" u = 0
      rw [hW "head" (by simp), hTl u hu, hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "tail" ((s.cpu k).l "ts") 0) "ts" τ ≠ (s.g.set "tail" ((s.cpu k).l "ts") 0) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "tail" ((s.cpu k).l "ts") 0) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "ts" := Ne.symm hne0
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      show (s.g.set "tail" ((s.cpu k).l "ts") 0) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "tail" ((s.cpu k).l "ts") 0) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- Only `k` has a turnstile role on `k`'s turnstile while `k` is
popping and no lock names it: the others' active turnstiles are named
by their locks, and another popper's is owned by another popped
thread. -/
theorem Inv.ts_unique_pop (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hpop : popping (s.cpu k)) (hk62 : (s.cpu k).pc ≠ 62)
    (hown : s.g "ts" ((s.cpu k).l "t") = (s.cpu k).l "ts")
    (hde : ∀ l, s.g "lts" l ≠ (s.cpu k).l "ts") :
    ∀ c, c ≠ k → ¬ (tsRole (s.cpu c) ∧ (s.cpu c).l "ts" = (s.cpu k).l "ts") := by
  intro c hck ⟨hr, hts⟩
  have hc := h.cpu c
  by_cases h57 : 57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 59
  · have hpc : popping (s.cpu c) := by unfold popping; omega
    have hoc := hc.ownT (by omega)
    have htt : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := fun e => hck (hL.popU c k hpc hpop e)
    obtain ⟨c1, e1, hs1⟩ := hL.popSpin c hpc
    obtain ⟨c2, e2, hs2⟩ := hL.popSpin k hpop
    have l1 : live s ((s.cpu c).l "t") := ⟨c1, e1, by unfold spinning at hs1; omega⟩
    have l2 : live s ((s.cpu k).l "t") := ⟨c2, e2, by unfold spinning at hs2; omega⟩
    refine hL.ownInj _ _ l1 l2 htt (fun c'' hsw => ?_) (by rw [hoc, hown, hts])
    obtain ⟨h62, hsw⟩ := hsw
    rcases hsw with ⟨e, -⟩ | ⟨e, -⟩
    · have := hL.popU c'' c (by unfold popping; omega) hpc e; rw [this] at h62; omega
    · have := hL.popU c'' k (by unfold popping; omega) hpop e; rw [this] at h62; exact hk62 h62
  · rcases (show (21 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 36) ∨
        ((49 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 56) ∨ (60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 63)) by
        unfold tsRole at hr; omega) with h2 | h2
    · exact hde _ ((hc.tsActive h2).1.trans hts)
    · exact hde _ ((hc.wActive h2).1.trans hts)

/-- pc 56: the lock forgets its turnstile. -/
theorem Inv.ltsClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 56) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.wActive (by omega)
  have hn0 := hk.nZero (by omega)
  obtain ⟨hpt0, hhd, htn⟩ := hk.popped (by omega)
  obtain ⟨htl0, hc0, hh0⟩ := hk.tail56 (by omega)
  have hLnil : L ((s.cpu k).l "l") = [] := by
    have hch := hL.chain ((s.cpu k).l "l"); rw [hact, hh0] at hch; exact hch.zero
  have hoth := h.lts_other hL k hact hne0
  have hset : ∀ l, (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l = if l = (s.cpu k).l "l" then 0 else s.g "lts" l := fun l => by simp [Store.set_def]
  have hW : ∀ w, w ≠ "lts" → ∀ i, (s.g.set "lts" ((s.cpu k).l "l") 0) w i = s.g w i := fun w hw i => by simp [Store.set_def, hw]
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      all_goals (try (intro hh; simp only [spinning, popping, donating] at hh <;> omega))
      case pcMax => show 56 + 1 ≤ 67; omega
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
      case ownLive => intro _; simpa [Store.set_def] using hk.ownLive (by omega)
      case running => intro _; simpa [Store.set_def] using hk.running (Or.inr (by omega))
      case wSobj => intro _; simpa [Store.set_def] using hk.wSobj (Or.inl (by omega))
      case popped => intro _; exact ⟨hpt0, by simpa [Store.set_def] using hhd, by simpa [Store.set_def] using htn⟩
      case tail56 => intro _; simpa [Store.set_def] using hk.tail56 (by omega)
      case lts57 => intro _; simp [Store.set_def]
      case deact57 =>
        intro _ l'
        by_cases hl : l' = (s.cpu k).l "l"
        · simpa [Store.set_def, hl] using Ne.symm hne0
        · simpa [Store.set_def, hl] using hoth l' hl
      case ownT => intro _; simpa [Store.set_def] using hk.ownT (by omega)
      case blockedT => intro _; simpa [Store.set_def] using hk.blockedT (by unfold popping; omega)
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck l e
      obtain ⟨-, hl⟩ := set_ne_index e
      subst hl
      refine ⟨h.inCrit_unique k hin c hck, fun h57 => ?_⟩
      simp only [Store.set_def, true_and, ite_true]
      intro e2
      exact (h.cpu c).deact57 h57 0 ((hL.ltsDead 0 (Or.inl rfl)).trans e2)
  · have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 56 + 1 }) (g' := (s.g.set "lts" ((s.cpu k).l "l") 0)) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "lts" ((s.cpu k).l "l") 0) a b ↔ Nxt s.g a b := by simp [Nxt, Store.set_def]
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { s.cpu k with pc := 56 + 1 } (s.g.set "lts" ((s.cpu k).l "l") 0)
      (fun τ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun h1 _ => by simp [spinning] at h1) (fun h1 => absurd h1 (by unfold appended spinning; omega))
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨fun l => ?_, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "lts" ((s.cpu k).l "l") 0) "head" ((s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l)) (L l)
      rw [hW "head" (by simp), hset l]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [hL.dead.1, hLnil]; exact .nil
      · simp only [hl, ite_false]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · show (s.g.set "lts" ((s.cpu k).l "l") 0) "tail" ((s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l) = _
      rw [hW "tail" (by simp), hset l]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [hL.dead.2.2.2.1, hLnil]; rfl
      · simp only [hl, ite_false]
        refine hL.tailOK l fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "lts" ((s.cpu k).l "l") 0) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "lts" ((s.cpu k).l "l") 0) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "lts" ((s.cpu k).l "l") 0) "cnt" ((s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l) = _
      rw [hW "cnt" (by simp), hset l]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl; simp only [ite_true]; rw [hL.dead.2.2.2.2, hLnil]; rfl
      · simp only [hl, ite_false]
        refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
        · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
          exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
          exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        subst e; have := hL.cntLowOK c _ hc; rw [hLnil] at this; simp at this
      show (s.g.set "lts" ((s.cpu k).l "l") 0) "cnt" ((s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hset l]; simp only [hl, ite_false]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      have hl : l ≠ (s.cpu k).l "l" := fun e => by
        obtain ⟨hl', hr⟩ := hc; have hin' : inCrit (s.cpu c) := by unfold inCrit; omega
        exact hck (h.sameLock c k hin' hin (hl'.trans e))
      show (s.g.set "lts" ((s.cpu k).l "l") 0) "cnt" ((s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l) = _
      rw [hW "cnt" (by simp), hset l]; simp only [hl, ite_false]; exact hL.cntHighOK c l hc
    · by_cases hl : l = (s.cpu k).l "l"
      · exact absurd (by simp [Store.set_def, hl]) hne
      · have hne0' : (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l ≠ 0 := hne
        rw [hset l] at hne0'
        have hne' : s.g "lts" l ≠ 0 := by simpa [hl] using hne0'
        refine hL.actNE l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; rw [hLnil] at hh; simp at hh
      · show (s.g.set "lts" ((s.cpu k).l "l") 0) "ts" hd = (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l
        rw [hW "ts" (by simp), hset l]; simp only [hl, ite_false]
        refine hL.donor l hd hh fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hc.2.2 hn0
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · by_cases hl : l = (s.cpu k).l "l"
      · exact absurd (by simp [Store.set_def, hl]) hne
      · have hne0' : (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l ≠ 0 := hne
        rw [hset l] at hne0'
        have hne' : s.g "lts" l ≠ 0 := by simpa [hl] using hne0'
        show (s.g.set "lts" ((s.cpu k).l "l") 0) "sobj" ((s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l) = l
        rw [hW "sobj" (by simp), hset l]; simp only [hl, ite_false]
        refine hL.sobjOK l hne' fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
        have := hno c; simp only [upd_ne _ _ _ _ hck] at this; rw [hset l] at this; simp only [hl, ite_false] at this; exact this hc
    · by_cases hu : u = (s.cpu k).l "ts"
      · exfalso; apply hno k
        simp only [upd_same]; exact ⟨hu.symm, Or.inr rfl⟩
      · show (s.g.set "lts" ((s.cpu k).l "l") 0) "head" u = 0 ∧ (s.g.set "lts" ((s.cpu k).l "l") 0) "tail" u = 0 ∧ (s.g.set "lts" ((s.cpu k).l "l") 0) "cnt" u = 0 ∧ (s.g.set "lts" ((s.cpu k).l "l") 0) "sobj" u = 0
        rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
        refine hL.inactive u h1 h2 (fun l => ?_) (fun c hc => ?_)
        · by_cases hl : l = (s.cpu k).l "l"
          · subst hl; rw [hact]; exact fun e => hu e.symm
          · have h3' : (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l ≠ u := h3 l
            rw [hset l] at h3'; simpa [hl] using h3'
        · have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
          exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "lts" ((s.cpu k).l "l") 0) "ts" τ ≠ (s.g.set "lts" ((s.cpu k).l "l") 0) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "lts" ((s.cpu k).l "l") 0) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      by_cases hl' : l = (s.cpu k).l "l"
      · exact absurd (by simp [Store.set_def, hl']) hl
      · have hl0 : (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l ≠ 0 := hl
        rw [hset l] at hl0
        have hne' : s.g "lts" l ≠ 0 := by simpa [hl'] using hl0
        show live s ((s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l); rw [hset l]; simp only [hl', ite_false]; exact hL.ltsLive l hne'
    · show (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l ≤ NTHREADS
      rw [hset l]; by_cases hl : l = (s.cpu k).l "l"
      · simp only [hl, ite_true]; exact Nat.zero_le _
      · simp only [hl, ite_false]; exact hL.ltsRange l
    · have h1' : (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l ≠ 0 := h1
      have h2' : (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l = (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l' := h2
      show l = l'
      rw [hset l] at h1' h2'; rw [hset l'] at h2'
      by_cases hl : l = (s.cpu k).l "l" <;> by_cases hl' : l' = (s.cpu k).l "l"
      · rw [hl, hl']
      · exfalso; simp [hl] at h1'
      · simp only [hl, hl', ite_true, ite_false] at h1' h2'; exact absurd h2' h1'
      · simp only [hl, hl', ite_false] at h1' h2'; exact hL.ltsInj l l' h1' h2'
    · simpa [Store.set_def] using hL.dead
    · rw [hli] at hl
      show (s.g.set "lts" ((s.cpu k).l "l") 0) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "lts" ((s.cpu k).l "l") 0) "lts" l = 0
      rw [hset l]; by_cases hl' : l = (s.cpu k).l "l"
      · simp only [hl', ite_true]
      · simp only [hl', ite_false]; exact hL.ltsDead l hl

/-- pc 57: the handed-back turnstile forgets its lock. -/
theorem Inv.sobjClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 57) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hde := hk.deact57 (by omega)
  have hown := hk.ownT (by omega)
  have hne0 : (s.cpu k).l "ts" ≠ 0 := fun e => hde 0 ((hL.ltsDead 0 (Or.inl rfl)).trans e.symm)
  have hn0 := hk.nZero (by omega)
  obtain ⟨hpt0, hhd, htn⟩ := hk.popped (by omega)
  obtain ⟨htl0, hc0, hh0⟩ := hk.tail56 (by omega)
  have htsu := h.ts_unique_pop hL k (by unfold popping; omega) (by omega) hown hde
  have hW : ∀ w, w ≠ "sobj" → ∀ i, (s.g.set "sobj" ((s.cpu k).l "ts") 0) w i = s.g w i := fun w hw i => by simp [Store.set_def, hw]
  have hS : ∀ u, u ≠ (s.cpu k).l "ts" → (s.g.set "sobj" ((s.cpu k).l "ts") 0) "sobj" u = s.g "sobj" u := fun u hu => by simp [Store.set_def, hu]
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      all_goals (try (intro hh; simp only [spinning, popping, donating] at hh <;> omega))
      case pcMax => show 57 + 1 ≤ 67; omega
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
      case ownLive => intro _; simpa [Store.set_def] using hk.ownLive (by omega)
      case running => intro _; simpa [Store.set_def] using hk.running (Or.inr (by omega))
      case popped => intro _; exact ⟨hpt0, by simpa [Store.set_def] using hhd, by simpa [Store.set_def] using htn⟩
      case tail56 => intro _; simpa [Store.set_def] using hk.tail56 (by omega)
      case lts57 => intro _; simpa [Store.set_def] using hk.lts57 (by omega)
      case deact57 => intro _ l'; simpa [Store.set_def] using hde l'
      case sobj58 => intro _; simp [Store.set_def]
      case ownT => intro _; simpa [Store.set_def] using hown
      case blockedT => intro _; simpa [Store.set_def] using hk.blockedT (by unfold popping; omega)
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        (fun c _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ l e => absurd (by simp [Store.set_def]) e) ?_
        (fun c _ _ τ e => absurd (by simp [Store.set_def]) e) (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      intro c hck w hw u e
      obtain ⟨hw', hu⟩ := set_ne_index e
      subst hu; exact htsu c hck
  · have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 57 + 1 }) (g' := (s.g.set "sobj" ((s.cpu k).l "ts") 0)) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "sobj" ((s.cpu k).l "ts") 0) a b ↔ Nxt s.g a b := by simp [Nxt, Store.set_def]
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { s.cpu k with pc := 57 + 1 } (s.g.set "sobj" ((s.cpu k).l "ts") 0)
      (fun τ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun h1 _ => by simp [spinning] at h1) (fun h1 => absurd h1 (by unfold appended spinning; omega))
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨fun l => ?_, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "head" ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "tail" ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l) = _
      rw [hW "tail" (by simp), hW "lts" (by simp)]
      refine hL.tailOK l fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "sobj" ((s.cpu k).l "ts") 0) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "cnt" ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "cnt" ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "cnt" ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      refine hL.actNE l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [emptyWin, donating] at hc; omega
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "ts" hd = (s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l
      rw [hW "ts" (by simp), hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; exact hc.2.2 hn0
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "sobj" ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l) = l
      rw [hW "lts" (by simp), hS _ (hde l)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc; exact hde l hc.symm
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "head" u = 0 ∧ (s.g.set "sobj" ((s.cpu k).l "ts") 0) "tail" u = 0 ∧ (s.g.set "sobj" ((s.cpu k).l "ts") 0) "cnt" u = 0 ∧ (s.g.set "sobj" ((s.cpu k).l "ts") 0) "sobj" u = 0
      by_cases hu : u = (s.cpu k).l "ts"
      · rw [hu, hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp)]
        exact ⟨hh0, htl0, hc0, by simp [Store.set_def]⟩
      · rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp), hS u hu]
        refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc; exact hu hc.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "ts" τ ≠ (s.g.set "sobj" ((s.cpu k).l "ts") 0) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · simpa [Store.set_def] using hL.dead
    · rw [hli] at hl
      show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "sobj" ((s.cpu k).l "ts") 0) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- A popper's `n` is 0 or the new head of its lock's FIFO. -/
theorem Inv.n_mem_or (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (c : Fin n) (hpc : popping (s.cpu c))
    (h64 : (s.cpu c).pc ≠ 64) :
    (s.cpu c).l "n" = 0 ∨ (s.cpu c).l "n" ∈ L ((s.cpu c).l "l") := by
  have hc := h.cpu c
  by_cases h57 : 57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 59
  · exact Or.inl (hc.nZero (by omega))
  · by_cases hn : (s.cpu c).l "n" = 0
    · exact Or.inl hn
    · right
      have hact := (hc.wActive (by unfold popping at hpc; omega)).1
      have hhd := (hc.popped (by unfold popping at hpc; omega)).2.1
      have hch := hL.chain ((s.cpu c).l "l")
      rw [hact, hhd] at hch
      exact hch.head_mem hn

/-- While `k` pops and is not at the swap, no swap window names `k`'s
popped thread. -/
theorem Inv.swap_not_t (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hpop : popping (s.cpu k)) (hk62 : (s.cpu k).pc ≠ 62) :
    ∀ c τ τ', swapWin (s.cpu c) τ τ' → τ ≠ (s.cpu k).l "t" ∧ τ' ≠ (s.cpu k).l "t" := by
  intro c τ τ' ⟨h62, hsw⟩
  have hck : c ≠ k := fun e => hk62 (by rw [← e]; exact h62)
  have hpc : popping (s.cpu c) := by unfold popping; omega
  have htt : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := fun e => hck (hL.popU c k hpc hpop e)
  have hnt : (s.cpu c).l "n" ≠ (s.cpu k).l "t" := fun e => by
    rcases h.n_mem_or hL c hpc (by omega) with h0 | hm
    · obtain ⟨c2, e2, -⟩ := hL.popSpin k hpop; omega
    · exact hL.popNot k hpop _ (by rw [← e]; exact hm)
  rcases hsw with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨fun e => htt (e1.trans e), fun e => hnt (e2.trans e)⟩
  · exact ⟨fun e => hnt (e2.trans e), fun e => htt (e1.trans e)⟩

/-- Nor does one name `k`'s next head, which is on `k`'s FIFO. -/
theorem Inv.swap_not_n (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hin : inCrit (s.cpu k)) (hk62 : (s.cpu k).pc ≠ 62) (hnmem : (s.cpu k).l "n" ∈ L ((s.cpu k).l "l")) :
    ∀ c τ τ', swapWin (s.cpu c) τ τ' → τ ≠ (s.cpu k).l "n" ∧ τ' ≠ (s.cpu k).l "n" := by
  intro c τ τ' ⟨h62, hsw⟩
  have hck : c ≠ k := fun e => hk62 (by rw [← e]; exact h62)
  have hpc : popping (s.cpu c) := by unfold popping; omega
  have htn : (s.cpu c).l "t" ≠ (s.cpu k).l "n" := fun e => hL.popNot c hpc _ (by rw [e]; exact hnmem)
  have hnn : (s.cpu c).l "n" ≠ (s.cpu k).l "n" := fun e => by
    rcases h.n_mem_or hL c hpc (by omega) with h0 | hm
    · obtain ⟨c', e', -, -⟩ := hL.mem _ _ hnmem; omega
    · have := hL.mem_unique hm (by rw [e]; exact hnmem)
      exact hck (h.sameLock c k (by unfold inCrit; omega) hin this)
  rcases hsw with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨fun e => htn (e1.trans e), fun e => hnn (e2.trans e)⟩
  · exact ⟨fun e => hnn (e2.trans e), fun e => htn (e1.trans e)⟩

/-- The turnstile a popped thread owns is nobody else's. -/
theorem Inv.owner_of_t (h : Inv s) {L : Nat → List Nat} (hL : ListsOK s L) (k : Fin n)
    (hpop : popping (s.cpu k)) (hk62 : (s.cpu k).pc ≠ 62) (hne0 : (s.cpu k).l "ts" ≠ 0)
    (hown : s.g "ts" ((s.cpu k).l "t") = (s.cpu k).l "ts") :
    ∀ τ, s.g "ts" τ = (s.cpu k).l "ts" → τ = (s.cpu k).l "t" := by
  intro τ e
  by_cases hl : live s τ
  · obtain ⟨c2, e2, hs2⟩ := hL.popSpin k hpop
    have l2 : live s ((s.cpu k).l "t") := ⟨c2, e2, by unfold spinning at hs2; omega⟩
    refine Classical.byContradiction fun hne => hL.ownInj τ _ hl l2 hne (fun c hsw => ?_) (e.trans hown.symm)
    exact (h.swap_not_t hL k hpop hk62 c τ _ hsw).2 rfl
  · exact absurd ((hL.ownDead τ hl).symm.trans e).symm hne0

/-- pc 61: the popped thread takes the next head's turnstile. -/
theorem Inv.swapT (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hpop : popping (s.cpu k) := by unfold popping; omega
  obtain ⟨hact, hne0⟩ := hk.wActive (by omega)
  obtain ⟨hpt0, hhd, htn⟩ := hk.popped (by omega)
  have hns := hk.nSome (by omega)
  have hown := hk.ownT (by omega)
  have hownN := hk.ownN (by omega)
  have hm := hk.mLoaded (by omega)
  have hnt : (s.cpu k).l "n" ≠ (s.cpu k).l "t" := fun e => hownN (by rw [e, hown])
  have hkt : (s.cpu k).l "t" ≠ (s.cpu k).id + 1 := h.not_popped hL k hroles.2 k hpop
  have hnmem : (s.cpu k).l "n" ∈ L ((s.cpu k).l "l") := by
    have hch := hL.chain ((s.cpu k).l "l"); rw [hact, hhd] at hch; exact hch.head_mem hns
  have hnlive : live s ((s.cpu k).l "n") := by
    obtain ⟨c, e, _, hr⟩ := hL.mem _ _ hnmem
    exact ⟨c, e, by unfold appended spinning at hr; omega⟩
  obtain ⟨ct, hct, hcts⟩ := hL.popSpin k hpop
  have htlive : live s ((s.cpu k).l "t") := ⟨ct, hct, by unfold spinning at hcts; omega⟩
  have hswn := h.swap_not_n hL k hin (by omega) hnmem
  have howner := h.owner_of_t hL k hpop (by omega) hne0 hown
  have hmlive : live s ((s.cpu k).l "m") := by rw [hm]; exact hL.ownLiveT _ hnlive
  have hW : ∀ w, w ≠ "ts" → ∀ i, (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) w i = s.g w i := fun w hw i => by simp [Store.set_def, hw]
  have hT : ∀ τ, τ ≠ (s.cpu k).l "t" → (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "ts" τ = s.g "ts" τ := fun τ hτ => by simp [Store.set_def, hτ]
  have hTt : (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "ts" ((s.cpu k).l "t") = (s.cpu k).l "m" := by simp [Store.set_def]
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      all_goals (try (intro hh; simp only [spinning, popping, donating] at hh <;> omega))
      case pcMax => show 61 + 1 ≤ 67; omega
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
      case ownLive => intro _; simpa [Store.set_def, Ne.symm hkt] using hk.ownLive (by omega)
      case running => intro _; simpa [Store.set_def] using hk.running (Or.inr (by omega))
      case wActive => intro _; simpa [Store.set_def] using hk.wActive (Or.inr (by omega))
      case wSobj => intro _; simpa [Store.set_def] using hk.wSobj (Or.inr (by omega))
      case popped => intro _; exact ⟨hpt0, by simpa [Store.set_def] using hhd, by simpa [Store.set_def] using htn⟩
      case mLoaded => intro _; simpa [Store.set_def, hnt] using hm
      case p62 =>
        intro _
        refine ⟨by simp [Store.set_def], by simpa [Store.set_def, hnt] using hm.symm, fun τ => ?_⟩
        show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "ts" τ ≠ (s.cpu k).l "ts"
        by_cases hτ : τ = (s.cpu k).l "t"
        · rw [hτ, hTt, hm]; exact hownN
        · rw [hT τ hτ]; exact fun e => hτ (howner τ e)
      case blockedT => intro _; simpa [Store.set_def] using hk.blockedT hpop
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        ?_ (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
        ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      · intro c hck τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        subst hτ
        refine ⟨fun e2 => ?_, fun hpc e2 => hck (hL.popU c k hpc hpop e2.symm), fun h60 e2 => ?_⟩
        · have : ct = c := h.thread_eq (hct.trans e2)
          subst this
          refine ⟨hcts, ?_⟩
          rw [hTt]; exact live_le hmlive h
        · rcases h.n_mem_or hL c (by unfold popping; omega) (by omega) with h0 | hmm
          · exact hpt0 (e2.trans h0)
          · exact hL.popNot k hpop _ (by rw [e2]; exact hmm)
      · intro c hck h62 τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        subst hτ
        rw [hTt, hm]; exact ((h.cpu c).p62 h62).2.2 _
  · have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 61 + 1 }) (g' := (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m"))) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) a b ↔ Nxt s.g a b := by simp [Nxt, Store.set_def]
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { s.cpu k with pc := 61 + 1 } (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m"))
      (fun τ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun h1 _ => by simp [spinning] at h1) (fun h1 => absurd h1 (by unfold appended spinning; omega))
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨fun l => ?_, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "head" ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "tail" ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l) = _
      rw [hW "tail" (by simp), hW "lts" (by simp)]
      refine hL.tailOK l fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "cnt" ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "cnt" ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "cnt" ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      refine hL.actNE l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [emptyWin, donating, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hdm := head_mem_of_head? hh
      have hdt : hd ≠ (s.cpu k).l "t" := fun e => hL.popNot k hpop l (by rw [← e]; exact hdm)
      show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "ts" hd = (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l
      rw [hT hd hdt, hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      by_cases hck : c = k
      · subst hck; exact hno c (by simp only [upd_same]; exact ⟨hc.1, ⟨by simp, by simp⟩, hc.2.2⟩)
      · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "sobj" ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "head" u = 0 ∧ (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "tail" u = 0 ∧ (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "cnt" u = 0 ∧ (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "ts" τ ≠ (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "ts" τ'
      have hold : ∀ c, ¬ swapWin (s.cpu c) τ τ' := fun c hsw => by
        by_cases hck : c = k
        · subst hck; have := hsw.1; omega
        · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hsw)
      by_cases hτ : τ = (s.cpu k).l "t"
      · subst hτ
        by_cases hτ' : τ' = (s.cpu k).l "n"
        · subst hτ'; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) (hno k)
        · rw [hT τ' (Ne.symm hne), hTt, hm]
          exact hL.ownInj _ _ hnlive l2 (Ne.symm hτ') fun c hsw => (hswn c _ _ hsw).1 rfl
      · by_cases hτ' : τ' = (s.cpu k).l "t"
        · subst hτ'
          by_cases hτn : τ = (s.cpu k).l "n"
          · subst hτn; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) (hno k)
          · rw [hT τ hτ, hTt, hm]
            exact hL.ownInj _ _ l1 hnlive hτn fun c hsw => (hswn c _ _ hsw).2 rfl
        · rw [hT τ hτ, hT τ' hτ']; exact hL.ownInj τ τ' l1 l2 hne hold
    · rw [hli] at hl ⊢
      show live s ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "ts" τ)
      by_cases hτ : τ = (s.cpu k).l "t"
      · rw [hτ, hTt]; exact hmlive
      · rw [hT τ hτ]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "t" := Ne.symm hpt0
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      have hτ : τ ≠ (s.cpu k).l "t" := fun e => hl (by rw [e]; exact htlive)
      show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "ts" τ = 0; rw [hT τ hτ]; exact hL.ownDead τ hl
    · show (s.g.set "ts" ((s.cpu k).l "t") ((s.cpu k).l "m")) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- pc 62: the next head takes the lock's turnstile. -/
theorem Inv.swapN (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 62) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hpop : popping (s.cpu k) := by unfold popping; omega
  obtain ⟨hact, hne0⟩ := hk.wActive (by omega)
  obtain ⟨hpt0, hhd, htn⟩ := hk.popped (by omega)
  have hns := hk.nSome (by omega)
  obtain ⟨hp62a, hp62b, hp62c⟩ := hk.p62 hp
  have hnmem : (s.cpu k).l "n" ∈ L ((s.cpu k).l "l") := by
    have hch := hL.chain ((s.cpu k).l "l"); rw [hact, hhd] at hch; exact hch.head_mem hns
  have hnt : (s.cpu k).l "n" ≠ (s.cpu k).l "t" := fun e => hL.popNot k hpop _ (by rw [← e]; exact hnmem)
  have hkn : (s.cpu k).l "n" ≠ (s.cpu k).id + 1 := h.mem_ne hL k hroles hnmem
  have hnlive : live s ((s.cpu k).l "n") := by
    obtain ⟨c, e, _, hr⟩ := hL.mem _ _ hnmem
    exact ⟨c, e, by unfold appended spinning at hr; omega⟩
  have htslive : live s ((s.cpu k).l "ts") := by
    have := hL.ltsLive ((s.cpu k).l "l") (by rw [hact]; exact hne0); rw [hact] at this; exact this
  have htsu := h.ts_unique hL k hin hact hne0
  have hW : ∀ w, w ≠ "ts" → ∀ i, (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) w i = s.g w i := fun w hw i => by simp [Store.set_def, hw]
  have hT : ∀ τ, τ ≠ (s.cpu k).l "n" → (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "ts" τ = s.g "ts" τ := fun τ hτ => by simp [Store.set_def, hτ]
  have hTn : (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "ts" ((s.cpu k).l "n") = (s.cpu k).l "ts" := by simp [Store.set_def]
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      all_goals (try (intro hh; simp only [spinning, popping, donating] at hh <;> omega))
      case pcMax => show 62 + 1 ≤ 67; omega
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case cur => intro _; simpa [Store.set_def] using hk.cur (by omega)
      case ownLive => intro _; simpa [Store.set_def, Ne.symm hkn] using hk.ownLive (by omega)
      case running => intro _; simpa [Store.set_def] using hk.running (Or.inr (by omega))
      case wActive => intro _; simpa [Store.set_def] using hk.wActive (Or.inr (by omega))
      case wSobj => intro _; simpa [Store.set_def] using hk.wSobj (Or.inr (by omega))
      case popped => intro _; exact ⟨hpt0, by simpa [Store.set_def] using hhd, by simpa [Store.set_def] using htn⟩
      case p63 =>
        intro _
        exact ⟨by simpa [Store.set_def, Ne.symm hnt] using hp62a, by simp [Store.set_def], fun e => hp62c _ (hp62b.trans e)⟩
      case blockedT => intro _; simpa [Store.set_def] using hk.blockedT hpop
    · simp only [upd_ne _ _ _ _ hck]
      refine h.othersOK k (fun i hi => by simp [Store.set_def]) (fun c _ τ e => absurd (by simp [Store.set_def]) e)
        ?_ (fun c _ l e => absurd (by simp [Store.set_def]) e)
        (fun c _ w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
        ?_ (fun c _ τ e => absurd (by simp [Store.set_def]) e) c hck
      · intro c hck τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        subst hτ
        refine ⟨fun e2 => ?_, fun hpc e2 => hL.popNot c hpc _ (by rw [← e2]; exact hnmem), fun h60 e2 => ?_⟩
        · obtain ⟨c0, e0, hl0, hr0⟩ := hL.mem _ _ hnmem
          have : c0 = c := h.thread_eq (e0.trans e2)
          subst this
          refine ⟨?_, by rw [hTn]; exact live_le htslive h⟩
          rcases hr0 with hr0 | hr0
          · exact absurd (h.sameLock c0 k (by unfold inCrit appended at *; omega) hin hl0) hck
          · exact hr0
        · rcases h.n_mem_or hL c (by unfold popping; omega) (by omega) with h0 | hmm
          · exact hns (e2.trans h0)
          · have := hL.mem_unique hmm (by rw [← e2]; exact hnmem)
            exact hck (h.sameLock c k (by unfold inCrit; omega) hin this)
      · intro c hck h62 τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        subst hτ
        rw [hTn]; exact fun e => htsu c hck ⟨by unfold tsRole; omega, e.symm⟩
  · have hli := live_upd_g (s := s) (k := k) (c' := { s.cpu k with pc := 62 + 1 }) (g' := (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts"))) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) a b ↔ Nxt s.g a b := by simp [Nxt, Store.set_def]
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { s.cpu k with pc := 62 + 1 } (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts"))
      (fun τ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun h1 _ => by simp [spinning] at h1) (fun h1 => absurd h1 (by unfold appended spinning; omega))
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨fun l => ?_, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "head" ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "tail" ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l) = _
      rw [hW "tail" (by simp), hW "lts" (by simp)]
      refine hL.tailOK l fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "cnt" ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "cnt" ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "cnt" ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      refine hL.actNE l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [emptyWin, donating, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "ts" hd = (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l
      rw [hW "lts" (by simp)]
      by_cases hl : l = (s.cpu k).l "l"
      · subst hl
        have hch := hL.chain ((s.cpu k).l "l"); rw [hact, hhd] at hch
        obtain ⟨n', rest, hL', -, -⟩ := hch.uncons hns
        have hhd' : hd = (s.cpu k).l "n" := by rw [hL'] at hh; simp at hh; omega
        rw [hhd', hTn, hact]
      · have hdm := head_mem_of_head? hh
        have hdn : hd ≠ (s.cpu k).l "n" := fun e => hl (hL.mem_unique hdm (by rw [e]; exact hnmem))
        rw [hT hd hdn]
        refine hL.donor l hd hh fun c hc => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "sobj" ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "head" u = 0 ∧ (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "tail" u = 0 ∧ (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "cnt" u = 0 ∧ (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "ts" τ ≠ (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "ts" τ'
      by_cases hτ : τ = (s.cpu k).l "n"
      · have hτ' : τ' ≠ (s.cpu k).l "n" := fun e => hne (hτ.trans e.symm)
        rw [hτ, hTn, hT τ' hτ']; exact fun e => hp62c τ' e.symm
      · by_cases hτ' : τ' = (s.cpu k).l "n"
        · rw [hτ', hTn, hT τ hτ]; exact hp62c τ
        · rw [hT τ hτ, hT τ' hτ']
          refine hL.ownInj τ τ' l1 l2 hne fun c hsw => ?_
          by_cases hck : c = k
          · subst hck
            rcases hsw.2 with ⟨-, e⟩ | ⟨-, e⟩
            · exact hτ' e.symm
            · exact hτ e.symm
          · exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hsw)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "ts" τ)
      by_cases hτ : τ = (s.cpu k).l "n"
      · rw [hτ, hTn]; exact htslive
      · rw [hT τ hτ]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · have : (0 : Nat) ≠ (s.cpu k).l "n" := Ne.symm hns
      simpa [Store.set_def, this] using hL.dead
    · rw [hli] at hl
      have hτ : τ ≠ (s.cpu k).l "n" := fun e => hl (by rw [e]; exact hnlive)
      show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "ts" τ = 0; rw [hT τ hτ]; exact hL.ownDead τ hl
    · show (s.g.set "ts" ((s.cpu k).l "n") ((s.cpu k).l "ts")) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl

/-- pc 64: the waker releases the popped thread, BLOCKED to WAKING. -/
theorem Inv.wakeCas (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 64) : Inv (step prog s k v) := by
  k_start hp
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hpop : popping (s.cpu k) := by unfold popping; omega
  have hbl : s.g "state" ((s.cpu k).l "t") = BLOCKED := hk.blockedT hpop
  have hpt0 := hk.t64 hp
  have hkt : (s.cpu k).l "t" ≠ (s.cpu k).id + 1 := h.not_popped hL k hroles.2 k hpop
  have hnotm : ∀ l, (s.cpu k).l "t" ∉ L l := hL.popNot k hpop
  obtain ⟨ct, hct, hcts⟩ := hL.popSpin k hpop
  have hidct := h.ids ct
  have hmore := hk.more64 (by omega)
  simp only [hbl, BLOCKED, ite_true]
  have hW : ∀ w, w ≠ "state" → ∀ i, (s.g.set "state" ((s.cpu k).l "t") 3) w i = s.g w i := fun w hw i => by simp [Store.set_def, hw]
  have hS : ∀ τ, τ ≠ (s.cpu k).l "t" → (s.g.set "state" ((s.cpu k).l "t") 3) "state" τ = s.g "state" τ := fun τ hτ => by simp [Store.set_def, hτ]
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      all_goals (try (intro hh; simp only [spinning, popping, donating] at hh <;> omega))
      case pcMax => simp
      case lRange => intro _; simpa [Store.set_def, upd_apply] using hk.lRange (by omega)
      case bChain => intro _; simpa [Store.set_def, upd_apply] using hk.bChain (by omega)
      case cur => intro _; simpa [Store.set_def, upd_apply] using hk.cur (by omega)
      case ownLive => intro _; simpa [Store.set_def, upd_apply] using hk.ownLive (by omega)
      case running => intro _; simpa [Store.set_def, upd_apply, Ne.symm hkt] using hk.running (Or.inr (by omega))
      case more64 => intro _; simpa [Store.set_def, upd_apply] using hmore
    · simp only [upd_ne _ _ _ _ hck]
      by_cases hcct : c = ct
      · subst hcct
        have hc := h.cpu c
        have e : (s.cpu c).id + 1 = (s.cpu k).l "t" := by rw [hidct]; exact hct
        have hsp := hcts; unfold spinning at hsp
        constructor
        all_goals (try (intro hh; (try simp only [spinning, popping, donating] at hh) <;> omega))
        case pcMax => exact hc.pcMax
        case lRange => exact hc.lRange
        case bChain => exact hc.bChain
        case self => exact hc.self
        case cur => intro _; simpa [Store.set_def] using hc.cur (by omega)
        case ownLive => intro _; simpa [Store.set_def] using hc.ownLive (by omega)
        case spin => intro _; exact Or.inr (by simp [Store.set_def, e, WAKING])
        case st2 => intro _ _; simp [Store.set_def, e, WAKING]
      · refine CpuOK.congr (by simp [Store.set_def]) ?_ (fun τ e => absurd (by simp [Store.set_def]) e)
          (fun l e => absurd (by simp [Store.set_def]) e)
          (fun w hw u e => absurd (by rcases hw with rfl|rfl|rfl|rfl <;> simp [Store.set_def]) e)
          (fun _ τ e => absurd (by simp [Store.set_def]) e) (fun τ e => absurd (by simp [Store.set_def]) e) (h.cpu c)
        intro τ e
        obtain ⟨-, hτ⟩ := set_ne_index e
        subst hτ
        exact ⟨fun e2 => hcct (h.thread_eq (hct.trans e2)).symm, fun ⟨hpc, ht⟩ => hck (hL.popU c k hpc hpop ht.symm)⟩
  · have hli := live_upd_g (s := s) (k := k) (c' := { pc := 64 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "wo" 0 })
      (g' := (s.g.set "state" ((s.cpu k).l "t") 3)) (by simp [hp])
    have hN : ∀ a b, Nxt (s.g.set "state" ((s.cpu k).l "t") 3) a b ↔ Nxt s.g a b := by simp [Nxt, Store.set_def]
    refine ⟨fun l => ?_, hL.nodup, fun l τ hm => ?_, fun l τ hm c e hsp => ?_, fun c hc => ?_, fun c hsp hb => ?_,
            fun c hpp => ?_, fun c hpp l => ?_, fun c c'' h1 h2 e => ?_, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc => ?_, fun c l hc => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, fun l => ?_,
            fun l l' h1 h2 => ?_, ?_, fun τ hl => ?_, fun l hl => ?_⟩
    · show Chain (Nxt _) ((s.g.set "state" ((s.cpu k).l "t") 3) "head" ((s.g.set "state" ((s.cpu k).l "t") 3) "lts" l)) (L l)
      rw [hW "head" (by simp), hW "lts" (by simp)]; exact (hL.chain l).congr_on fun a _ b => (hN a b).symm
    · obtain ⟨c, e, hl, hr⟩ := hL.mem l τ hm
      have hck : c ≠ k := fun hck => by subst hck; rcases hr with hr | hr; exact hroles.1 hr; exact hroles.2 hr
      exact ⟨c, e, by simp only [upd_ne _ _ _ _ hck]; exact hl, by simp only [upd_ne _ _ _ _ hck]; exact hr⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp
      have hτt : τ ≠ (s.cpu k).l "t" := fun e' => hnotm l (by rw [← e']; exact hm)
      show (s.g.set "state" ((s.cpu k).l "t") 3) "state" τ = BLOCKED
      rw [hS τ hτt]; exact hL.memB l τ hm c e hsp
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, appended] at hc
      simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact hL.appMem c hc
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, spinning] at hsp
      simp only [upd_ne _ _ _ _ hck] at hsp ⊢
      have hct' : c.val + 1 ≠ (s.cpu k).l "t" := fun e => by
        have hb' : (s.g.set "state" ((s.cpu k).l "t") 3) "state" (c.val + 1) = BLOCKED := hb
        rw [e] at hb'; simp [Store.set_def, BLOCKED] at hb'
      have hb' : s.g "state" (c.val + 1) = BLOCKED := by rw [← hS _ hct']; exact hb
      rcases hL.spinMem c hsp hb' with hm | ⟨c'', hpp, ht⟩
      · exact Or.inl hm
      · have hck'' : c'' ≠ k := fun e => by subst e; exact hct' ht.symm
        exact Or.inr ⟨c'', by simp only [upd_ne _ _ _ _ hck'']; exact hpp, by simp only [upd_ne _ _ _ _ hck'']; exact ht⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢
      obtain ⟨c'', e, hsp⟩ := hL.popSpin c hpp
      have hck'' : c'' ≠ k := fun e' => by subst e'; exact hroles.2 hsp
      exact ⟨c'', e, by simp only [upd_ne _ _ _ _ hck'']; exact hsp⟩
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at hpp
      simp only [upd_ne _ _ _ _ hck] at hpp ⊢; exact hL.popNot c hpp l
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same, popping] at h1
      have hck'' : c'' ≠ k := fun e => by subst e; simp [upd_same, popping] at h2
      simp only [upd_ne _ _ _ _ hck] at h1 e; simp only [upd_ne _ _ _ _ hck''] at h2 e; exact hL.popU c c'' h1 h2 e
    · show (s.g.set "state" ((s.cpu k).l "t") 3) "tail" ((s.g.set "state" ((s.cpu k).l "t") 3) "lts" l) = _
      rw [hW "tail" (by simp), hW "lts" (by simp)]
      refine hL.tailOK l fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢
      show (s.g.set "state" ((s.cpu k).l "t") 3) "tail" ((s.cpu c).l "ts") ≠ 0 → (s.g.set "state" ((s.cpu k).l "t") 3) "tail" ((s.cpu c).l "ts") ∈ L ((s.cpu c).l "l")
      rw [hW "tail" (by simp)]; exact hL.tail30 c h30
    · show (s.g.set "state" ((s.cpu k).l "t") 3) "cnt" ((s.g.set "state" ((s.cpu k).l "t") 3) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]
      refine hL.cntOK l (fun c hc => ?_) (fun c hc => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "state" ((s.cpu k).l "t") 3) "cnt" ((s.g.set "state" ((s.cpu k).l "t") 3) "lts" l) + 1 = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntLowOK c l hc
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc
      simp only [upd_ne _ _ _ _ hck] at hc
      show (s.g.set "state" ((s.cpu k).l "t") 3) "cnt" ((s.g.set "state" ((s.cpu k).l "t") 3) "lts" l) = _
      rw [hW "cnt" (by simp), hW "lts" (by simp)]; exact hL.cntHighOK c l hc
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      refine hL.actNE l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [emptyWin, donating, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · show (s.g.set "state" ((s.cpu k).l "t") 3) "ts" hd = (s.g.set "state" ((s.cpu k).l "t") 3) "lts" l
      rw [hW "ts" (by simp), hW "lts" (by simp)]
      refine hL.donor l hd hh fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · have hne' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hne
      show (s.g.set "state" ((s.cpu k).l "t") 3) "sobj" ((s.g.set "state" ((s.cpu k).l "t") 3) "lts" l) = l
      rw [hW "sobj" (by simp), hW "lts" (by simp)]
      refine hL.sobjOK l hne' fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      have := hno c
      simp only [upd_ne _ _ _ _ hck, Store.set_def, String.reduceEq, false_and, ite_false] at this
      exact this hc
    · show (s.g.set "state" ((s.cpu k).l "t") 3) "head" u = 0 ∧ (s.g.set "state" ((s.cpu k).l "t") 3) "tail" u = 0 ∧ (s.g.set "state" ((s.cpu k).l "t") 3) "cnt" u = 0 ∧ (s.g.set "state" ((s.cpu k).l "t") 3) "sobj" u = 0
      rw [hW "head" (by simp), hW "tail" (by simp), hW "cnt" (by simp), hW "sobj" (by simp)]
      refine hL.inactive u h1 h2 (fun l => by rw [← hW "lts" (by simp)]; exact h3 l) fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at l1 l2
      show (s.g.set "state" ((s.cpu k).l "t") 3) "ts" τ ≠ (s.g.set "state" ((s.cpu k).l "t") 3) "ts" τ'
      rw [hW "ts" (by simp), hW "ts" (by simp)]
      refine hL.ownInj τ τ' l1 l2 hne fun c hc => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    · rw [hli] at hl ⊢
      show live s ((s.g.set "state" ((s.cpu k).l "t") 3) "ts" τ); rw [hW "ts" (by simp)]; exact hL.ownLiveT τ hl
    · rw [hli]
      have hl' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact hl
      show live s ((s.g.set "state" ((s.cpu k).l "t") 3) "lts" l); rw [hW "lts" (by simp)]; exact hL.ltsLive l hl'
    · show (s.g.set "state" ((s.cpu k).l "t") 3) "lts" l ≤ NTHREADS; rw [hW "lts" (by simp)]; exact hL.ltsRange l
    · have h1' : s.g "lts" l ≠ 0 := by rw [← hW "lts" (by simp)]; exact h1
      have h2' : s.g "lts" l = s.g "lts" l' := by rw [← hW "lts" (by simp), ← hW "lts" (by simp)]; exact h2
      exact hL.ltsInj l l' h1' h2'
    · simpa [Store.set_def] using hL.dead
    · rw [hli] at hl
      show (s.g.set "state" ((s.cpu k).l "t") 3) "ts" τ = 0; rw [hW "ts" (by simp)]; exact hL.ownDead τ hl
    · show (s.g.set "state" ((s.cpu k).l "t") 3) "lts" l = 0; rw [hW "lts" (by simp)]; exact hL.ltsDead l hl


/-- pc 49: the waker's lock has a turnstile, so its FIFO is not empty. -/
theorem Inv.head_ne (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 49) : s.g "head" ((s.cpu k).l "ts") ≠ 0 := by
  obtain ⟨L, hL⟩ := h.lists
  have hk := h.cpu k
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.wActive (Or.inl ⟨by omega, by omega⟩)
  have hne : L ((s.cpu k).l "l") ≠ [] := hL.actNE _ (by rw [hact]; exact hne0) fun c hc => by
    by_cases hck : c = k
    · subst hck; simp [emptyWin, donating, hp] at hc
    · exact h.inCrit_unique k hin c hck ⟨by obtain ⟨_, hr⟩ := hc; unfold inCrit donating at *; omega, hc.1⟩
  intro e
  have hch := hL.chain ((s.cpu k).l "l"); rw [hact, e] at hch
  exact hne hch.zero

/-- pc 54 with more waiters: the next head owns a turnstile other than
the popped thread's. -/
theorem Inv.n_not_owner (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 54) (hn : ¬ (s.cpu k).l "n" = 0) :
    s.g "ts" ((s.cpu k).l "n") ≠ (s.cpu k).l "ts" := by
  obtain ⟨L, hL⟩ := h.lists
  have hk := h.cpu k
  have hpop : popping (s.cpu k) := by unfold popping; omega
  obtain ⟨hact, hne0⟩ := hk.wActive (Or.inl ⟨by omega, by omega⟩)
  obtain ⟨hpt0, hhd, -⟩ := hk.popped (by omega)
  have hown := hk.ownT (by omega)
  have hnmem : (s.cpu k).l "n" ∈ L ((s.cpu k).l "l") := by
    have hch := hL.chain ((s.cpu k).l "l"); rw [hact, hhd] at hch; exact hch.head_mem hn
  have hnt : (s.cpu k).l "n" ≠ (s.cpu k).l "t" := fun e => hL.popNot k hpop _ (by rw [← e]; exact hnmem)
  have hnlive : live s ((s.cpu k).l "n") := by
    obtain ⟨c, e, _, hr⟩ := hL.mem _ _ hnmem
    exact ⟨c, e, by unfold appended spinning at hr; omega⟩
  obtain ⟨ct, hct, hcts⟩ := hL.popSpin k hpop
  have htlive : live s ((s.cpu k).l "t") := ⟨ct, hct, by unfold spinning at hcts; omega⟩
  rw [← hown]
  exact hL.ownInj _ _ hnlive htlive hnt fun c hsw => (h.swap_not_t hL k hpop (by omega) c _ _ hsw).2 rfl

/-- pc 25 with the FIFO not empty: the donation window closes on a
non-empty FIFO. -/
theorem Inv.notFirst (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 25)
    (hc : ¬ (s.cpu k).l "h" = 0) : Inv (step prog s k v) := by
  k_start hp
  simp only [hc, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
             Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
             Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true,
             BLOCKED, RUNNING, WAKING, NTHREADS, NLOCKS]
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hact, hne0⟩ := hk.tsActive (by omega)
  have hhl := hk.hLoaded (Or.inl ⟨by omega, by omega⟩)
  have hLne : L ((s.cpu k).l "l") ≠ [] := by
    intro e
    have hch := hL.chain ((s.cpu k).l "l"); rw [hact, ← hhl, e] at hch
    rcases hch.head_cases with h0 | hm
    · exact hc h0
    · simp at hm
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      all_goals (try (intro hh; simp only [spinning, popping, donating] at hh <;> omega))
      case pcMax => simp
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case self => intro _; exact hk.self (by omega)
      case cur => intro _; exact hk.cur (by omega)
      case ownLive => intro _; exact hk.ownLive (by omega)
      case running => intro _; exact hk.running (Or.inl ⟨by omega, by omega⟩)
      case tsActive => intro _; exact hk.tsActive (by omega)
      case sobjSet => intro _; exact hk.sobjSet (by omega)
      case tnextSelf => intro _; exact hk.tnextSelf (by omega)
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c
  · have hli := live_upd_g (s := s) (k := k) (c' := { pc := 28, id := (s.cpu k).id, l := (s.cpu k).l })
      (g' := s.g) (by simp [hp])
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { pc := 28, id := (s.cpu k).id, l := (s.cpu k).l } s.g
      (fun τ _ => rfl) (fun _ _ => rfl)
      (fun h1 _ => by simp [spinning] at h1) (fun h1 => absurd h1 (by unfold appended spinning; omega))
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨hL.chain, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc' => ?_, fun c l hc' => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, hL.ltsRange,
            hL.ltsInj, hL.dead, fun τ hl => ?_, hL.ltsDead⟩
    · refine hL.tailOK l fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢; exact hL.tail30 c h30
    · refine hL.cntOK l (fun c hc' => ?_) (fun c hc' => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc'
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc'
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc'
      simp only [upd_ne _ _ _ _ hck] at hc'; exact hL.cntLowOK c l hc'
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc'
      simp only [upd_ne _ _ _ _ hck] at hc'; exact hL.cntHighOK c l hc'
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact hLne
      · refine hL.actNE l hne fun c hc' => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc'.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · refine hL.donor l hd hh fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · refine hL.sobjOK l hne fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · refine hL.inactive u h1 h2 h3 fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · rw [hli] at l1 l2
      refine hL.ownInj τ τ' l1 l2 hne fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · rw [hli] at hl ⊢; exact hL.ownLiveT τ hl
    · rw [hli]; exact hL.ltsLive l hl
    · rw [hli] at hl; exact hL.ownDead τ hl


/-- A lock's turnstile is marked with the lock, read by a CPU in the
chain's lock section and not at the marking or unmarking store. -/
theorem Inv.sobj_active (h : Inv s) (k : Fin n) (hin : inCrit (s.cpu k))
    (hact : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts") (hne0 : (s.cpu k).l "ts" ≠ 0)
    (h21 : (s.cpu k).pc ≠ 21) (h57 : (s.cpu k).pc ≠ 57) :
    s.g "sobj" ((s.cpu k).l "ts") = (s.cpu k).l "l" := by
  obtain ⟨L, hL⟩ := h.lists
  have := hL.sobjOK ((s.cpu k).l "l") (by rw [hact]; exact hne0) fun c hc => by
    rw [hact] at hc
    by_cases hck : c = k
    · subst hck; exact absurd hc.2 (by omega)
    · exact h.no_sobjWin hL k hin hact hne0 c hck hc
  rw [hact] at this; exact this


/-- A lock's turnstile, when it has one and no window leaves its FIFO
empty, has a head. -/
theorem Inv.fifo_head_ne (h : Inv s) (k : Fin n) (hin : inCrit (s.cpu k))
    (hact : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts") (hne0 : (s.cpu k).l "ts" ≠ 0)
    (hwin : ¬ emptyWin (s.cpu k) ((s.cpu k).l "l")) : s.g "head" ((s.cpu k).l "ts") ≠ 0 := by
  obtain ⟨L, hL⟩ := h.lists
  have hne : L ((s.cpu k).l "l") ≠ [] := hL.actNE _ (by rw [hact]; exact hne0) fun c hc => by
    by_cases hck : c = k
    · subst hck; exact hwin hc
    · exact h.inCrit_unique k hin c hck ⟨by obtain ⟨_, hr⟩ := hc; unfold inCrit donating at *; omega, hc.1⟩
  intro e
  have hch := hL.chain ((s.cpu k).l "l"); rw [hact, e] at hch
  exact hne hch.zero


/-- pc 18 with the lock already holding a turnstile: the blocker skips
the donation and joins a FIFO that is not empty. -/
theorem Inv.skipDonate (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 18)
    (hc : ¬ (s.cpu k).l "ts" = 0) : Inv (step prog s k v) := by
  k_start hp
  simp only [hc, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
             Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
             Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true,
             BLOCKED, RUNNING, WAKING, NTHREADS, NLOCKS]
  obtain ⟨L, hL⟩ := h.lists
  have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) := ⟨by unfold appended; omega, by unfold spinning; omega⟩
  have hin : inCrit (s.cpu k) := by unfold inCrit; omega
  have hact : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts" := (hk.tsLoaded (by omega)).symm
  have hsobj := h.sobj_active k hin hact hc (by omega) (by omega)
  have hhd := h.fifo_head_ne k hin hact hc (by simp [emptyWin, donating, hp])
  have hLne : L ((s.cpu k).l "l") ≠ [] := by
    intro e
    have hch := hL.chain ((s.cpu k).l "l"); rw [hact, e] at hch
    rcases hch.head_cases with h0 | hm
    · exact hhd h0
    · simp at hm
  refine Inv.mk' (ids_upd k _ h.ids rfl) h.small ?_ (by lock_same hp) ⟨L, ?_⟩
  · intro c; by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      cpuok_ranges
      case pcMax => simp
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case self => intro _; exact hk.self (by omega)
      case cur => intro _; exact hk.cur (by omega)
      case ownLive => intro _; exact hk.ownLive (by omega)
      case running => intro _; exact hk.running (Or.inl ⟨by omega, by omega⟩)
      case tsActive => intro _; exact ⟨hact, hc⟩
      case donated => intro _ h0; exact absurd h0 hhd
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c
  · have hli := live_upd_g (s := s) (k := k) (c' := { pc := 23, id := (s.cpu k).id, l := (s.cpu k).l })
      (g' := s.g) (by simp [hp])
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hL.roles_keep k { pc := 23, id := (s.cpu k).id, l := (s.cpu k).l } s.g
      (fun τ _ => rfl) (fun _ _ => rfl)
      (fun h1 _ => by simp [spinning] at h1) (fun h1 => absurd h1 (by unfold appended spinning; omega))
      (fun h1 => absurd h1 (by unfold spinning; omega)) hidk (by core_closer hp)
    refine ⟨hL.chain, hL.nodup, m1, m2, m3, m4, m5, m6, m7, fun l hno => ?_, fun c h30 => ?_, fun l h1 h2 => ?_,
            fun c l hc' => ?_, fun c l hc' => ?_, fun l hne hno => ?_, fun l hd hh hno => ?_, fun l hne hno => ?_,
            fun u h1 h2 h3 hno => ?_, fun τ τ' l1 l2 hne hno => ?_, fun τ hl => ?_, fun l hl => ?_, hL.ltsRange,
            hL.ltsInj, hL.dead, fun τ hl => ?_, hL.ltsDead⟩
    · refine hL.tailOK l fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [tailStale, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · have hck : c ≠ k := fun e => by subst e; simp [upd_same] at h30
      simp only [upd_ne _ _ _ _ hck] at h30 ⊢; exact hL.tail30 c h30
    · refine hL.cntOK l (fun c hc' => ?_) (fun c hc' => ?_)
      · have hck : c ≠ k := fun e => by subst e; simp [cntLow, hp] at hc'
        exact h1 c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
      · have hck : c ≠ k := fun e => by subst e; simp [cntHigh, hp] at hc'
        exact h2 c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · have hck : c ≠ k := fun e => by subst e; simp [cntLow] at hc'
      simp only [upd_ne _ _ _ _ hck] at hc'; exact hL.cntLowOK c l hc'
    · have hck : c ≠ k := fun e => by subst e; simp [cntHigh] at hc'
      simp only [upd_ne _ _ _ _ hck] at hc'; exact hL.cntHighOK c l hc'
    · by_cases hl : l = (s.cpu k).l "l"
      · subst hl; exact hLne
      · refine hL.actNE l hne fun c hc' => ?_
        have hck : c ≠ k := fun e => by subst e; exact hl hc'.1.symm
        exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · refine hL.donor l hd hh fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [donorWin, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · refine hL.sobjOK l hne fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · refine hL.inactive u h1 h2 h3 fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [sobjWin, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · rw [hli] at l1 l2
      refine hL.ownInj τ τ' l1 l2 hne fun c hc' => ?_
      have hck : c ≠ k := fun e => by subst e; simp [swapWin, hp] at hc'
      exact hno c (by simp only [upd_ne _ _ _ _ hck]; exact hc')
    · rw [hli] at hl ⊢; exact hL.ownLiveT τ hl
    · rw [hli]; exact hL.ltsLive l hl
    · rw [hli] at hl; exact hL.ownDead τ hl

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "ts" then s!"{i}->ts"
    else if g = "tnext" then s!"{i}->tsnext"
    else if g = "lts" then s!"{i}->ts"
    else if g = "sobj" then s!"{i}->sobj"
    else if g = "head" then s!"{i}->head"
    else if g = "tail" then s!"{i}->tail"
    else if g = "cnt" then s!"{i}->waiters"
    else if g = "current" then s!"{i}->current"
    else if g = "blk" then s!"{i}->block_lock"
    else s!"{g}[{i}]"   -- the chain lock words live in the test program, never printed
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x =>
    if x = "self" ∨ x = "h" ∨ x = "tl" ∨ x = "t" ∨ x = "n" then "struct thread *"
    else if x = "ts" ∨ x = "m" then "struct turnstile *"
    else if x = "l" then "struct adaptive *"
    else "uint64_t"
  wordType := fun x =>
    if x = "current" ∨ x = "head" ∨ x = "tail" ∨ x = "tnext" then "struct thread *"
    else if x = "ts" ∨ x = "lts" then "struct turnstile *"
    else if x = "sobj" then "struct adaptive *"
    else "uint64_t"
  indexType := fun x =>
    if x = "state" ∨ x = "ts" ∨ x = "tnext" then "struct thread *"
    else if x = "lts" then "struct adaptive *"
    else if x = "sobj" ∨ x = "head" ∨ x = "tail" ∨ x = "cnt" then "struct turnstile *"
    else if x = "current" ∨ x = "blk" then "struct ccb *"
    else "uint64_t"

def blockFn : Fn :=
  { name := "turnstile_block", params := "struct adaptive *l, uint64_t b", paramNames := ["l", "b"],
    body := block }
def wakeoneFn : Fn :=
  { name := "turnstile_wakeone", params := "struct adaptive *l", paramNames := ["l"],
    body := wakeone, retType := "uint64_t", retVal := some (.var "more") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/turnstile.lean by `lake build turnstile_gen`.
 * Do not edit. The Lean file holds the turnstile structure, its
 * invariant, and the printer that produced this text. The chain lock
 * is held by the caller (adaptive.c); sched_block and sched_wake are
 * turnstile_prims.h.
 */
#include <stdint.h>
#include \"concurrency/turnstile.h\"
#include \"concurrency/turnstile_prims.h\"
"

end Concurrency.Turnstile
