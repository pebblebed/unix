-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.corelock

/-!
# scheduler/runqueue.lean

The per-CPU run queue under its core lock (PLAN.md, proof 3b;
scheduler/INVARIANTS.md "Run queue", "Conservation"). Written in
`model/Lang.lean`, proved against `model/Sem.lean`, printed to
`runqueue.c`.

The structure. Queue `q` has, for each priority level `p < NPRIO`, a
FIFO with head `qhead[q*NPRIO+p]` and tail `qtail[q*NPRIO+p]`, linked
through `qnext[t]` in the thread. Lower `p` is higher priority. Each
queue is guarded by the core lock `(lk_next[q], lk_owner[q])`, the
ticket lock of concurrency/corelock.lean inlined by `call`.

The operations, all with the lock held:

    runqueue_insert(t, p): append t to level p of this CPU's queue
    runqueue_take():       pop the head of the lowest non-empty level,
                           or 0; a scan over the levels (the bitmap of
                           design 2 is a later refinement of the same
                           theorem)

and the two the scheduler calls:

    sched_enqueue(t, p):   lock own; insert; state[t] = RUNNABLE; unlock
    sched_pick(q):         lock q; t = take; if t: claim (RUNNABLE ->
                           RUNNING by CAS); unlock; return t

What is proved, for any number of CPUs under every interleaving of a
test in which each CPU forever either *arrives* a thread (wins the
wake CAS, BLOCKED -> WAKING, then enqueues it on its own queue) or
*picks* from any queue, own or another's (which is the shape of a
steal), runs the thread, and then yields it back through
`sched_enqueue` or blocks it:

* `queues_separate`: the FIFOs of all queues and levels are
  duplicate-free and pairwise disjoint: a thread is on at most one.
* `runnable_iff`: a thread is RUNNABLE exactly when it is on a FIFO
  with no CPU in the middle of inserting it, or has just been popped
  by a CPU that has not yet claimed it. RUNNING and WAKING threads
  are owned by exactly one CPU (`active_owned`) and are on no FIFO
  except inside the lock section that is inserting them
  (`owned_off_fifo`). BLOCKED threads are nowhere (`blocked_nowhere`).
* `take_is_best`: when `sched_pick` pops `t` from level `lvl` of queue
  `q`, every level below `lvl` is empty, and `t` was the head of its
  FIFO: oldest at the highest non-empty priority.
* `claim_wins`: the claim CAS after a pop never fails.
* `lock_exclusive`: no two CPUs are inside the same queue's lock
  section at once (corelock.lean's theorem, re-proved over this
  program for per-queue instances).
* `section_bounded`: a CPU inside a lock section leaves it within
  `SECTION_MAX = 26 + 10 * NPRIO` of its own steps, by a ranking
  function over the section's pcs that every step decreases; the
  scan is the only loop and its rank counts the levels not yet
  visited. This is the first concrete CORE_MAX instance.

Arriving is where this proof meets scheduler/wakelist.lean: that
proof ends with the drainer holding a WAKING thread that is on no list
and owned by it alone (`drain_pops_head`), which is exactly what the
wake CAS win gives a CPU here. The two compose through the state word
of threads/thread.lean: a thread is BLOCKED, or WAKING and in flight
(3a), or RUNNABLE and on a FIFO (3b), or RUNNING on one CPU (2, 3b).

Assumptions beyond the model: as for the core lock, the thread table
and the wake list (SC model versus acq/rel C; one thread per CPU; no
wrap). The SC-to-acq/rel step is unformalised and rests, as for the
core lock, on every transition being a read-modify-write or a store
of a single location whose invariant needs only per-location
coherence and RMW atomicity; nothing here needs store-then-load order
across locations. See model/Sem.lean, "Memory model". A `call`'s text must name the function whose body is the
inlined statement; see model/Lang.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.RunQueue
open Model

/-! ## Constants and the program -/

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def RUNNABLE : Nat := 2
def WAKING   : Nat := 3

/-- Threads are 1..NTHREADS; 0 means "no thread". -/
def NTHREADS : Nat := 64
/-- Queues are 0..NQUEUES-1: queue c is CPU c's stealable queue and
queue MAX_CPUS + c its pinned queue, served by CPU c alone
(scheduler/INVARIANTS.md, "Pinned threads"). The proofs do not care
which; the C maps an index to a CCB line (scheduler/ccb.h). -/
def NQUEUES : Nat := 16
/-- Priority levels; lower is higher priority. -/
def NPRIO : Nat := 4

def stateOf (t : Expr) : Ref := Ref.at "state" t
def qnextOf (t : Expr) : Ref := Ref.at "qnext" t
/-- No thread (threads/thread.h, THREAD_NONE): an empty queue, the end
of a list, nothing picked. -/
def cNONE : Expr := .sym "THREAD_NONE" 0
def qheadAt (i : Expr) : Ref := Ref.at "qhead" i
def qtailAt (i : Expr) : Ref := Ref.at "qtail" i
def lkNext (q : Expr) : Ref := Ref.at "lk_next" q
def lkOwner (q : Expr) : Ref := Ref.at "lk_owner" q

/-- `q * NPRIO + p` -/
def idx (q p : Expr) : Expr := .add (.mul q (.lit NPRIO)) p

/-- The lock of queue `q` (local). -/
def acquire : Stmt :=
  Concurrency.CoreLock.acquire (lkNext (.var "q")) (lkOwner (.var "q")) "tk" "sv"
def release : Stmt := Concurrency.CoreLock.release (lkOwner (.var "q"))

/-- `runqueue_insert(t, p)`: append `t` to level `p` of queue `q`.
Lock held. -/
def insert : Stmt :=
  .seq (.assign "i" (idx (.var "q") (.var "p")))
  (.seq (.store (qnextOf (.var "t")) cNONE)
  (.seq (.load "hh" (qheadAt (.var "i")))
  (.seq (.ite (.eq (.var "hh") cNONE)
          (.store (qheadAt (.var "i")) (.var "t"))
          (.seq (.load "tl" (qtailAt (.var "i")))
                (.store (qnextOf (.var "tl")) (.var "t"))))
        (.store (qtailAt (.var "i")) (.var "t")))))

/-- `t = runqueue_take()`: pop the head of the lowest non-empty level
of queue `q` into `t`, or 0. Lock held. -/
def take : Stmt :=
  .seq (.assign "p" (.lit 0))
  (.seq (.assign "t" cNONE)
  (.seq (.«while» (.lt (.var "p") (.lit NPRIO))
          (.seq (.assign "i" (idx (.var "q") (.var "p")))
          (.seq (.load "t" (qheadAt (.var "i")))
                (.ite (.ne (.var "t") cNONE)
                  (.seq (.assign "lvl" (.var "p")) (.assign "p" (.lit NPRIO)))
                  (.assign "p" (.add (.var "p") (.lit 1)))))))
        (.ite (.ne (.var "t") cNONE)
          (.seq (.load "nx" (qnextOf (.var "t")))
                (.store (qheadAt (.var "i")) (.var "nx")))
          .skip)))

/-- `sched_enqueue(q, t, p)`: insert on queue `q` and make RUNNABLE,
under that queue's lock. In the test program `q` is any queue: the
caller's own, or the pinned queue it serves. -/
def enqueue : Stmt :=
  .seq (.call "corelock_acquire(RQ_LOCK(q))" acquire)
  (.seq (.call "runqueue_insert(q, t, p)" insert)
  (.seq (.store (stateOf (.var "t")) (.lit RUNNABLE))
        (.call "corelock_release(RQ_LOCK(q))" release)))

/-- `sched_pick(q)`: take from queue `q` and claim, under its lock. -/
def pick : Stmt :=
  .seq (.call "corelock_acquire(RQ_LOCK(q))" acquire)
  (.seq (.call "t = runqueue_take(q)" take)
  (.seq (.ite (.ne (.var "t") cNONE)
          (.cas "old" (stateOf (.var "t")) (.lit RUNNABLE) (.lit RUNNING))
          .skip)
        (.call "corelock_release(RQ_LOCK(q))" release)))

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "op" (.lit 2))
    (.seq (.ite (.eq (.var "op") (.lit 0))
        -- arrive: win the wake CAS, as the drainer of wakelist.lean does
        (.seq (.choose "t" (.lit NTHREADS))
        (.seq (.assign "t" (.add (.var "t") (.lit 1)))
        (.seq (.cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING))
              (.ite (.eq (.var "old") (.lit BLOCKED))
                (.assign "mode" (.lit 1))
                (.assign "mode" (.lit 0))))))
        -- pick from some queue and run
        (.seq (.choose "q" (.lit NQUEUES))
        (.seq pick
              (.ite (.ne (.var "t") cNONE)
                (.seq (.label "running")
                (.seq (.choose "b" (.lit 2))
                      (.ite (.eq (.var "b") (.lit 0))
                        (.assign "mode" (.lit 1))
                        (.seq (.store (stateOf (.var "t")) (.lit BLOCKED))
                              (.assign "mode" (.lit 0))))))
                (.assign "mode" (.lit 0))))))
      -- mode 1: enqueue t on some queue at a chosen level
      (.ite (.eq (.var "mode") (.lit 1))
        (.seq (.choose "p" (.lit NPRIO)) (.seq (.choose "q" (.lit NQUEUES)) enqueue))
        .skip)))

def prog : List Instr := compile test 0


/-- The flat form, so pcs can be named in the invariant. -/
theorem prog_eq : prog =
    [ .br .tt 73,                                                     -- 0
      .choose "op" (.lit 2),                                          -- 1
      .br (.eq (.var "op") (.lit 0)) 11,                              -- 2
      .choose "t" (.lit NTHREADS),                                    -- 3
      .assign "t" (.add (.var "t") (.lit 1)),                         -- 4
      .cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING),   -- 5
      .br (.eq (.var "old") (.lit BLOCKED)) 9,                        -- 6
      .assign "mode" (.lit 1),                                        -- 7
      .jmp 10,                                                        -- 8
      .assign "mode" (.lit 0),                                        -- 9
      .jmp 49,                                                        -- 10
      .choose "q" (.lit NQUEUES),                                       -- 11
      .prim "preempt_disable",                                        -- 12
      .fetchAdd "tk" (lkNext (.var "q")) (.lit 1),                    -- 13
      .load "sv" (lkOwner (.var "q")),                                -- 14
      .br (.ne (.var "sv") (.var "tk")) 19,                           -- 15
      .prim "pause",                                                  -- 16
      .load "sv" (lkOwner (.var "q")),                                -- 17
      .jmp 15,                                                        -- 18
      .assign "p" (.lit 0),                                           -- 19
      .assign "t" (.sym "THREAD_NONE" 0),                                           -- 20
      .br (.lt (.var "p") (.lit NPRIO)) 30,                           -- 21
      .assign "i" (idx (.var "q") (.var "p")),                        -- 22
      .load "t" (qheadAt (.var "i")),                                 -- 23
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 28,                               -- 24
      .assign "lvl" (.var "p"),                                       -- 25
      .assign "p" (.lit NPRIO),                                       -- 26
      .jmp 29,                                                        -- 27
      .assign "p" (.add (.var "p") (.lit 1)),                         -- 28
      .jmp 21,                                                        -- 29
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 34,                               -- 30
      .load "nx" (qnextOf (.var "t")),                                -- 31
      .store (qheadAt (.var "i")) (.var "nx"),                        -- 32
      .jmp 34,                                                        -- 33
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 37,                               -- 34
      .cas "old" (stateOf (.var "t")) (.lit RUNNABLE) (.lit RUNNING), -- 35
      .jmp 37,                                                        -- 36
      .fetchAdd "_" (lkOwner (.var "q")) (.lit 1),                    -- 37
      .prim "preempt_enable",                                         -- 38
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 48,                               -- 39
      .label "running",                                               -- 40
      .choose "b" (.lit 2),                                           -- 41
      .br (.eq (.var "b") (.lit 0)) 45,                               -- 42
      .assign "mode" (.lit 1),                                        -- 43
      .jmp 47,                                                        -- 44
      .store (stateOf (.var "t")) (.lit BLOCKED),                     -- 45
      .assign "mode" (.lit 0),                                        -- 46
      .jmp 49,                                                        -- 47
      .assign "mode" (.lit 0),                                        -- 48
      .br (.eq (.var "mode") (.lit 1)) 72,                            -- 49
      .choose "p" (.lit NPRIO),                                       -- 50
      .choose "q" (.lit NQUEUES),                                     -- 51
      .prim "preempt_disable",                                        -- 52
      .fetchAdd "tk" (lkNext (.var "q")) (.lit 1),                    -- 53
      .load "sv" (lkOwner (.var "q")),                                -- 54
      .br (.ne (.var "sv") (.var "tk")) 59,                           -- 55
      .prim "pause",                                                  -- 56
      .load "sv" (lkOwner (.var "q")),                                -- 57
      .jmp 55,                                                        -- 58
      .assign "i" (idx (.var "q") (.var "p")),                        -- 59
      .store (qnextOf (.var "t")) (.sym "THREAD_NONE" 0),                           -- 60
      .load "hh" (qheadAt (.var "i")),                                -- 61
      .br (.eq (.var "hh") (.sym "THREAD_NONE" 0)) 65,                              -- 62
      .store (qheadAt (.var "i")) (.var "t"),                         -- 63
      .jmp 67,                                                        -- 64
      .load "tl" (qtailAt (.var "i")),                                -- 65
      .store (qnextOf (.var "tl")) (.var "t"),                        -- 66
      .store (qtailAt (.var "i")) (.var "t"),                         -- 67
      .store (stateOf (.var "t")) (.lit RUNNABLE),                    -- 68
      .fetchAdd "_" (lkOwner (.var "q")) (.lit 1),                    -- 69
      .prim "preempt_enable",                                         -- 70
      .jmp 72,                                                        -- 71
      .jmp 0 ] := by                                                  -- 72
  decide

/-! ## Roles by pc -/

/-- Holds a ticket for lock `q`: from the fetch-add to the release. -/
def holding (c : Cpu) : Prop := (14 ≤ c.pc ∧ c.pc ≤ 37) ∨ (54 ≤ c.pc ∧ c.pc ≤ 69)
/-- `sv` was just read from `lk_owner[q]`. -/
def freshSv (c : Cpu) : Prop := c.pc = 15 ∨ c.pc = 18 ∨ c.pc = 55 ∨ c.pc = 58
/-- Inside the lock section of queue `q`. -/
def inCrit (c : Cpu) : Prop := (19 ≤ c.pc ∧ c.pc ≤ 37) ∨ (59 ≤ c.pc ∧ c.pc ≤ 69)

/-- Won the wake CAS for `τ`, not yet at the enqueue. -/
def arr (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 6 ∧ c.l "old" = BLOCKED) ∨ c.pc = 7 ∨ ((c.pc = 8 ∨ c.pc = 10) ∧ c.l "mode" = 1))
/-- Popped `τ` from a FIFO, not yet claimed. -/
def popped (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ τ ≠ 0 ∧ (c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 35)
/-- Claimed `τ` and running it, until the block store or the enqueue. -/
def run (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ τ ≠ 0 ∧ ((36 ≤ c.pc ∧ c.pc ≤ 43) ∨ ((c.pc = 44 ∨ c.pc = 47) ∧ c.l "mode" = 1) ∨ c.pc = 45)
/-- About to enqueue `τ`, from either path. -/
def pre (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ c.pc = 49 ∧ c.l "mode" = 1
/-- Inside `sched_enqueue(τ, p)`, up to and including the RUNNABLE store. -/
def enq (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ 50 ≤ c.pc ∧ c.pc ≤ 68
/-- `τ` belongs to CPU `c` and no FIFO owns it (except as `insDone`). -/
def own (c : Cpu) (τ : Nat) : Prop := arr c τ ∨ popped c τ ∨ run c τ ∨ pre c τ ∨ enq c τ
/-- `τ` is linked into FIFO `i` but not yet RUNNABLE. -/
def insDone (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ (c.pc = 64 ∨ c.pc = 67 ∨ c.pc = 68)
/-- FIFO `i`'s tail word is behind its chain: a head or link was just
written and the tail store is next. -/
def stale (c : Cpu) (i : Nat) : Prop := c.l "i" = i ∧ (c.pc = 64 ∨ c.pc = 67)

/-- The FIFO successor: the link word. -/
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

/-- What one CPU's locals satisfy at each pc, against the globals and
the FIFO witness. -/
def CpuOK (g : Store) (Q : Nat → List Nat) (c : Cpu) : Prop :=
  (c.pc = 4 → c.l "t" < NTHREADS) ∧
  ((5 ≤ c.pc ∧ c.pc ≤ 10) → 1 ≤ c.l "t") ∧
  ((c.pc = 49 ∧ c.l "mode" = 1) → c.l "t" ≠ 0) ∧
  ((50 ≤ c.pc ∧ c.pc ≤ 68) → c.l "t" ≠ 0) ∧
  ((40 ≤ c.pc ∧ c.pc ≤ 47) → c.l "t" ≠ 0) ∧
  ((c.pc = 21 ∨ c.pc = 29) → notFound g c ∨ found g c) ∧
  (c.pc = 22 → notFound g c ∧ c.l "p" < NPRIO) ∧
  (c.pc = 23 → notFound g c ∧ c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p") ∧
  ((c.pc = 24 ∨ c.pc = 25) → c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p" ∧
      g "qhead" (c.l "i") = c.l "t" ∧ emptyBelow g (c.l "q") (c.l "p")) ∧
  (c.pc = 25 → c.l "t" ≠ 0) ∧
  (c.pc = 26 → c.l "t" ≠ 0 ∧ c.l "lvl" = c.l "p" ∧ c.l "p" < NPRIO ∧
      c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧ g "qhead" (c.l "i") = c.l "t" ∧
      emptyBelow g (c.l "q") (c.l "lvl")) ∧
  (c.pc = 27 → found g c) ∧
  (c.pc = 28 → c.l "t" = 0 ∧ c.l "p" < NPRIO ∧ emptyBelow g (c.l "q") (c.l "p" + 1)) ∧
  (c.pc = 30 → c.l "t" = 0 ∨ found g c) ∧
  (c.pc = 31 → found g c) ∧
  (c.pc = 32 → found g c ∧ c.l "nx" = g "qnext" (c.l "t")) ∧
  (c.pc = 36 → c.l "old" = RUNNABLE) ∧
  ((51 ≤ c.pc ∧ c.pc ≤ 68) → c.l "p" < NPRIO) ∧
  ((60 ≤ c.pc ∧ c.pc ≤ 68) → c.l "i" = c.l "q" * NPRIO + c.l "p") ∧
  ((61 ≤ c.pc ∧ c.pc ≤ 68) → g "qnext" (c.l "t") = 0) ∧
  (c.pc = 62 → c.l "hh" = g "qhead" (c.l "i")) ∧
  (c.pc = 63 → g "qhead" (c.l "i") = 0) ∧
  ((c.pc = 65 ∨ c.pc = 66) → g "qhead" (c.l "i") ≠ 0) ∧
  (c.pc = 66 → c.l "tl" = g "qtail" (c.l "i")) ∧
  ((c.pc = 64 ∨ c.pc = 67 ∨ c.pc = 68) → (Q (c.l "i")).getLast? = some (c.l "t")) ∧
  ((c.pc = 33 ∨ c.pc = 35) → c.l "t" ≠ 0) ∧
  (c.pc = 20 → c.l "p" = 0)

theorem CpuOK.t4 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 4 → c.l "t" < NTHREADS) := by
  unfold CpuOK at h; exact h.1
theorem CpuOK.t5 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((5 ≤ c.pc ∧ c.pc ≤ 10) → 1 ≤ c.l "t") := by
  unfold CpuOK at h; exact h.2.1
theorem CpuOK.t49 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((c.pc = 49 ∧ c.l "mode" = 1) → c.l "t" ≠ 0) := by
  unfold CpuOK at h; exact h.2.2.1
theorem CpuOK.tEnq {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((50 ≤ c.pc ∧ c.pc ≤ 68) → c.l "t" ≠ 0) := by
  unfold CpuOK at h; exact h.2.2.2.1
theorem CpuOK.tRun {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((40 ≤ c.pc ∧ c.pc ≤ 47) → c.l "t" ≠ 0) := by
  unfold CpuOK at h; exact h.2.2.2.2.1
theorem CpuOK.s21 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((c.pc = 21 ∨ c.pc = 29) → notFound g c ∨ found g c) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.1
theorem CpuOK.s22 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 22 → notFound g c ∧ c.l "p" < NPRIO) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.1
theorem CpuOK.s23 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 23 → notFound g c ∧ c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p") := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.1
theorem CpuOK.s24 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((c.pc = 24 ∨ c.pc = 25) → c.l "p" < NPRIO ∧ c.l "i" = c.l "q" * NPRIO + c.l "p" ∧
      g "qhead" (c.l "i") = c.l "t" ∧ emptyBelow g (c.l "q") (c.l "p")) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.1
theorem CpuOK.s25 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 25 → c.l "t" ≠ 0) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.s26 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 26 → c.l "t" ≠ 0 ∧ c.l "lvl" = c.l "p" ∧ c.l "p" < NPRIO ∧
      c.l "i" = c.l "q" * NPRIO + c.l "lvl" ∧ g "qhead" (c.l "i") = c.l "t" ∧
      emptyBelow g (c.l "q") (c.l "lvl")) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.s27 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 27 → found g c) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.s28 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 28 → c.l "t" = 0 ∧ c.l "p" < NPRIO ∧ emptyBelow g (c.l "q") (c.l "p" + 1)) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.s30 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 30 → c.l "t" = 0 ∨ found g c) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.s31 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 31 → found g c) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.s32 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 32 → found g c ∧ c.l "nx" = g "qnext" (c.l "t")) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.old36 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 36 → c.l "old" = RUNNABLE) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.pIns {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((51 ≤ c.pc ∧ c.pc ≤ 68) → c.l "p" < NPRIO) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.iIns {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((60 ≤ c.pc ∧ c.pc ≤ 68) → c.l "i" = c.l "q" * NPRIO + c.l "p") := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.next0 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((61 ≤ c.pc ∧ c.pc ≤ 68) → g "qnext" (c.l "t") = 0) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.hh62 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 62 → c.l "hh" = g "qhead" (c.l "i")) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.head63 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 63 → g "qhead" (c.l "i") = 0) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.head65 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((c.pc = 65 ∨ c.pc = 66) → g "qhead" (c.l "i") ≠ 0) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.tl66 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 66 → c.l "tl" = g "qtail" (c.l "i")) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.last {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((c.pc = 64 ∨ c.pc = 67 ∨ c.pc = 68) → (Q (c.l "i")).getLast? = some (c.l "t")) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.tPop {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    ((c.pc = 33 ∨ c.pc = 35) → c.l "t" ≠ 0) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.p20 {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c) :
    (c.pc = 20 → c.l "p" = 0) := by
  unfold CpuOK at h; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The state word by ownership phase. -/
def RoleOK (g : Store) (c : Cpu) : Prop :=
  (∀ τ, arr c τ → g "state" τ = WAKING) ∧
  (∀ τ, popped c τ → g "state" τ = RUNNABLE) ∧
  (∀ τ, run c τ → g "state" τ = RUNNING) ∧
  (∀ τ, pre c τ ∨ enq c τ → g "state" τ = WAKING ∨ g "state" τ = RUNNING)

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

/-- The FIFO witness `Q`, indexed by `q * NPRIO + p`, describes the
state. -/
structure QOK (s : Sys n) (Q : Nat → List Nat) : Prop where
  chain : ∀ i, Chain (Nxt s) (s.g "qhead" i) (Q i)
  nodup : ∀ i, (Q i).Nodup
  disj  : ∀ i i' τ, τ ∈ Q i → τ ∈ Q i' → i = i'
  tail  : ∀ i a, (Q i).getLast? = some a → (∀ c, ¬ stale (s.cpu c) i) → s.g "qtail" i = a
  memS  : ∀ i τ, τ ∈ Q i → (∀ c, ¬ insDone (s.cpu c) τ) →
            s.g "state" τ = RUNNABLE ∧ ∀ c, ¬ own (s.cpu c) τ
  runQ  : ∀ τ, s.g "state" τ = RUNNABLE → (∃ i, τ ∈ Q i) ∨ ∃ c, popped (s.cpu c) τ
  ownNQ : ∀ c τ i, own (s.cpu c) τ → ¬ insDone (s.cpu c) τ → τ ∉ Q i
  cpus  : ∀ c, CpuOK s.g Q (s.cpu c)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  lock  : LockInv s
  roles : ∀ c, RoleOK s.g (s.cpu c)
  actO  : ∀ τ, s.g "state" τ = WAKING ∨ s.g "state" τ = RUNNING → ∃ c, own (s.cpu c) τ
  ownU  : ∀ c c' τ, own (s.cpu c) τ → own (s.cpu c') τ → c = c'
  q     : ∃ Q : Nat → List Nat, QOK s Q

/-! ## Facts simp needs -/

@[simp] theorem l_op_t : ("op" = "t") = False := by decide
@[simp] theorem l_op_old : ("op" = "old") = False := by decide
@[simp] theorem l_op_mode : ("op" = "mode") = False := by decide
@[simp] theorem l_op_q : ("op" = "q") = False := by decide
@[simp] theorem l_op_tk : ("op" = "tk") = False := by decide
@[simp] theorem l_op_sv : ("op" = "sv") = False := by decide
@[simp] theorem l_op_p : ("op" = "p") = False := by decide
@[simp] theorem l_op_i : ("op" = "i") = False := by decide
@[simp] theorem l_op_lvl : ("op" = "lvl") = False := by decide
@[simp] theorem l_op_nx : ("op" = "nx") = False := by decide
@[simp] theorem l_op_b : ("op" = "b") = False := by decide
@[simp] theorem l_op_hh : ("op" = "hh") = False := by decide
@[simp] theorem l_op_tl : ("op" = "tl") = False := by decide
@[simp] theorem l_t_op : ("t" = "op") = False := by decide
@[simp] theorem l_t_old : ("t" = "old") = False := by decide
@[simp] theorem l_t_mode : ("t" = "mode") = False := by decide
@[simp] theorem l_t_q : ("t" = "q") = False := by decide
@[simp] theorem l_t_tk : ("t" = "tk") = False := by decide
@[simp] theorem l_t_sv : ("t" = "sv") = False := by decide
@[simp] theorem l_t_p : ("t" = "p") = False := by decide
@[simp] theorem l_t_i : ("t" = "i") = False := by decide
@[simp] theorem l_t_lvl : ("t" = "lvl") = False := by decide
@[simp] theorem l_t_nx : ("t" = "nx") = False := by decide
@[simp] theorem l_t_b : ("t" = "b") = False := by decide
@[simp] theorem l_t_hh : ("t" = "hh") = False := by decide
@[simp] theorem l_t_tl : ("t" = "tl") = False := by decide
@[simp] theorem l_old_op : ("old" = "op") = False := by decide
@[simp] theorem l_old_t : ("old" = "t") = False := by decide
@[simp] theorem l_old_mode : ("old" = "mode") = False := by decide
@[simp] theorem l_old_q : ("old" = "q") = False := by decide
@[simp] theorem l_old_tk : ("old" = "tk") = False := by decide
@[simp] theorem l_old_sv : ("old" = "sv") = False := by decide
@[simp] theorem l_old_p : ("old" = "p") = False := by decide
@[simp] theorem l_old_i : ("old" = "i") = False := by decide
@[simp] theorem l_old_lvl : ("old" = "lvl") = False := by decide
@[simp] theorem l_old_nx : ("old" = "nx") = False := by decide
@[simp] theorem l_old_b : ("old" = "b") = False := by decide
@[simp] theorem l_old_hh : ("old" = "hh") = False := by decide
@[simp] theorem l_old_tl : ("old" = "tl") = False := by decide
@[simp] theorem l_mode_op : ("mode" = "op") = False := by decide
@[simp] theorem l_mode_t : ("mode" = "t") = False := by decide
@[simp] theorem l_mode_old : ("mode" = "old") = False := by decide
@[simp] theorem l_mode_q : ("mode" = "q") = False := by decide
@[simp] theorem l_mode_tk : ("mode" = "tk") = False := by decide
@[simp] theorem l_mode_sv : ("mode" = "sv") = False := by decide
@[simp] theorem l_mode_p : ("mode" = "p") = False := by decide
@[simp] theorem l_mode_i : ("mode" = "i") = False := by decide
@[simp] theorem l_mode_lvl : ("mode" = "lvl") = False := by decide
@[simp] theorem l_mode_nx : ("mode" = "nx") = False := by decide
@[simp] theorem l_mode_b : ("mode" = "b") = False := by decide
@[simp] theorem l_mode_hh : ("mode" = "hh") = False := by decide
@[simp] theorem l_mode_tl : ("mode" = "tl") = False := by decide
@[simp] theorem l_q_op : ("q" = "op") = False := by decide
@[simp] theorem l_q_t : ("q" = "t") = False := by decide
@[simp] theorem l_q_old : ("q" = "old") = False := by decide
@[simp] theorem l_q_mode : ("q" = "mode") = False := by decide
@[simp] theorem l_q_tk : ("q" = "tk") = False := by decide
@[simp] theorem l_q_sv : ("q" = "sv") = False := by decide
@[simp] theorem l_q_p : ("q" = "p") = False := by decide
@[simp] theorem l_q_i : ("q" = "i") = False := by decide
@[simp] theorem l_q_lvl : ("q" = "lvl") = False := by decide
@[simp] theorem l_q_nx : ("q" = "nx") = False := by decide
@[simp] theorem l_q_b : ("q" = "b") = False := by decide
@[simp] theorem l_q_hh : ("q" = "hh") = False := by decide
@[simp] theorem l_q_tl : ("q" = "tl") = False := by decide
@[simp] theorem l_tk_op : ("tk" = "op") = False := by decide
@[simp] theorem l_tk_t : ("tk" = "t") = False := by decide
@[simp] theorem l_tk_old : ("tk" = "old") = False := by decide
@[simp] theorem l_tk_mode : ("tk" = "mode") = False := by decide
@[simp] theorem l_tk_q : ("tk" = "q") = False := by decide
@[simp] theorem l_tk_sv : ("tk" = "sv") = False := by decide
@[simp] theorem l_tk_p : ("tk" = "p") = False := by decide
@[simp] theorem l_tk_i : ("tk" = "i") = False := by decide
@[simp] theorem l_tk_lvl : ("tk" = "lvl") = False := by decide
@[simp] theorem l_tk_nx : ("tk" = "nx") = False := by decide
@[simp] theorem l_tk_b : ("tk" = "b") = False := by decide
@[simp] theorem l_tk_hh : ("tk" = "hh") = False := by decide
@[simp] theorem l_tk_tl : ("tk" = "tl") = False := by decide
@[simp] theorem l_sv_op : ("sv" = "op") = False := by decide
@[simp] theorem l_sv_t : ("sv" = "t") = False := by decide
@[simp] theorem l_sv_old : ("sv" = "old") = False := by decide
@[simp] theorem l_sv_mode : ("sv" = "mode") = False := by decide
@[simp] theorem l_sv_q : ("sv" = "q") = False := by decide
@[simp] theorem l_sv_tk : ("sv" = "tk") = False := by decide
@[simp] theorem l_sv_p : ("sv" = "p") = False := by decide
@[simp] theorem l_sv_i : ("sv" = "i") = False := by decide
@[simp] theorem l_sv_lvl : ("sv" = "lvl") = False := by decide
@[simp] theorem l_sv_nx : ("sv" = "nx") = False := by decide
@[simp] theorem l_sv_b : ("sv" = "b") = False := by decide
@[simp] theorem l_sv_hh : ("sv" = "hh") = False := by decide
@[simp] theorem l_sv_tl : ("sv" = "tl") = False := by decide
@[simp] theorem l_p_op : ("p" = "op") = False := by decide
@[simp] theorem l_p_t : ("p" = "t") = False := by decide
@[simp] theorem l_p_old : ("p" = "old") = False := by decide
@[simp] theorem l_p_mode : ("p" = "mode") = False := by decide
@[simp] theorem l_p_q : ("p" = "q") = False := by decide
@[simp] theorem l_p_tk : ("p" = "tk") = False := by decide
@[simp] theorem l_p_sv : ("p" = "sv") = False := by decide
@[simp] theorem l_p_i : ("p" = "i") = False := by decide
@[simp] theorem l_p_lvl : ("p" = "lvl") = False := by decide
@[simp] theorem l_p_nx : ("p" = "nx") = False := by decide
@[simp] theorem l_p_b : ("p" = "b") = False := by decide
@[simp] theorem l_p_hh : ("p" = "hh") = False := by decide
@[simp] theorem l_p_tl : ("p" = "tl") = False := by decide
@[simp] theorem l_i_op : ("i" = "op") = False := by decide
@[simp] theorem l_i_t : ("i" = "t") = False := by decide
@[simp] theorem l_i_old : ("i" = "old") = False := by decide
@[simp] theorem l_i_mode : ("i" = "mode") = False := by decide
@[simp] theorem l_i_q : ("i" = "q") = False := by decide
@[simp] theorem l_i_tk : ("i" = "tk") = False := by decide
@[simp] theorem l_i_sv : ("i" = "sv") = False := by decide
@[simp] theorem l_i_p : ("i" = "p") = False := by decide
@[simp] theorem l_i_lvl : ("i" = "lvl") = False := by decide
@[simp] theorem l_i_nx : ("i" = "nx") = False := by decide
@[simp] theorem l_i_b : ("i" = "b") = False := by decide
@[simp] theorem l_i_hh : ("i" = "hh") = False := by decide
@[simp] theorem l_i_tl : ("i" = "tl") = False := by decide
@[simp] theorem l_lvl_op : ("lvl" = "op") = False := by decide
@[simp] theorem l_lvl_t : ("lvl" = "t") = False := by decide
@[simp] theorem l_lvl_old : ("lvl" = "old") = False := by decide
@[simp] theorem l_lvl_mode : ("lvl" = "mode") = False := by decide
@[simp] theorem l_lvl_q : ("lvl" = "q") = False := by decide
@[simp] theorem l_lvl_tk : ("lvl" = "tk") = False := by decide
@[simp] theorem l_lvl_sv : ("lvl" = "sv") = False := by decide
@[simp] theorem l_lvl_p : ("lvl" = "p") = False := by decide
@[simp] theorem l_lvl_i : ("lvl" = "i") = False := by decide
@[simp] theorem l_lvl_nx : ("lvl" = "nx") = False := by decide
@[simp] theorem l_lvl_b : ("lvl" = "b") = False := by decide
@[simp] theorem l_lvl_hh : ("lvl" = "hh") = False := by decide
@[simp] theorem l_lvl_tl : ("lvl" = "tl") = False := by decide
@[simp] theorem l_nx_op : ("nx" = "op") = False := by decide
@[simp] theorem l_nx_t : ("nx" = "t") = False := by decide
@[simp] theorem l_nx_old : ("nx" = "old") = False := by decide
@[simp] theorem l_nx_mode : ("nx" = "mode") = False := by decide
@[simp] theorem l_nx_q : ("nx" = "q") = False := by decide
@[simp] theorem l_nx_tk : ("nx" = "tk") = False := by decide
@[simp] theorem l_nx_sv : ("nx" = "sv") = False := by decide
@[simp] theorem l_nx_p : ("nx" = "p") = False := by decide
@[simp] theorem l_nx_i : ("nx" = "i") = False := by decide
@[simp] theorem l_nx_lvl : ("nx" = "lvl") = False := by decide
@[simp] theorem l_nx_b : ("nx" = "b") = False := by decide
@[simp] theorem l_nx_hh : ("nx" = "hh") = False := by decide
@[simp] theorem l_nx_tl : ("nx" = "tl") = False := by decide
@[simp] theorem l_b_op : ("b" = "op") = False := by decide
@[simp] theorem l_b_t : ("b" = "t") = False := by decide
@[simp] theorem l_b_old : ("b" = "old") = False := by decide
@[simp] theorem l_b_mode : ("b" = "mode") = False := by decide
@[simp] theorem l_b_q : ("b" = "q") = False := by decide
@[simp] theorem l_b_tk : ("b" = "tk") = False := by decide
@[simp] theorem l_b_sv : ("b" = "sv") = False := by decide
@[simp] theorem l_b_p : ("b" = "p") = False := by decide
@[simp] theorem l_b_i : ("b" = "i") = False := by decide
@[simp] theorem l_b_lvl : ("b" = "lvl") = False := by decide
@[simp] theorem l_b_nx : ("b" = "nx") = False := by decide
@[simp] theorem l_b_hh : ("b" = "hh") = False := by decide
@[simp] theorem l_b_tl : ("b" = "tl") = False := by decide
@[simp] theorem l_hh_op : ("hh" = "op") = False := by decide
@[simp] theorem l_hh_t : ("hh" = "t") = False := by decide
@[simp] theorem l_hh_old : ("hh" = "old") = False := by decide
@[simp] theorem l_hh_mode : ("hh" = "mode") = False := by decide
@[simp] theorem l_hh_q : ("hh" = "q") = False := by decide
@[simp] theorem l_hh_tk : ("hh" = "tk") = False := by decide
@[simp] theorem l_hh_sv : ("hh" = "sv") = False := by decide
@[simp] theorem l_hh_p : ("hh" = "p") = False := by decide
@[simp] theorem l_hh_i : ("hh" = "i") = False := by decide
@[simp] theorem l_hh_lvl : ("hh" = "lvl") = False := by decide
@[simp] theorem l_hh_nx : ("hh" = "nx") = False := by decide
@[simp] theorem l_hh_b : ("hh" = "b") = False := by decide
@[simp] theorem l_hh_tl : ("hh" = "tl") = False := by decide
@[simp] theorem l_tl_op : ("tl" = "op") = False := by decide
@[simp] theorem l_tl_t : ("tl" = "t") = False := by decide
@[simp] theorem l_tl_old : ("tl" = "old") = False := by decide
@[simp] theorem l_tl_mode : ("tl" = "mode") = False := by decide
@[simp] theorem l_tl_q : ("tl" = "q") = False := by decide
@[simp] theorem l_tl_tk : ("tl" = "tk") = False := by decide
@[simp] theorem l_tl_sv : ("tl" = "sv") = False := by decide
@[simp] theorem l_tl_p : ("tl" = "p") = False := by decide
@[simp] theorem l_tl_i : ("tl" = "i") = False := by decide
@[simp] theorem l_tl_lvl : ("tl" = "lvl") = False := by decide
@[simp] theorem l_tl_nx : ("tl" = "nx") = False := by decide
@[simp] theorem l_tl_b : ("tl" = "b") = False := by decide
@[simp] theorem l_tl_hh : ("tl" = "hh") = False := by decide
@[simp] theorem g_state_qnext : ("state" = "qnext") = False := by decide
@[simp] theorem g_state_qhead : ("state" = "qhead") = False := by decide
@[simp] theorem g_state_qtail : ("state" = "qtail") = False := by decide
@[simp] theorem g_state_lk_next : ("state" = "lk_next") = False := by decide
@[simp] theorem g_state_lk_owner : ("state" = "lk_owner") = False := by decide
@[simp] theorem g_qnext_state : ("qnext" = "state") = False := by decide
@[simp] theorem g_qnext_qhead : ("qnext" = "qhead") = False := by decide
@[simp] theorem g_qnext_qtail : ("qnext" = "qtail") = False := by decide
@[simp] theorem g_qnext_lk_next : ("qnext" = "lk_next") = False := by decide
@[simp] theorem g_qnext_lk_owner : ("qnext" = "lk_owner") = False := by decide
@[simp] theorem g_qhead_state : ("qhead" = "state") = False := by decide
@[simp] theorem g_qhead_qnext : ("qhead" = "qnext") = False := by decide
@[simp] theorem g_qhead_qtail : ("qhead" = "qtail") = False := by decide
@[simp] theorem g_qhead_lk_next : ("qhead" = "lk_next") = False := by decide
@[simp] theorem g_qhead_lk_owner : ("qhead" = "lk_owner") = False := by decide
@[simp] theorem g_qtail_state : ("qtail" = "state") = False := by decide
@[simp] theorem g_qtail_qnext : ("qtail" = "qnext") = False := by decide
@[simp] theorem g_qtail_qhead : ("qtail" = "qhead") = False := by decide
@[simp] theorem g_qtail_lk_next : ("qtail" = "lk_next") = False := by decide
@[simp] theorem g_qtail_lk_owner : ("qtail" = "lk_owner") = False := by decide
@[simp] theorem g_lk_next_state : ("lk_next" = "state") = False := by decide
@[simp] theorem g_lk_next_qnext : ("lk_next" = "qnext") = False := by decide
@[simp] theorem g_lk_next_qhead : ("lk_next" = "qhead") = False := by decide
@[simp] theorem g_lk_next_qtail : ("lk_next" = "qtail") = False := by decide
@[simp] theorem g_lk_next_lk_owner : ("lk_next" = "lk_owner") = False := by decide
@[simp] theorem g_lk_owner_state : ("lk_owner" = "state") = False := by decide
@[simp] theorem g_lk_owner_qnext : ("lk_owner" = "qnext") = False := by decide
@[simp] theorem g_lk_owner_qhead : ("lk_owner" = "qhead") = False := by decide
@[simp] theorem g_lk_owner_qtail : ("lk_owner" = "qtail") = False := by decide
@[simp] theorem g_lk_owner_lk_next : ("lk_owner" = "lk_next") = False := by decide

theorem NPRIO_pos : 0 < NPRIO := by decide

/-- Indices of distinct (queue, level) pairs are distinct. -/
theorem idx_inj {q p q' p' : Nat} (hp : p < NPRIO) (hp' : p' < NPRIO)
    (h : q * NPRIO + p = q' * NPRIO + p') : q = q' ∧ p = p' := by
  unfold NPRIO at *; omega

theorem own_t {c : Cpu} {τ : Nat} (h : own c τ) : c.l "t" = τ := by
  unfold own arr popped run pre enq at h
  rcases h with h | h | h | h | h <;> exact h.1

theorem own_pc {c : Cpu} {τ : Nat} (h : own c τ) :
    c.pc = 6 ∨ c.pc = 7 ∨ c.pc = 8 ∨ c.pc = 10 ∨ (33 ≤ c.pc ∧ c.pc ≤ 45) ∨ c.pc = 47 ∨
    (49 ≤ c.pc ∧ c.pc ≤ 68) := by
  unfold own arr popped run pre enq at h; omega

theorem insDone_own {c : Cpu} {τ : Nat} (h : insDone c τ) : own c τ :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by unfold insDone at h; omega, by unfold insDone at h; omega⟩)))

theorem holding_of_inCrit {c : Cpu} (h : inCrit c) : holding c := by
  unfold inCrit holding at *; omega

/-- Mutual exclusion per queue, from the lock invariant. -/
theorem LockInv.mutex {s : Sys n} (h : LockInv s) (c c' : Fin n)
    (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hq : (s.cpu c).l "q" = (s.cpu c').l "q") : c = c' := by
  by_cases hne : c = c'
  · exact hne
  · have h1 := (h.2.1 c).2.2 hc
    have h2 := (h.2.1 c').2.2 hc'
    have := h.2.2 c c' hne (holding_of_inCrit hc) (holding_of_inCrit hc') hq
    rw [hq] at h1
    exact absurd (h1.trans h2.symm) this


/-! ## Frame lemmas -/

theorem emptyBelow_congr {g g' : Store} {q m : Nat} (hm : m ≤ NPRIO)
    (hh : ∀ p', p' < NPRIO → g' "qhead" (q * NPRIO + p') = g "qhead" (q * NPRIO + p')) :
    emptyBelow g' q m ↔ emptyBelow g q m := by
  unfold emptyBelow
  constructor <;> intro h p' hp' <;> have := h p' hp'
  · rwa [hh p' (by omega)] at this
  · rwa [hh p' (by omega)]

theorem emptyBelow_succ {g : Store} {q p : Nat} (h : emptyBelow g q p)
    (h0 : g "qhead" (q * NPRIO + p) = 0) : emptyBelow g q (p + 1) := by
  intro p' hp'
  by_cases e : p' = p
  · subst e; exact h0
  · exact h p' (by omega)

/-- The pcs at which `CpuOK` reads a queue head, tail, or link. -/
def refsHead (c : Cpu) : Prop := (21 ≤ c.pc ∧ c.pc ≤ 32) ∨ (61 ≤ c.pc ∧ c.pc ≤ 68)
def refsTail (c : Cpu) : Prop := c.pc = 66
def refsNext (c : Cpu) : Prop := c.pc = 32 ∨ (61 ≤ c.pc ∧ c.pc ≤ 68)

theorem refsHead_inCrit {c : Cpu} (h : refsHead c) : inCrit c := by unfold refsHead inCrit at *; omega
theorem refsTail_inCrit {c : Cpu} (h : refsTail c) : inCrit c := by unfold refsTail inCrit at *; omega
theorem refsNext_inCrit {c : Cpu} (h : refsNext c) : inCrit c := by unfold refsNext inCrit at *; omega

/-- `CpuOK` survives a change of globals that leaves this CPU's own
queue's heads and tails, and its own thread's link, alone. -/
theorem CpuOK.congr {g g' : Store} {Q : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c)
    (hhead : refsHead c → ∀ p', p' < NPRIO →
       g' "qhead" (c.l "q" * NPRIO + p') = g "qhead" (c.l "q" * NPRIO + p'))
    (htail : refsTail c → ∀ p', p' < NPRIO →
       g' "qtail" (c.l "q" * NPRIO + p') = g "qtail" (c.l "q" * NPRIO + p'))
    (hnext : refsNext c → g' "qnext" (c.l "t") = g "qnext" (c.l "t")) :
    CpuOK g' Q c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
          h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := h
  have hf : refsHead c → (found g' c ↔ found g c) := by
    intro hr; unfold found
    have hh := hhead hr
    constructor <;> rintro ⟨a1, a2, a3, a4, a5, a6⟩ <;> refine ⟨a1, a2, a3, a4, ?_, ?_⟩
    · rw [a4] at a5 ⊢; rw [← hh _ a3]; exact a5
    · exact (emptyBelow_congr (by omega) hh).1 a6
    · rw [a4] at a5 ⊢; rw [hh _ a3]; exact a5
    · exact (emptyBelow_congr (by omega) hh).2 a6
  have hnf : refsHead c → (notFound g' c ↔ notFound g c) := by
    intro hr; unfold notFound
    have hh := hhead hr
    constructor <;> rintro ⟨a1, a2, a3⟩ <;> refine ⟨a1, a2, ?_⟩
    · exact (emptyBelow_congr a2 hh).1 a3
    · exact (emptyBelow_congr a2 hh).2 a3
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, h10, ?_, ?_, ?_, ?_, ?_, ?_, h17, h18, h19,
          ?_, ?_, ?_, ?_, ?_, h25, h26, h27⟩
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    rcases h6 hp with a | a
    · exact Or.inl ((hnf hr).2 a)
    · exact Or.inr ((hf hr).2 a)
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    exact ⟨(hnf hr).2 (h7 hp).1, (h7 hp).2⟩
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    exact ⟨(hnf hr).2 (h8 hp).1, (h8 hp).2⟩
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    obtain ⟨a1, a2, a3, a4⟩ := h9 hp
    refine ⟨a1, a2, ?_, (emptyBelow_congr (by omega) (hhead hr)).2 a4⟩
    rw [a2] at a3 ⊢; rw [hhead hr _ a1]; exact a3
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h11 hp
    refine ⟨a1, a2, a3, a4, ?_, (emptyBelow_congr (by omega) (hhead hr)).2 a6⟩
    rw [a4] at a5 ⊢; rw [hhead hr _ (by omega)]; exact a5
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    exact (hf hr).2 (h12 hp)
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    obtain ⟨a1, a2, a3⟩ := h13 hp
    exact ⟨a1, a2, (emptyBelow_congr (by omega) (hhead hr)).2 a3⟩
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    rcases h14 hp with a | a
    · exact Or.inl a
    · exact Or.inr ((hf hr).2 a)
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    exact (hf hr).2 (h15 hp)
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    have hn : refsNext c := by unfold refsNext; omega
    exact ⟨(hf hr).2 (h16 hp).1, by rw [hnext hn]; exact (h16 hp).2⟩
  · intro hp; have hn : refsNext c := by unfold refsNext; omega
    rw [hnext hn]; exact h20 hp
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    rw [h19 (by omega), hhead hr _ (h18 (by omega))]; rw [← h19 (by omega)]; exact h21 hp
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    rw [h19 (by omega), hhead hr _ (h18 (by omega))]; rw [← h19 (by omega)]; exact h22 hp
  · intro hp; have hr : refsHead c := by unfold refsHead; omega
    rw [h19 (by omega), hhead hr _ (h18 (by omega))]; rw [← h19 (by omega)]; exact h23 hp
  · intro hp; have hr : refsTail c := by unfold refsTail; omega
    rw [h19 (by omega), htail hr _ (h18 (by omega))]; rw [← h19 (by omega)]; exact h24 hp

/-- `RoleOK` survives a change of state words of threads this CPU does
not own. -/
theorem RoleOK.congr {g g' : Store} {c : Cpu} (h : RoleOK g c)
    (hs : ∀ τ, own c τ → g' "state" τ = g "state" τ) : RoleOK g' c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun τ ha => ?_, fun τ hp => ?_, fun τ hr => ?_, fun τ hp => ?_⟩
  · rw [hs τ (Or.inl ha)]; exact h1 τ ha
  · rw [hs τ (Or.inr (Or.inl hp))]; exact h2 τ hp
  · rw [hs τ (Or.inr (Or.inr (Or.inl hr)))]; exact h3 τ hr
  · have ho : own c τ := by
      rcases hp with hp | hp
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))
    rw [hs τ ho]; exact h4 τ hp

theorem ids_upd {s : Sys n} (k : Fin n) (c' : Cpu) (h : ∀ c, (s.cpu c).id = c.val)
    (hid : c'.id = (s.cpu k).id) : ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_apply, hid, h]
  · simp [upd_apply, hck, h]

/-- The lock invariant survives a step that leaves the lock words alone
and keeps `k`'s ticket, if any. -/
theorem LockInv.local {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (h : LockInv s)
    (hg : ∀ q, g' "lk_owner" q = s.g "lk_owner" q ∧ g' "lk_next" q = s.g "lk_next" q)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "q")) (s.g "lk_next" (c'.l "q")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "q" = (s.cpu k).l "q") :
    LockInv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hq => ?_⟩
  · show g' "lk_owner" q ≤ g' "lk_next" q
    rw [(hg q).1, (hg q).2]; exact h1 q
  · by_cases hck : c = k
    · subst hck; show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
      simp only [upd_same, (hg _).1, (hg _).2]; exact hlk
    · show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
      simp only [upd_ne _ _ _ _ hck, (hg _).1, (hg _).2]; exact h2 c
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc
      rw [htk]; exact h3 _ c'' hne hk hc'' (hqq ▸ hq)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc''
      rw [htk]; exact h3 c _ hne hc hk (hqq ▸ hq)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      exact h3 c c'' hne hc hc'' hq

theorem Nxt_cpu {s : Sys n} {f : Fin n → Cpu} (a b : Nat) :
    Nxt { s with g := s.g, cpu := f } a b ↔ Nxt s a b := Iff.rfl

/-- The FIFO facts survive a step that changes only CPU `k`, if `k`'s
roles are unchanged. -/
theorem QOK.local {s : Sys n} {Q : Nat → List Nat} (k : Fin n) (c' : Cpu) (h : QOK s Q)
    (hown : ∀ τ, own c' τ ↔ own (s.cpu k) τ)
    (hpop : ∀ τ, popped c' τ ↔ popped (s.cpu k) τ)
    (hins : ∀ τ, insDone c' τ ↔ insDone (s.cpu k) τ)
    (hstale : ∀ i, stale c' i ↔ stale (s.cpu k) i)
    (hcpu : CpuOK s.g Q c') :
    QOK { s with cpu := upd s.cpu k c' } Q where
  chain := fun i => (h.chain i).congr_on fun a _ b => (Nxt_cpu a b).symm
  nodup := h.nodup
  disj := h.disj
  tail := fun i a hl hns => by
    refine h.tail i a hl fun c hs => ?_
    by_cases hck : c = k
    · subst hck; exact hns c (by simp only [upd_same]; exact (hstale i).2 hs)
    · exact hns c (by simp only [upd_ne _ _ _ _ hck]; exact hs)
  memS := fun i τ hm hni => by
    have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
      by_cases hck : c = k
      · subst hck; exact hni c (by simp only [upd_same]; exact (hins τ).2 hc)
      · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
    obtain ⟨hs, hno⟩ := h.memS i τ hm hni'
    refine ⟨hs, fun c hc => ?_⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact hno c ((hown τ).1 hc)
    · simp only [upd_ne _ _ _ _ hck] at hc; exact hno c hc
  runQ := fun τ hs => by
    rcases h.runQ τ hs with hm | ⟨c, hc⟩
    · exact Or.inl hm
    · refine Or.inr ⟨c, ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [upd_same]; exact (hpop τ).2 hc
      · simp only [upd_ne _ _ _ _ hck]; exact hc
  ownNQ := fun c τ i ho hni => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at ho hni
      exact h.ownNQ c τ i ((hown τ).1 ho) (fun hi => hni ((hins τ).2 hi))
    · simp only [upd_ne _ _ _ _ hck] at ho hni; exact h.ownNQ c τ i ho hni
  cpus := fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hcpu
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpus c

/-- A step that changes only CPU `k`, leaving the globals alone and
`k`'s roles as they were. -/
theorem Inv.local {s : Sys n} (k : Fin n) (c' : Cpu) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hown : ∀ τ, own c' τ ↔ own (s.cpu k) τ)
    (hpop : ∀ τ, popped c' τ ↔ popped (s.cpu k) τ)
    (hins : ∀ τ, insDone c' τ ↔ insDone (s.cpu k) τ)
    (hstale : ∀ i, stale c' i ↔ stale (s.cpu k) i)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "q")) (s.g "lk_next" (c'.l "q")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "q" = (s.cpu k).l "q")
    (hrole : RoleOK s.g c')
    (hcpu : ∀ Q, CpuOK s.g Q (s.cpu k) → CpuOK s.g Q c') :
    Inv { s with cpu := upd s.cpu k c' } := by
  obtain ⟨Q, hQ⟩ := h.q
  refine ⟨ids_upd k c' h.ids hid, LockInv.local k c' s.g h.lock (fun _ => ⟨rfl, rfl⟩) hlk hhold,
          fun c => ?_, fun τ hs => ?_, fun c c'' τ h1 h2 => ?_, Q, hQ.local k c' hown hpop hins hstale (hcpu Q (hQ.cpus k))⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hrole
    · simp only [upd_ne _ _ _ _ hck]; exact h.roles c
  · obtain ⟨c, hc⟩ := h.actO τ hs
    refine ⟨c, ?_⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact (hown τ).2 hc
    · simp only [upd_ne _ _ _ _ hck]; exact hc
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ ((hown τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2; exact h.ownU _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ h1 h2

/-! ## The lock: taking a ticket and serving the next -/

/-- Another CPU's view survives a ticket being taken on its lock. -/
theorem LockCpu.next_succ {c : Cpu} (h : LockCpu owner next c) : LockCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

/-- Another CPU's view survives its lock being served, given its ticket
is not the one being served. -/
theorem LockCpu.owner_succ {c : Cpu} (h : LockCpu owner next c)
    (hne : holding c → c.l "tk" ≠ owner) : LockCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have := hC hc; have := hne (holding_of_inCrit hc); omega

/-- The FIFO facts survive a change of globals off the queue words and
the state words. -/
theorem QOK.g_congr {s : Sys n} {Q : Nat → List Nat} (h : QOK s Q) (g' : Store)
    (hn : ∀ a, g' "qnext" a = s.g "qnext" a) (hh : ∀ i, g' "qhead" i = s.g "qhead" i)
    (ht : ∀ i, g' "qtail" i = s.g "qtail" i) (hs : ∀ τ, g' "state" τ = s.g "state" τ) :
    QOK { s with g := g' } Q where
  chain := fun i => by
    show Chain (Nxt _) (g' "qhead" i) (Q i)
    rw [hh]; exact (h.chain i).congr_on fun a _ b => by simp [Nxt, hn]
  nodup := h.nodup
  disj := h.disj
  tail := fun i a hl hns => by show g' "qtail" i = a; rw [ht]; exact h.tail i a hl hns
  memS := fun i τ hm hni => by show g' "state" τ = RUNNABLE ∧ _; rw [hs]; exact h.memS i τ hm hni
  runQ := fun τ hs' => h.runQ τ (by rw [← hs]; exact hs')
  ownNQ := h.ownNQ
  cpus := fun c => (h.cpus c).congr (fun _ _ _ => hh _) (fun _ _ _ => ht _) (fun _ => hn _)

/-- Taking a ticket (pc 13 or 53): `k` gets `lk_next[q]`, which no
holder of `q` has. Only the lock words and `k`'s `tk` and pc change. -/
theorem Inv.lockTake {s : Sys n} (k : Fin n) (h : Inv s) (pc' : Nat)
    (hp : ((s.cpu k).pc = 13 ∧ pc' = 14) ∨ ((s.cpu k).pc = 53 ∧ pc' = 54)) :
    Inv { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1),
                 cpu := upd s.cpu k { s.cpu k with pc := pc', l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by
  obtain ⟨Q, hQ⟩ := h.q
  obtain ⟨l1, l2, l3⟩ := h.lock
  have hown : ∀ τ, own { s.cpu k with pc := pc', l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } τ ↔ own (s.cpu k) τ := by
    intro τ; rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [own, arr, popped, run, pre, enq, hp]
  have hst : ∀ τ, (s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1)) "state" τ = s.g "state" τ := by
    intro τ; simp [Store.set_def]
  refine ⟨ids_upd k _ h.ids rfl, ⟨?_, ?_, ?_⟩, fun c => ?_, fun τ hs => ?_, fun c c'' τ h1 h2 => ?_, Q, ?_⟩
  · intro q; simp [Store.set_def]
    by_cases hq : q = (s.cpu k).l "q"
    · subst hq; simp; have := l1 ((s.cpu k).l "q"); omega
    · simp [hq]; exact l1 q
  · intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have := l1 ((s.cpu c).l "q")
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
        simp [LockCpu, holding, freshSv, inCrit, hp, Store.set_def] <;> omega
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq : (s.cpu c).l "q" = (s.cpu k).l "q"
      · simp [Store.set_def, hq]; rw [hq] at this; exact this.next_succ
      · simp [Store.set_def, hq]; exact this
  · intro c c'' hne hc hc'' hq
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      simp at hq ⊢
      have := ((l2 c'').1 hc'').2; rw [← hq] at this; omega
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      simp at hq ⊢
      have := ((l2 c).1 hc).2; rw [hq] at this; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢; exact l3 c c'' hne hc hc'' hq
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hr := h.roles c
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
        simp [RoleOK, arr, popped, run, pre, enq, hp, hst] at hr ⊢ <;> exact hr
    · simp only [upd_ne _ _ _ _ hck]; exact (h.roles c).congr (fun τ _ => hst τ)
  · simp only [hst] at hs
    obtain ⟨c, hc⟩ := h.actO τ hs
    refine ⟨c, ?_⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact (hown τ).2 hc
    · simp only [upd_ne _ _ _ _ hck]; exact hc
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ ((hown τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2; exact h.ownU _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · have hQ' := hQ.g_congr (s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1))
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) hst
    refine hQ'.local k _ hown ?_ ?_ ?_ ?_
    · intro τ; rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [popped, hp]
    · intro τ; rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [insDone, hp]
    · intro i; rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [stale, hp]
    · have := hQ'.cpus k
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
        simp [CpuOK, hp, upd_apply] at this ⊢ <;> exact this

/-- Serving the next ticket (pc 37 or 69): `k` held `lk_owner[q]`;
every other holder's ticket is above it. -/
theorem Inv.lockServe {s : Sys n} (k : Fin n) (h : Inv s) (pc' : Nat)
    (hp : ((s.cpu k).pc = 37 ∧ pc' = 38) ∨ ((s.cpu k).pc = 69 ∧ pc' = 70)) :
    Inv { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1),
                 cpu := upd s.cpu k { s.cpu k with pc := pc', l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by
  obtain ⟨Q, hQ⟩ := h.q
  obtain ⟨l1, l2, l3⟩ := h.lock
  have hkh : holding (s.cpu k) := by unfold holding; omega
  have hkc : (s.cpu k).l "tk" = s.g "lk_owner" ((s.cpu k).l "q") := (l2 k).2.2 (by unfold inCrit; omega)
  have hkn : (s.cpu k).l "tk" < s.g "lk_next" ((s.cpu k).l "q") := ((l2 k).1 hkh).2
  have hown : ∀ τ, own { s.cpu k with pc := pc', l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } τ ↔ own (s.cpu k) τ := by
    intro τ; rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [own, arr, popped, run, pre, enq, hp]
  have hst : ∀ τ, (s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1)) "state" τ = s.g "state" τ := by
    intro τ; simp [Store.set_def]
  refine ⟨ids_upd k _ h.ids rfl, ⟨?_, ?_, ?_⟩, fun c => ?_, fun τ hs => ?_, fun c c'' τ h1 h2 => ?_, Q, ?_⟩
  · intro q; simp [Store.set_def]
    by_cases hq : q = (s.cpu k).l "q"
    · subst hq; simp; have := l1 ((s.cpu k).l "q"); omega
    · simp [hq]; exact l1 q
  · intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same]
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
        simp [LockCpu, holding, freshSv, inCrit, hp, Store.set_def]
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq : (s.cpu c).l "q" = (s.cpu k).l "q"
      · simp [Store.set_def, hq]; rw [hq] at this
        apply this.owner_succ
        intro hh heq
        exact l3 c k hck hh hkh hq (heq.trans hkc.symm)
      · simp [Store.set_def, hq]; exact this
  · intro c c'' hne hc hc'' hq
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same] at hc
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [holding, hp] at hc
    · subst hck'; simp only [upd_same] at hc''
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [holding, hp] at hc''
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢; exact l3 c c'' hne hc hc'' hq
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hr := h.roles c
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
        simp [RoleOK, arr, popped, run, pre, enq, hp, hst] at hr ⊢ <;> exact hr
    · simp only [upd_ne _ _ _ _ hck]; exact (h.roles c).congr (fun τ _ => hst τ)
  · simp only [hst] at hs
    obtain ⟨c, hc⟩ := h.actO τ hs
    refine ⟨c, ?_⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact (hown τ).2 hc
    · simp only [upd_ne _ _ _ _ hck]; exact hc
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ ((hown τ).1 h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2; exact h.ownU _ _ τ h1 ((hown τ).1 h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · have hQ' := hQ.g_congr (s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1))
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) hst
    refine hQ'.local k _ hown ?_ ?_ ?_ ?_
    · intro τ; rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [popped, hp]
    · intro τ; rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [insDone, hp]
    · intro i; rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;> simp [stale, hp]
    · have := hQ'.cpus k
      rcases hp with ⟨hp, e⟩ | ⟨hp, e⟩ <;> subst e <;>
        simp [CpuOK, hp, upd_apply] at this ⊢ <;> exact this


/-! ## Helpers for the queue steps -/

theorem RoleOK.own_ne_blocked {g : Store} {c : Cpu} (h : RoleOK g c) {τ : Nat} (ho : own c τ) :
    g "state" τ ≠ BLOCKED := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases ho with ho | ho | ho | ho | ho
  · rw [h1 τ ho]; decide
  · rw [h2 τ ho]; decide
  · rw [h3 τ ho]; decide
  · rcases h4 τ (Or.inl ho) with e | e <;> rw [e] <;> decide
  · rcases h4 τ (Or.inr ho) with e | e <;> rw [e] <;> decide

/-- A thread that is BLOCKED is owned by nobody, on no FIFO, and popped
by nobody. -/
theorem blocked_free {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q) {τ : Nat}
    (hb : s.g "state" τ = BLOCKED) :
    (∀ c, ¬ own (s.cpu c) τ) ∧ (∀ i, τ ∉ Q i) := by
  have hno : ∀ c, ¬ own (s.cpu c) τ := fun c ho => (h.roles c).own_ne_blocked ho hb
  refine ⟨hno, fun i hm => ?_⟩
  have hni : ∀ c, ¬ insDone (s.cpu c) τ := fun c hi => hno c (insDone_own hi)
  have := (hQ.memS i τ hm hni).1
  rw [hb] at this; exact absurd this (by decide)

theorem other_q {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k)
    (hk : inCrit (s.cpu k)) (hc : inCrit (s.cpu c)) : (s.cpu c).l "q" ≠ (s.cpu k).l "q" :=
  fun e => hck (h.lock.mutex c k hc hk e)

theorem idx_ne_of_q {q q' p p' : Nat} (hq : q ≠ q') (hp : p < NPRIO) (hp' : p' < NPRIO) :
    q * NPRIO + p ≠ q' * NPRIO + p' :=
  fun e => hq (idx_inj hp hp' e).1

theorem CpuOK.congr_Q {g : Store} {Q Q' : Nat → List Nat} {c : Cpu} (h : CpuOK g Q c)
    (hq : (c.pc = 64 ∨ c.pc = 67 ∨ c.pc = 68) → Q' (c.l "i") = Q (c.l "i")) : CpuOK g Q' c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
          h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
          h18, h19, h20, h21, h22, h23, h24, fun hp => ?_, h26, h27⟩
  rw [hq hp]; exact h25 hp

theorem ownU_upd {s : Sys n} (k : Fin n) (c' : Cpu)
    (h : ∀ c c' τ, own (s.cpu c) τ → own (s.cpu c') τ → c = c')
    (hk : ∀ τ, own c' τ → own (s.cpu k) τ ∨ ∀ c, ¬ own (s.cpu c) τ) :
    ∀ c c'' τ, own (upd s.cpu k c' c) τ → own (upd s.cpu k c' c'') τ → c = c'' := by
  intro c c'' τ h1 h2
  by_cases hck : c = k <;> by_cases hck' : c'' = k
  · exact hck.trans hck'.symm
  · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
    rcases hk τ h1 with h3 | h3
    · exact h _ _ τ h3 h2
    · exact absurd h2 (h3 c'')
  · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
    rcases hk τ h2 with h3 | h3
    · exact h _ _ τ h1 h3
    · exact absurd h1 (h3 c)
  · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h _ _ τ h1 h2

theorem actO_upd {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store)
    (h : ∀ τ, s.g "state" τ = WAKING ∨ s.g "state" τ = RUNNING → ∃ c, own (s.cpu c) τ)
    (hnew : ∀ τ, g' "state" τ = WAKING ∨ g' "state" τ = RUNNING →
       (s.g "state" τ = WAKING ∨ s.g "state" τ = RUNNING) ∨ own c' τ)
    (hkeep : ∀ τ, own (s.cpu k) τ → (g' "state" τ = WAKING ∨ g' "state" τ = RUNNING) → own c' τ) :
    ∀ τ, g' "state" τ = WAKING ∨ g' "state" τ = RUNNING → ∃ c, own (upd s.cpu k c' c) τ := by
  intro τ hs
  rcases hnew τ hs with hold | hc'
  · obtain ⟨c, hc⟩ := h τ hold
    refine ⟨c, ?_⟩
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hkeep τ hc hs
    · simp only [upd_ne _ _ _ _ hck]; exact hc
  · exact ⟨k, by simp only [upd_same]; exact hc'⟩

theorem roles_upd {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store)
    (hoth : ∀ c, c ≠ k → RoleOK g' (s.cpu c)) (hk : RoleOK g' c') :
    ∀ c, RoleOK g' (upd s.cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; simp only [upd_same]; exact hk
  · simp only [upd_ne _ _ _ _ hck]; exact hoth c hck

/-- Assembling `Inv` after a step that leaves the lock words alone. -/
theorem Inv.mk' {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ q, g' "lk_owner" q = s.g "lk_owner" q ∧ g' "lk_next" q = s.g "lk_next" q)
    (hlk : LockCpu (s.g "lk_owner" (c'.l "q")) (s.g "lk_next" (c'.l "q")) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ c'.l "q" = (s.cpu k).l "q")
    (hroles : ∀ c, RoleOK g' (upd s.cpu k c' c))
    (hactO : ∀ τ, g' "state" τ = WAKING ∨ g' "state" τ = RUNNING → ∃ c, own (upd s.cpu k c' c) τ)
    (hownU : ∀ c c'' τ, own (upd s.cpu k c' c) τ → own (upd s.cpu k c' c'') τ → c = c'')
    (hQ : ∃ Q, QOK { s with g := g', cpu := upd s.cpu k c' } Q) :
    Inv { s with g := g', cpu := upd s.cpu k c' } :=
  ⟨ids_upd k c' h.ids hid, LockInv.local k c' g' h.lock hg hlk hhold, hroles, hactO, hownU, hQ⟩

/-- The FIFO witness survives a step that changes only a state word,
given the membership facts for the new state. -/
theorem QOK.state_step {s : Sys n} {Q : Nat → List Nat} (k : Fin n) (c' : Cpu) (t0 v : Nat)
    (h : QOK s Q)
    (hstale : ∀ i, stale c' i ↔ stale (s.cpu k) i)
    (hmem : ∀ i τ, τ ∈ Q i → (∀ c, ¬ insDone (upd s.cpu k c' c) τ) →
        (s.g.set "state" t0 v) "state" τ = RUNNABLE ∧ ∀ c, ¬ own (upd s.cpu k c' c) τ)
    (hrun : ∀ τ, (s.g.set "state" t0 v) "state" τ = RUNNABLE →
        (∃ i, τ ∈ Q i) ∨ ∃ c, popped (upd s.cpu k c' c) τ)
    (hownNQ : ∀ τ i, own c' τ → ¬ insDone c' τ → τ ∉ Q i)
    (hcpu : CpuOK s.g Q c') :
    QOK { s with g := s.g.set "state" t0 v, cpu := upd s.cpu k c' } Q where
  chain := fun i => by
    show Chain (Nxt _) ((s.g.set "state" t0 v) "qhead" i) (Q i)
    simp only [Store.set_def]; simp
    exact (h.chain i).congr_on fun a _ b => by simp [Nxt, Store.set_def]
  nodup := h.nodup
  disj := h.disj
  tail := fun i a hl hns => by
    show (s.g.set "state" t0 v) "qtail" i = a
    simp only [Store.set_def]; simp
    refine h.tail i a hl fun c hs => ?_
    by_cases hck : c = k
    · subst hck; exact hns c (by simp only [upd_same]; exact (hstale i).2 hs)
    · exact hns c (by simp only [upd_ne _ _ _ _ hck]; exact hs)
  memS := hmem
  runQ := hrun
  ownNQ := fun c τ i ho hni => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at ho hni; exact hownNQ τ i ho hni
    · simp only [upd_ne _ _ _ _ hck] at ho hni; exact h.ownNQ c τ i ho hni
  cpus := fun c => by
    have hg : ∀ (x : String) (y : Nat), x ≠ "state" → (s.g.set "state" t0 v) x y = s.g x y := by
      intro x y hx; simp [Store.set_def, hx]
    by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact hcpu.congr (fun _ _ _ => hg _ _ (by decide)) (fun _ _ _ => hg _ _ (by decide)) (fun _ => hg _ _ (by decide))
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpus c).congr (fun _ _ _ => hg _ _ (by decide)) (fun _ _ _ => hg _ _ (by decide)) (fun _ => hg _ _ (by decide))


theorem RoleOK.of_noown {g : Store} {c : Cpu} (h : ∀ τ, ¬ own c τ) : RoleOK g c := by
  refine ⟨fun τ ha => absurd (Or.inl ha) (h τ),
          fun τ hp => absurd (Or.inr (Or.inl hp)) (h τ),
          fun τ hr => absurd (Or.inr (Or.inr (Or.inl hr))) (h τ),
          fun τ hp => ?_⟩
  rcases hp with e | e
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl e)))) (h τ)
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr e)))) (h τ)

/-- `RoleOK` transfers to a CPU whose phases are each implied by the
old CPU's. -/
theorem RoleOK.transfer {g : Store} {c c' : Cpu} (h : RoleOK g c)
    (ha : ∀ τ, arr c' τ → arr c τ) (hp : ∀ τ, popped c' τ → popped c τ)
    (hr : ∀ τ, run c' τ → run c τ) (he : ∀ τ, pre c' τ ∨ enq c' τ → pre c τ ∨ enq c τ) :
    RoleOK g c' :=
  ⟨fun τ x => h.1 τ (ha τ x), fun τ x => h.2.1 τ (hp τ x), fun τ x => h.2.2.1 τ (hr τ x),
   fun τ x => h.2.2.2 τ (he τ x)⟩

theorem getLast?_of_ne_nil {L : List Nat} (h : L ≠ []) : ∃ a, L.getLast? = some a := by
  cases hl : L.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl) h
  | some a => exact ⟨a, rfl⟩

/-- Another CPU in its own lock section indexes a different queue. -/
theorem other_head_idx {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k)
    (hk : inCrit (s.cpu k)) (hc : inCrit (s.cpu c)) {pk : Nat} (hpk : pk < NPRIO) :
    ∀ p', p' < NPRIO → (s.cpu c).l "q" * NPRIO + p' ≠ (s.cpu k).l "q" * NPRIO + pk :=
  fun _ hp' => idx_ne_of_q (other_q h hck hk hc) hp' hpk

/-- Another CPU inside its insert has a different FIFO index. -/
theorem other_i {s : Sys n} (h : Inv s) {Q : Nat → List Nat} (hQ : QOK s Q) {k c : Fin n}
    (hck : c ≠ k) (hk : inCrit (s.cpu k)) {pk : Nat}
    (hki : (s.cpu k).l "i" = (s.cpu k).l "q" * NPRIO + pk) (hpk : pk < NPRIO)
    (hc : 60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 68) : (s.cpu c).l "i" ≠ (s.cpu k).l "i" := by
  rw [hki, (hQ.cpus c).iIns hc]
  exact other_head_idx h hck hk (by unfold inCrit; omega) hpk _ ((hQ.cpus c).pIns (by omega))

/-! ## The queue steps -/

/-- Arriving (pc 5, the thread was BLOCKED): nobody owns it and it is
on no FIFO; `k` now owns it, WAKING. -/
theorem Inv.arrive {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 5)
    (h0 : s.g "state" ((s.cpu k).l "t") = BLOCKED) :
    Inv { s with g := s.g.set "state" ((s.cpu k).l "t") WAKING,
                 cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "old" BLOCKED } } := by
  obtain ⟨Q, hQ⟩ := h.q
  obtain ⟨hno, hnq⟩ := blocked_free h hQ h0
  have hkt : 1 ≤ (s.cpu k).l "t" := (hQ.cpus k).t5 (by omega)
  have hown' : ∀ τ, own { s.cpu k with pc := 6, l := upd (s.cpu k).l "old" BLOCKED } τ ↔ (s.cpu k).l "t" = τ := by
    intro τ; simp [own, arr, popped, run, pre, enq, BLOCKED]
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q, ?_⟩
  · simp [LockCpu, holding, freshSv, inCrit]
  · simp [holding]
  · refine roles_upd k _ _ (fun c _ => (h.roles c).congr fun τ ho => ?_) ?_
    · have hne : τ ≠ (s.cpu k).l "t" := fun e => hno c (e ▸ ho)
      simp [Store.set_def, hne]
    · refine ⟨fun τ ha => ?_, fun τ hp' => ?_, fun τ hr => ?_, fun τ hp' => ?_⟩
      · have := ha.1; simp at this; subst this; simp [Store.set_def]
      · simp [popped] at hp'
      · simp [run] at hr
      · simp [pre, enq] at hp'
  · refine actO_upd k _ _ h.actO (fun τ hs => ?_) (fun τ ho _ => ?_)
    · by_cases e : τ = (s.cpu k).l "t"
      · exact Or.inr ((hown' τ).2 e.symm)
      · simp [Store.set_def, e] at hs; exact Or.inl hs
    · exact absurd (own_pc ho) (by omega)
  · exact ownU_upd k _ h.ownU (fun τ ho => Or.inr (by rw [← (hown' τ).1 ho]; exact hno))
  · refine hQ.state_step k _ _ _ ?_ ?_ ?_ ?_ ?_
    · intro i; simp [stale, hp]
    · intro i τ hm hni
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnq i (e ▸ hm)
      have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
        by_cases hck : c = k
        · subst hck; simp [insDone, hp] at hc
        · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      obtain ⟨hs, hno'⟩ := hQ.memS i τ hm hni'
      refine ⟨by simp [Store.set_def, hne]; exact hs, fun c hc => ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hne ((hown' τ).1 hc).symm
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
    · intro τ hs
      have hne : τ ≠ (s.cpu k).l "t" := fun e => by
        subst e; simp [Store.set_def, WAKING, RUNNABLE] at hs
      simp [Store.set_def, hne] at hs
      rcases hQ.runQ τ hs with hm | ⟨c, hc⟩
      · exact Or.inl hm
      · refine Or.inr ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [popped, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
    · intro τ i ho _; rw [← (hown' τ).1 ho]; exact hnq i
    · simp [CpuOK, upd_apply]; omega

/-- Claiming (pc 35): the popped thread is RUNNABLE, so the CAS wins;
`k` now runs it. -/
theorem Inv.claim {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 35) :
    Inv { s with g := s.g.set "state" ((s.cpu k).l "t") RUNNING,
                 cpu := upd s.cpu k { s.cpu k with pc := 36, l := upd (s.cpu k).l "old" RUNNABLE } } := by
  obtain ⟨Q, hQ⟩ := h.q
  have ht : (s.cpu k).l "t" ≠ 0 := (hQ.cpus k).tPop (Or.inr hp)
  have hkp : popped (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, ht, Or.inr (Or.inr hp)⟩
  have hko : own (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inl hkp)
  have honly : ∀ c, own (s.cpu c) ((s.cpu k).l "t") → c = k := fun c hc => h.ownU c k _ hc hko
  have hnq : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.ownNQ k _ i hko (by simp [insDone, hp])
  have hown' : ∀ τ, own { s.cpu k with pc := 36, l := upd (s.cpu k).l "old" RUNNABLE } τ ↔ (s.cpu k).l "t" = τ := by
    intro τ; simp [own, arr, popped, run, pre, enq]
    intro e; exact e ▸ ht
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q, ?_⟩
  · have := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at this ⊢; exact this
  · simp [holding, hp]
  · refine roles_upd k _ _ (fun c hck => (h.roles c).congr fun τ ho => ?_) ?_
    · have hne : τ ≠ (s.cpu k).l "t" := fun e => hck (honly c (e ▸ ho))
      simp [Store.set_def, hne]
    · refine ⟨fun τ ha => ?_, fun τ hp' => ?_, fun τ hr => ?_, fun τ hp' => ?_⟩
      · simp [arr] at ha
      · simp [popped] at hp'
      · have := hr.1; simp at this; subst this; simp [Store.set_def]
      · simp [pre, enq] at hp'
  · refine actO_upd k _ _ h.actO (fun τ hs => ?_) (fun τ ho _ => ?_)
    · by_cases e : τ = (s.cpu k).l "t"
      · exact Or.inr ((hown' τ).2 e.symm)
      · simp [Store.set_def, e] at hs; exact Or.inl hs
    · exact (hown' τ).2 (own_t ho)
  · exact ownU_upd k _ h.ownU (fun τ ho => Or.inl (by rw [← (hown' τ).1 ho]; exact hko))
  · refine hQ.state_step k _ _ _ ?_ ?_ ?_ ?_ ?_
    · intro i; simp [stale, hp]
    · intro i τ hm hni
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnq i (e ▸ hm)
      have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
        by_cases hck : c = k
        · subst hck; simp [insDone, hp] at hc
        · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      obtain ⟨hs, hno'⟩ := hQ.memS i τ hm hni'
      refine ⟨by simp [Store.set_def, hne]; exact hs, fun c hc => ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hne ((hown' τ).1 hc).symm
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
    · intro τ hs
      have hne : τ ≠ (s.cpu k).l "t" := fun e => by
        subst e; simp [Store.set_def, RUNNING, RUNNABLE] at hs
      simp [Store.set_def, hne] at hs
      rcases hQ.runQ τ hs with hm | ⟨c, hc⟩
      · exact Or.inl hm
      · refine Or.inr ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; exact absurd (own_t (Or.inr (Or.inl hc))) (Ne.symm hne)
        · simp only [upd_ne _ _ _ _ hck]; exact hc
    · intro τ i ho _; rw [← (hown' τ).1 ho]; exact hnq i
    · simp [CpuOK, upd_apply]

/-- Blocking (pc 45): `k` ran the thread; it is on no FIFO and owned by
nobody else; now BLOCKED and free. -/
theorem Inv.block {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 45) :
    Inv { s with g := s.g.set "state" ((s.cpu k).l "t") BLOCKED,
                 cpu := upd s.cpu k { s.cpu k with pc := 46 } } := by
  obtain ⟨Q, hQ⟩ := h.q
  have ht : (s.cpu k).l "t" ≠ 0 := (hQ.cpus k).tRun (by omega)
  have hkr : run (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, ht, Or.inr (Or.inr hp)⟩
  have hko : own (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inr (Or.inl hkr))
  have honly : ∀ c, own (s.cpu c) ((s.cpu k).l "t") → c = k := fun c hc => h.ownU c k _ hc hko
  have hnq : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.ownNQ k _ i hko (by simp [insDone, hp])
  have hown' : ∀ τ, ¬ own { s.cpu k with pc := 46 } τ := by
    intro τ; simp [own, arr, popped, run, pre, enq]
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q, ?_⟩
  · simp [LockCpu, holding, freshSv, inCrit]
  · simp [holding]
  · refine roles_upd k _ _ (fun c hck => (h.roles c).congr fun τ ho => ?_) (RoleOK.of_noown hown')
    have hne : τ ≠ (s.cpu k).l "t" := fun e => hck (honly c (e ▸ ho))
    simp [Store.set_def, hne]
  · refine actO_upd k _ _ h.actO (fun τ hs => ?_) (fun τ ho hs => ?_)
    · have hne : τ ≠ (s.cpu k).l "t" := fun e => by
        subst e; simp [Store.set_def, BLOCKED, WAKING, RUNNING] at hs
      simp [Store.set_def, hne] at hs; exact Or.inl hs
    · rw [← own_t ho] at hs; simp [Store.set_def, BLOCKED, WAKING, RUNNING] at hs
  · exact ownU_upd k _ h.ownU (fun τ ho => absurd ho (hown' τ))
  · refine hQ.state_step k _ _ _ ?_ ?_ ?_ ?_ ?_
    · intro i; simp [stale, hp]
    · intro i τ hm hni
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnq i (e ▸ hm)
      have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
        by_cases hck : c = k
        · subst hck; simp [insDone, hp] at hc
        · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      obtain ⟨hs, hno'⟩ := hQ.memS i τ hm hni'
      refine ⟨by simp [Store.set_def, hne]; exact hs, fun c hc => ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hown' τ hc
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
    · intro τ hs
      have hne : τ ≠ (s.cpu k).l "t" := fun e => by
        subst e; simp [Store.set_def, BLOCKED, RUNNABLE] at hs
      simp [Store.set_def, hne] at hs
      rcases hQ.runQ τ hs with hm | ⟨c, hc⟩
      · exact Or.inl hm
      · refine Or.inr ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [popped, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
    · intro τ i ho _; exact absurd ho (hown' τ)
    · simp [CpuOK]; exact ht

/-- Making RUNNABLE (pc 68): `t` is on `k`'s FIFO; it stops being owned. -/
theorem Inv.runnable {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 68) :
    Inv { s with g := s.g.set "state" ((s.cpu k).l "t") RUNNABLE,
                 cpu := upd s.cpu k { s.cpu k with pc := 69 } } := by
  obtain ⟨Q, hQ⟩ := h.q
  have hcpu := hQ.cpus k
  have ht : (s.cpu k).l "t" ≠ 0 := hcpu.tEnq (by omega)
  have hke : enq (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, by omega, by omega⟩
  have hko : own (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inr (Or.inr (Or.inr hke)))
  have honly : ∀ c, own (s.cpu c) ((s.cpu k).l "t") → c = k := fun c hc => h.ownU c k _ hc hko
  have hlast := hcpu.last (Or.inr (Or.inr hp))
  have hmemt : (s.cpu k).l "t" ∈ Q ((s.cpu k).l "i") := mem_of_getLast? hlast
  have hown' : ∀ τ, ¬ own { s.cpu k with pc := 69 } τ := by
    intro τ; simp [own, arr, popped, run, pre, enq]
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q, ?_⟩
  · have := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at this ⊢; exact this
  · simp [holding, hp]
  · refine roles_upd k _ _ (fun c hck => (h.roles c).congr fun τ ho => ?_) (RoleOK.of_noown hown')
    have hne : τ ≠ (s.cpu k).l "t" := fun e => hck (honly c (e ▸ ho))
    simp [Store.set_def, hne]
  · refine actO_upd k _ _ h.actO (fun τ hs => ?_) (fun τ ho hs => ?_)
    · have hne : τ ≠ (s.cpu k).l "t" := fun e => by
        subst e; simp [Store.set_def, RUNNABLE, WAKING, RUNNING] at hs
      simp [Store.set_def, hne] at hs; exact Or.inl hs
    · rw [← own_t ho] at hs; simp [Store.set_def, RUNNABLE, WAKING, RUNNING] at hs
  · exact ownU_upd k _ h.ownU (fun τ ho => absurd ho (hown' τ))
  · refine hQ.state_step k _ _ _ ?_ ?_ ?_ ?_ ?_
    · intro i; simp [stale, hp]
    · intro i τ hm hni
      by_cases hne : τ = (s.cpu k).l "t"
      · subst hne
        refine ⟨by simp [Store.set_def], fun c hc => ?_⟩
        by_cases hck : c = k
        · subst hck; simp only [upd_same] at hc; exact hown' _ hc
        · simp only [upd_ne _ _ _ _ hck] at hc; exact hck (honly c hc)
      · have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
          by_cases hck : c = k
          · subst hck; exact hne hc.1.symm
          · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        obtain ⟨hs, hno'⟩ := hQ.memS i τ hm hni'
        refine ⟨by simp [Store.set_def, hne]; exact hs, fun c hc => ?_⟩
        by_cases hck : c = k
        · subst hck; simp only [upd_same] at hc; exact hown' τ hc
        · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
    · intro τ hs
      by_cases hne : τ = (s.cpu k).l "t"
      · subst hne; exact Or.inl ⟨_, hmemt⟩
      · simp [Store.set_def, hne] at hs
        rcases hQ.runQ τ hs with hm | ⟨c, hc⟩
        · exact Or.inl hm
        · refine Or.inr ⟨c, ?_⟩
          by_cases hck : c = k
          · subst hck; simp [popped, hp] at hc
          · simp only [upd_ne _ _ _ _ hck]; exact hc
    · intro τ i ho _; exact absurd ho (hown' τ)
    · simp [CpuOK]

/-- Clearing the link (pc 60): `t` is on no FIFO, so no chain changes. -/
theorem Inv.link0 {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 60) :
    Inv { s with g := s.g.set "qnext" ((s.cpu k).l "t") 0,
                 cpu := upd s.cpu k { s.cpu k with pc := 61 } } := by
  obtain ⟨Q, hQ⟩ := h.q
  have hcpu := hQ.cpus k
  have ht : (s.cpu k).l "t" ≠ 0 := hcpu.tEnq (by omega)
  have hke : enq (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, by omega, by omega⟩
  have hko : own (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inr (Or.inr (Or.inr hke)))
  have honly : ∀ c, own (s.cpu c) ((s.cpu k).l "t") → c = k := fun c hc => h.ownU c k _ hc hko
  have hnq : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.ownNQ k _ i hko (by simp [insDone, hp])
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hown' : ∀ τ, own { s.cpu k with pc := 61 } τ ↔ own (s.cpu k) τ := by
    intro τ; simp [own, arr, popped, run, pre, enq, hp]
  have hst : ∀ τ, (s.g.set "qnext" ((s.cpu k).l "t") 0) "state" τ = s.g "state" τ := by
    intro τ; simp [Store.set_def]
  have hhd : ∀ i, (s.g.set "qnext" ((s.cpu k).l "t") 0) "qhead" i = s.g "qhead" i := by
    intro i; simp [Store.set_def]
  have htl : ∀ i, (s.g.set "qnext" ((s.cpu k).l "t") 0) "qtail" i = s.g "qtail" i := by
    intro i; simp [Store.set_def]
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q, ?_⟩
  · have := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at this ⊢; exact this
  · simp [holding, hp]
  · refine roles_upd k _ _ (fun c _ => (h.roles c).congr fun τ _ => hst τ)
      (((h.roles k).congr fun τ _ => hst τ).transfer ?_ ?_ ?_ ?_) <;>
      intro τ <;> simp [arr, popped, run, pre, enq, hp]
  · exact actO_upd k _ _ h.actO (fun τ hs => Or.inl (by simpa [hst] using hs)) (fun τ ho _ => (hown' τ).2 ho)
  · exact ownU_upd k _ h.ownU (fun τ ho => Or.inl ((hown' τ).1 ho))
  · refine ⟨fun i => ?_, hQ.nodup, hQ.disj, fun i a hl hns => ?_, fun i τ hm hni => ?_,
            fun τ hs => ?_, fun c τ i ho hni => ?_, fun c => ?_⟩
    · show Chain (Nxt _) ((s.g.set "qnext" ((s.cpu k).l "t") 0) "qhead" i) (Q i)
      rw [hhd]
      refine (hQ.chain i).congr_on fun a ha b => ?_
      have hne : a ≠ (s.cpu k).l "t" := fun e => hnq i (e ▸ ha)
      simp [Nxt, Store.set_def, hne]
    · show (s.g.set "qnext" ((s.cpu k).l "t") 0) "qtail" i = a
      rw [htl]
      refine hQ.tail i a hl fun c hs => ?_
      by_cases hck : c = k
      · subst hck; simp [stale, hp] at hs
      · exact hns c (by simp only [upd_ne _ _ _ _ hck]; exact hs)
    · have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
        by_cases hck : c = k
        · subst hck; simp [insDone, hp] at hc
        · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      obtain ⟨hs, hno'⟩ := hQ.memS i τ hm hni'
      refine ⟨?_, fun c hc => ?_⟩
      · show (s.g.set "qnext" ((s.cpu k).l "t") 0) "state" τ = RUNNABLE
        rw [hst]; exact hs
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hno' c ((hown' τ).1 hc)
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
    · change (s.g.set "qnext" ((s.cpu k).l "t") 0) "state" τ = RUNNABLE at hs
      rw [hst] at hs
      rcases hQ.runQ τ hs with hm | ⟨c, hc⟩
      · exact Or.inl hm
      · refine Or.inr ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [popped, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at ho hni
        exact hQ.ownNQ c τ i ((hown' τ).1 ho) (by simp [insDone, hp])
      · simp only [upd_ne _ _ _ _ hck] at ho hni; exact hQ.ownNQ c τ i ho hni
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]
        have hpN := hcpu.pIns (by omega)
        have hi := hcpu.iIns (by omega)
        simp [CpuOK, hp, Store.set_def]; exact ⟨ht, hpN, hi⟩
      · simp only [upd_ne _ _ _ _ hck]
        refine (hQ.cpus c).congr (fun _ _ _ => hhd _) (fun _ _ _ => htl _) (fun hr => ?_)
        have hne : (s.cpu c).l "t" ≠ (s.cpu k).l "t" := by
          rcases hr with hr | hr
          · have hf := ((hQ.cpus c).s32 hr).1
            have hm : (s.cpu c).l "t" ∈ Q ((s.cpu c).l "i") := by
              have := hQ.chain ((s.cpu c).l "i"); rw [hf.2.2.2.2.1] at this
              exact this.head_mem hf.1
            exact fun e => hnq _ (e ▸ hm)
          · exact fun e => hck (honly c (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, by omega, by omega⟩)))))
        simp [Store.set_def, hne]


/-- Writing the head of an empty level (pc 63): the FIFO becomes `[t]`. -/
theorem Inv.headStore {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 63) :
    Inv { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t"),
                 cpu := upd s.cpu k { s.cpu k with pc := 64 } } := by
  obtain ⟨Q, hQ⟩ := h.q
  have hcpu := hQ.cpus k
  have ht : (s.cpu k).l "t" ≠ 0 := hcpu.tEnq (by omega)
  have hpN := hcpu.pIns (by omega)
  have hi := hcpu.iIns (by omega)
  have hn0 := hcpu.next0 (by omega)
  have hh0 := hcpu.head63 hp
  have hke : enq (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, by omega, by omega⟩
  have hko : own (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inr (Or.inr (Or.inr hke)))
  have honly : ∀ c, own (s.cpu c) ((s.cpu k).l "t") → c = k := fun c hc => h.ownU c k _ hc hko
  have hnq : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.ownNQ k _ i hko (by simp [insDone, hp])
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hQi : Q ((s.cpu k).l "i") = [] := by
    have := hQ.chain ((s.cpu k).l "i"); rw [hh0] at this; exact this.zero
  have hst : ∀ τ, (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "state" τ = s.g "state" τ :=
    fun τ => by simp [Store.set_def]
  have hnx : ∀ a, (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qnext" a = s.g "qnext" a :=
    fun a => by simp [Store.set_def]
  have htl : ∀ i, (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qtail" i = s.g "qtail" i :=
    fun i => by simp [Store.set_def]
  have hhd : ∀ i, i ≠ (s.cpu k).l "i" →
      (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qhead" i = s.g "qhead" i :=
    fun i hi' => by simp [Store.set_def, hi']
  have hhdk : (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qhead" ((s.cpu k).l "i") = (s.cpu k).l "t" := by
    simp [Store.set_def]
  let Q' : Nat → List Nat := fun j => if j = (s.cpu k).l "i" then [(s.cpu k).l "t"] else Q j
  have hQ'mem : ∀ j τ, τ ∈ Q' j ↔
      (j = (s.cpu k).l "i" ∧ τ = (s.cpu k).l "t") ∨ (j ≠ (s.cpu k).l "i" ∧ τ ∈ Q j) := by
    intro j τ; by_cases hj : j = (s.cpu k).l "i" <;> simp [Q', hj]
  have hown' : ∀ τ, own { s.cpu k with pc := 64 } τ ↔ own (s.cpu k) τ := by
    intro τ; simp [own, arr, popped, run, pre, enq, hp]
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q', ?_⟩
  · have := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at this ⊢; exact this
  · simp [holding, hp]
  · refine roles_upd k _ _ (fun c _ => (h.roles c).congr fun τ _ => hst τ)
      (((h.roles k).congr fun τ _ => hst τ).transfer ?_ ?_ ?_ ?_) <;>
      intro τ <;> simp [arr, popped, run, pre, enq, hp]
  · exact actO_upd k _ _ h.actO (fun τ hs => Or.inl (by simpa [hst] using hs)) (fun τ ho _ => (hown' τ).2 ho)
  · exact ownU_upd k _ h.ownU (fun τ ho => Or.inl ((hown' τ).1 ho))
  · refine ⟨fun j => ?_, fun j => ?_, fun j j' τ h1 h2 => ?_, fun j a hl hns => ?_, fun j τ hm hni => ?_,
            fun τ hs => ?_, fun c τ j ho hni => ?_, fun c => ?_⟩
    · show Chain (Nxt _) ((s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qhead" j) (Q' j)
      by_cases hj : j = (s.cpu k).l "i"
      · subst hj; rw [hhdk]; simp only [Q', ite_true]
        refine Chain.cons ht ?_ .nil
        show (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qnext" ((s.cpu k).l "t") = 0
        rw [hnx]; exact hn0
      · rw [hhd j hj]; simp only [Q', hj, ite_false]
        exact (hQ.chain j).congr_on fun a _ b => by simp [Nxt, hnx]
    · by_cases hj : j = (s.cpu k).l "i"
      · simp [Q', hj]
      · simp only [Q', hj, ite_false]; exact hQ.nodup j
    · rcases (hQ'mem j τ).1 h1 with ⟨e1, e⟩ | ⟨_, m1⟩ <;>
        rcases (hQ'mem j' τ).1 h2 with ⟨e2, e'⟩ | ⟨_, m2⟩
      · exact e1.trans e2.symm
      · exact absurd (e ▸ m2) (hnq j')
      · exact absurd (e' ▸ m1) (hnq j)
      · exact hQ.disj j j' τ m1 m2
    · by_cases hj : j = (s.cpu k).l "i"
      · subst hj; refine absurd ?_ (hns k); simp only [upd_same]; exact ⟨rfl, Or.inl rfl⟩
      · show (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qtail" j = a
        rw [htl]
        simp only [Q', hj, ite_false] at hl
        refine hQ.tail j a hl fun c hs => ?_
        by_cases hck : c = k
        · subst hck; exact hj hs.1.symm
        · exact hns c (by simp only [upd_ne _ _ _ _ hck]; exact hs)
    · rcases (hQ'mem j τ).1 hm with ⟨_, e⟩ | ⟨_, m1⟩
      · subst e; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inl rfl⟩) (hni k)
      · have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
          by_cases hck : c = k
          · subst hck; exact hnq j (hc.1 ▸ m1)
          · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        obtain ⟨hs, hno'⟩ := hQ.memS j τ m1 hni'
        refine ⟨?_, fun c hc => ?_⟩
        · show (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "state" τ = RUNNABLE
          rw [hst]; exact hs
        by_cases hck : c = k
        · subst hck; simp only [upd_same] at hc; exact hno' c ((hown' τ).1 hc)
        · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
    · change (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t")) "state" τ = RUNNABLE at hs
      rw [hst] at hs
      rcases hQ.runQ τ hs with ⟨j, hm⟩ | ⟨c, hc⟩
      · have hj : j ≠ (s.cpu k).l "i" := fun e => by rw [e, hQi] at hm; simp at hm
        exact Or.inl ⟨j, (hQ'mem j τ).2 (Or.inr ⟨hj, hm⟩)⟩
      · refine Or.inr ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [popped, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at ho hni
        exact absurd ⟨own_t ho, Or.inl rfl⟩ hni
      · simp only [upd_ne _ _ _ _ hck] at ho hni
        intro hm
        rcases (hQ'mem j τ).1 hm with ⟨_, e⟩ | ⟨_, m1⟩
        · exact hck (honly c (e ▸ ho))
        · exact hQ.ownNQ c τ j ho hni m1
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]
        simp [CpuOK, hp, Q', Store.set_def]; exact ⟨ht, hpN, hi, hn0⟩
      · simp only [upd_ne _ _ _ _ hck]
        refine ((hQ.cpus c).congr_Q fun hr => ?_).congr (fun hr p' hp' => ?_) (fun _ _ _ => htl _) (fun _ => hnx _)
        · simp only [Q', other_i h hQ hck hkc hi hpN (by omega), ite_false]
        · exact hhd _ (hi ▸ other_head_idx h hck hkc (refsHead_inCrit hr) hpN p' hp')

/-- Linking the old tail to `t` (pc 66): the FIFO becomes `Q ++ [t]`. -/
theorem Inv.tailLink {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 66) :
    Inv { s with g := s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t"),
                 cpu := upd s.cpu k { s.cpu k with pc := 67 } } := by
  obtain ⟨Q, hQ⟩ := h.q
  have hcpu := hQ.cpus k
  have ht : (s.cpu k).l "t" ≠ 0 := hcpu.tEnq (by omega)
  have hpN := hcpu.pIns (by omega)
  have hi := hcpu.iIns (by omega)
  have hn0 := hcpu.next0 (by omega)
  have hh := hcpu.head65 (Or.inr hp)
  have htl := hcpu.tl66 hp
  have hke : enq (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, by omega, by omega⟩
  have hko : own (s.cpu k) ((s.cpu k).l "t") := Or.inr (Or.inr (Or.inr (Or.inr hke)))
  have honly : ∀ c, own (s.cpu c) ((s.cpu k).l "t") → c = k := fun c hc => h.ownU c k _ hc hko
  have hnq : ∀ i, (s.cpu k).l "t" ∉ Q i := fun i => hQ.ownNQ k _ i hko (by simp [insDone, hp])
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hchain := hQ.chain ((s.cpu k).l "i")
  have hhm : s.g "qhead" ((s.cpu k).l "i") ∈ Q ((s.cpu k).l "i") := hchain.head_mem hh
  have hQne : Q ((s.cpu k).l "i") ≠ [] := fun e => by rw [e] at hhm; simp at hhm
  obtain ⟨a, ha⟩ := getLast?_of_ne_nil hQne
  have hns : ∀ c, ¬ stale (s.cpu c) ((s.cpu k).l "i") := fun c hs => by
    by_cases hck : c = k
    · subst hck; simp [stale, hp] at hs
    · exact other_i h hQ hck hkc hi hpN (by unfold stale at hs; omega) hs.1
  have hta : (s.cpu k).l "tl" = a := by rw [htl]; exact hQ.tail _ a ha hns
  have htm : (s.cpu k).l "tl" ∈ Q ((s.cpu k).l "i") := hta ▸ mem_of_getLast? ha
  have httl : (s.cpu k).l "t" ≠ (s.cpu k).l "tl" := fun e => hnq _ (e ▸ htm)
  have hst : ∀ τ, (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "state" τ = s.g "state" τ :=
    fun τ => by simp [Store.set_def]
  have hhd : ∀ i, (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "qhead" i = s.g "qhead" i :=
    fun i => by simp [Store.set_def]
  have htl' : ∀ i, (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "qtail" i = s.g "qtail" i :=
    fun i => by simp [Store.set_def]
  have hnx : ∀ x, x ≠ (s.cpu k).l "tl" →
      (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "qnext" x = s.g "qnext" x :=
    fun x hx => by simp [Store.set_def, hx]
  have hnxtl : (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "qnext" ((s.cpu k).l "tl") = (s.cpu k).l "t" := by
    simp [Store.set_def]
  let Q' : Nat → List Nat := fun j => if j = (s.cpu k).l "i" then Q ((s.cpu k).l "i") ++ [(s.cpu k).l "t"] else Q j
  have hQ'mem : ∀ j τ, τ ∈ Q' j ↔
      (j = (s.cpu k).l "i" ∧ (τ ∈ Q j ∨ τ = (s.cpu k).l "t")) ∨ (j ≠ (s.cpu k).l "i" ∧ τ ∈ Q j) := by
    intro j τ; by_cases hj : j = (s.cpu k).l "i" <;> simp [Q', hj]
  have hown' : ∀ τ, own { s.cpu k with pc := 67 } τ ↔ own (s.cpu k) τ := by
    intro τ; simp [own, arr, popped, run, pre, enq, hp]
  -- another CPU's thread is never the old tail
  have hother : ∀ c, c ≠ k → refsNext (s.cpu c) → (s.cpu c).l "t" ≠ (s.cpu k).l "tl" := by
    intro c hck hr e
    have hcc := refsNext_inCrit hr
    rcases hr with hr | hr
    · obtain ⟨hf, _⟩ := (hQ.cpus c).s32 hr
      have hm : (s.cpu c).l "t" ∈ Q ((s.cpu c).l "i") := by
        have := hQ.chain ((s.cpu c).l "i"); rw [hf.2.2.2.2.1] at this
        exact this.head_mem hf.1
      have hne : (s.cpu c).l "i" ≠ (s.cpu k).l "i" := by
        rw [hf.2.2.2.1, hi]; exact other_head_idx h hck hkc hcc hpN _ hf.2.2.1
      exact hne (hQ.disj _ _ _ hm (e ▸ htm))
    · by_cases hd : (s.cpu c).pc = 64 ∨ (s.cpu c).pc = 67 ∨ (s.cpu c).pc = 68
      · have hm : (s.cpu c).l "t" ∈ Q ((s.cpu c).l "i") := mem_of_getLast? ((hQ.cpus c).last hd)
        exact other_i h hQ hck hkc hi hpN (by omega) (hQ.disj _ _ _ hm (e ▸ htm))
      · have hce : enq (s.cpu c) ((s.cpu c).l "t") := ⟨rfl, by omega, by omega⟩
        have := hQ.ownNQ c _ ((s.cpu k).l "i") (Or.inr (Or.inr (Or.inr (Or.inr hce))))
          (fun hin => hd (by unfold insDone at hin; omega))
        exact this (e ▸ htm)
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q', ?_⟩
  · have := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at this ⊢; exact this
  · simp [holding, hp]
  · refine roles_upd k _ _ (fun c _ => (h.roles c).congr fun τ _ => hst τ)
      (((h.roles k).congr fun τ _ => hst τ).transfer ?_ ?_ ?_ ?_) <;>
      intro τ <;> simp [arr, popped, run, pre, enq, hp]
  · exact actO_upd k _ _ h.actO (fun τ hs => Or.inl (by simpa [hst] using hs)) (fun τ ho _ => (hown' τ).2 ho)
  · exact ownU_upd k _ h.ownU (fun τ ho => Or.inl ((hown' τ).1 ho))
  · refine ⟨fun j => ?_, fun j => ?_, fun j j' τ h1 h2 => ?_, fun j a' hl hns' => ?_, fun j τ hm hni => ?_,
            fun τ hs => ?_, fun c τ j ho hni => ?_, fun c => ?_⟩
    · show Chain (Nxt _) ((s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "qhead" j) (Q' j)
      rw [hhd]
      by_cases hj : j = (s.cpu k).l "i"
      · subst hj; simp only [Q', ite_true]
        refine hchain.append_last (hQ.nodup _) ha (fun x _ hxa b => ?_) ?_ ht ?_
        · have hx : x ≠ (s.cpu k).l "tl" := fun e => hxa (e.trans hta)
          simp [Nxt, Store.set_def, hx]
        · show (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "qnext" a = (s.cpu k).l "t"
          rw [← hta]; exact hnxtl
        · show (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "qnext" ((s.cpu k).l "t") = 0
          rw [hnx _ httl]; exact hn0
      · simp only [Q', hj, ite_false]
        refine (hQ.chain j).congr_on fun x hx b => ?_
        have hxt : x ≠ (s.cpu k).l "tl" := fun e => hj (hQ.disj j _ x hx (e ▸ htm))
        simp [Nxt, Store.set_def, hxt]
    · by_cases hj : j = (s.cpu k).l "i"
      · simp only [Q', hj, ite_true]
        refine List.nodup_append.2 ⟨hQ.nodup _, by simp, fun x hx y hy e => ?_⟩
        simp at hy; subst hy; exact hnq _ (e ▸ hx)
      · simp only [Q', hj, ite_false]; exact hQ.nodup j
    · rcases (hQ'mem j τ).1 h1 with ⟨e1, m1 | e⟩ | ⟨ne1, m1⟩ <;>
        rcases (hQ'mem j' τ).1 h2 with ⟨e2, m2 | e'⟩ | ⟨ne2, m2⟩
      · exact e1.trans e2.symm
      · exact e1.trans e2.symm
      · exact (ne2 ((hQ.disj j j' τ m1 m2).symm.trans e1)).elim
      · exact e1.trans e2.symm
      · exact e1.trans e2.symm
      · exact absurd (e ▸ m2) (hnq j')
      · exact (ne1 ((hQ.disj j j' τ m1 m2).trans e2)).elim
      · exact absurd (e' ▸ m1) (hnq j)
      · exact hQ.disj j j' τ m1 m2
    · by_cases hj : j = (s.cpu k).l "i"
      · subst hj; refine absurd ?_ (hns' k); simp only [upd_same]; exact ⟨rfl, Or.inr rfl⟩
      · show (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "qtail" j = a'
        rw [htl']
        simp only [Q', hj, ite_false] at hl
        refine hQ.tail j a' hl fun c hs => ?_
        by_cases hck : c = k
        · subst hck; simp [stale, hp] at hs
        · exact hns' c (by simp only [upd_ne _ _ _ _ hck]; exact hs)
    · have hm' : τ ∈ Q j ∨ (j = (s.cpu k).l "i" ∧ τ = (s.cpu k).l "t") := by
        rcases (hQ'mem j τ).1 hm with ⟨e1, m1 | e⟩ | ⟨_, m1⟩
        · exact Or.inl m1
        · exact Or.inr ⟨e1, e⟩
        · exact Or.inl m1
      rcases hm' with m1 | ⟨_, e⟩
      · have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
          by_cases hck : c = k
          · subst hck; exact hnq j (hc.1 ▸ m1)
          · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
        obtain ⟨hs, hno'⟩ := hQ.memS j τ m1 hni'
        refine ⟨?_, fun c hc => ?_⟩
        · show (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "state" τ = RUNNABLE
          rw [hst]; exact hs
        by_cases hck : c = k
        · subst hck; simp only [upd_same] at hc; exact hno' c ((hown' τ).1 hc)
        · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
      · subst e; exact absurd (by simp only [upd_same]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩) (hni k)
    · change (s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")) "state" τ = RUNNABLE at hs
      rw [hst] at hs
      rcases hQ.runQ τ hs with ⟨j, hm⟩ | ⟨c, hc⟩
      · refine Or.inl ⟨j, (hQ'mem j τ).2 ?_⟩
        by_cases hj : j = (s.cpu k).l "i"
        · exact Or.inl ⟨hj, Or.inl hm⟩
        · exact Or.inr ⟨hj, hm⟩
      · refine Or.inr ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [popped, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at ho hni
        exact absurd ⟨own_t ho, Or.inr (Or.inl rfl)⟩ hni
      · simp only [upd_ne _ _ _ _ hck] at ho hni
        intro hm
        have hne : τ ≠ (s.cpu k).l "t" := fun e => hck (honly c (e ▸ ho))
        rcases (hQ'mem j τ).1 hm with ⟨_, m1 | e⟩ | ⟨_, m1⟩
        · exact hQ.ownNQ c τ j ho hni m1
        · exact hne e
        · exact hQ.ownNQ c τ j ho hni m1
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]
        simp [CpuOK, hp, Q', Store.set_def, httl]; exact ⟨ht, hpN, hi, hn0⟩
      · simp only [upd_ne _ _ _ _ hck]
        refine ((hQ.cpus c).congr_Q fun hr => ?_).congr (fun _ _ _ => hhd _) (fun _ _ _ => htl' _)
          (fun hr => hnx _ (hother c hck hr))
        simp only [Q', other_i h hQ hck hkc hi hpN (by omega), ite_false]

/-- Writing the tail (pc 67): the tail word catches up with the chain. -/
theorem Inv.tailStore {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 67) :
    Inv { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t"),
                 cpu := upd s.cpu k { s.cpu k with pc := 68 } } := by
  obtain ⟨Q, hQ⟩ := h.q
  have hcpu := hQ.cpus k
  have ht : (s.cpu k).l "t" ≠ 0 := hcpu.tEnq (by omega)
  have hpN := hcpu.pIns (by omega)
  have hi := hcpu.iIns (by omega)
  have hn0 := hcpu.next0 (by omega)
  have hlast := hcpu.last (Or.inr (Or.inl hp))
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hst : ∀ τ, (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "state" τ = s.g "state" τ :=
    fun τ => by simp [Store.set_def]
  have hhd : ∀ i, (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qhead" i = s.g "qhead" i :=
    fun i => by simp [Store.set_def]
  have hnx : ∀ a, (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qnext" a = s.g "qnext" a :=
    fun a => by simp [Store.set_def]
  have htl : ∀ i, i ≠ (s.cpu k).l "i" →
      (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qtail" i = s.g "qtail" i :=
    fun i hi' => by simp [Store.set_def, hi']
  have htlk : (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qtail" ((s.cpu k).l "i") = (s.cpu k).l "t" := by
    simp [Store.set_def]
  have hown' : ∀ τ, own { s.cpu k with pc := 68 } τ ↔ own (s.cpu k) τ := by
    intro τ; simp [own, arr, popped, run, pre, enq, hp]
  have hins' : ∀ τ, insDone { s.cpu k with pc := 68 } τ ↔ insDone (s.cpu k) τ := by
    intro τ; simp [insDone, hp]
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q, ?_⟩
  · have := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at this ⊢; exact this
  · simp [holding, hp]
  · refine roles_upd k _ _ (fun c _ => (h.roles c).congr fun τ _ => hst τ)
      (((h.roles k).congr fun τ _ => hst τ).transfer ?_ ?_ ?_ ?_) <;>
      intro τ <;> simp [arr, popped, run, pre, enq, hp]
  · exact actO_upd k _ _ h.actO (fun τ hs => Or.inl (by simpa [hst] using hs)) (fun τ ho _ => (hown' τ).2 ho)
  · exact ownU_upd k _ h.ownU (fun τ ho => Or.inl ((hown' τ).1 ho))
  · refine ⟨fun j => ?_, hQ.nodup, hQ.disj, fun j a hl hns => ?_, fun j τ hm hni => ?_,
            fun τ hs => ?_, fun c τ j ho hni => ?_, fun c => ?_⟩
    · show Chain (Nxt _) ((s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qhead" j) (Q j)
      rw [hhd]; exact (hQ.chain j).congr_on fun a _ b => by simp [Nxt, hnx]
    · by_cases hj : j = (s.cpu k).l "i"
      · subst hj
        show (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qtail" ((s.cpu k).l "i") = a
        rw [htlk]; exact Option.some.inj (hlast.symm.trans hl)
      · show (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "qtail" j = a
        rw [htl j hj]
        refine hQ.tail j a hl fun c hs => ?_
        by_cases hck : c = k
        · subst hck; exact hj hs.1.symm
        · exact hns c (by simp only [upd_ne _ _ _ _ hck]; exact hs)
    · have hni' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
        by_cases hck : c = k
        · subst hck; exact hni c (by simp only [upd_same]; exact (hins' τ).2 hc)
        · exact hni c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      obtain ⟨hs, hno'⟩ := hQ.memS j τ hm hni'
      refine ⟨?_, fun c hc => ?_⟩
      · show (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "state" τ = RUNNABLE
        rw [hst]; exact hs
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hno' c ((hown' τ).1 hc)
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
    · change (s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t")) "state" τ = RUNNABLE at hs
      rw [hst] at hs
      rcases hQ.runQ τ hs with hm | ⟨c, hc⟩
      · exact Or.inl hm
      · refine Or.inr ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [popped, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at ho hni
        exact hQ.ownNQ c τ j ((hown' τ).1 ho) (fun hin => hni ((hins' τ).2 hin))
      · simp only [upd_ne _ _ _ _ hck] at ho hni; exact hQ.ownNQ c τ j ho hni
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]
        simp [CpuOK, hp, Store.set_def]; exact ⟨ht, hpN, hi, hn0, hlast⟩
      · simp only [upd_ne _ _ _ _ hck]
        refine (hQ.cpus c).congr (fun _ _ _ => hhd _) (fun hr p' hp' => ?_) (fun _ => hnx _)
        exact htl _ (hi ▸ other_head_idx h hck hkc (refsTail_inCrit hr) hpN p' hp')

/-- Popping the head (pc 32): the FIFO loses its head, which `k` now
holds, still RUNNABLE, pending the claim. -/
theorem Inv.pop {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 32) :
    Inv { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx"),
                 cpu := upd s.cpu k { s.cpu k with pc := 33 } } := by
  obtain ⟨Q, hQ⟩ := h.q
  have hcpu := hQ.cpus k
  obtain ⟨hf, hnx⟩ := hcpu.s32 hp
  obtain ⟨ht, _, hlvl, hi, hhead, _⟩ := hf
  have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
  have hchain := hQ.chain ((s.cpu k).l "i")
  rw [hhead] at hchain
  obtain ⟨h', L', hQi, hsucc, hc'⟩ := hchain.uncons ht
  have hh' : h' = (s.cpu k).l "nx" := hsucc.symm.trans hnx.symm
  subst hh'
  have hmemt : (s.cpu k).l "t" ∈ Q ((s.cpu k).l "i") := by rw [hQi]; exact List.mem_cons_self
  have htL : (s.cpu k).l "t" ∉ L' := by
    have := hQ.nodup ((s.cpu k).l "i"); rw [hQi] at this; exact (List.nodup_cons.1 this).1
  have hni : ∀ c, ¬ insDone (s.cpu c) ((s.cpu k).l "t") := fun c hin => by
    by_cases hck : c = k
    · subst hck; simp [insDone, hp] at hin
    · have hr : 60 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 68 := by unfold insDone at hin; omega
      have hm : (s.cpu c).l "t" ∈ Q ((s.cpu c).l "i") :=
        mem_of_getLast? ((hQ.cpus c).last (by unfold insDone at hin; omega))
      rw [hin.1] at hm
      exact other_i h hQ hck hkc hi hlvl hr (hQ.disj _ _ _ hm hmemt)
  obtain ⟨hst0, hno⟩ := hQ.memS _ _ hmemt hni
  have hst : ∀ τ, (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "state" τ = s.g "state" τ :=
    fun τ => by simp [Store.set_def]
  have hnx' : ∀ a, (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "qnext" a = s.g "qnext" a :=
    fun a => by simp [Store.set_def]
  have htl : ∀ i, (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "qtail" i = s.g "qtail" i :=
    fun i => by simp [Store.set_def]
  have hhd : ∀ i, i ≠ (s.cpu k).l "i" →
      (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "qhead" i = s.g "qhead" i :=
    fun i hi' => by simp [Store.set_def, hi']
  have hhdk : (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "qhead" ((s.cpu k).l "i") = (s.cpu k).l "nx" := by
    simp [Store.set_def]
  let Q' : Nat → List Nat := fun j => if j = (s.cpu k).l "i" then L' else Q j
  have hQ'sub : ∀ j τ, τ ∈ Q' j → τ ∈ Q j ∧ τ ≠ (s.cpu k).l "t" := by
    intro j τ hm; by_cases hj : j = (s.cpu k).l "i"
    · subst hj; simp only [Q', ite_true] at hm
      exact ⟨by rw [hQi]; exact List.mem_cons_of_mem _ hm, fun e => htL (e ▸ hm)⟩
    · simp only [Q', hj, ite_false] at hm
      exact ⟨hm, fun e => hj (hQ.disj j _ τ hm (e ▸ hmemt))⟩
  have hown' : ∀ τ, own { s.cpu k with pc := 33 } τ ↔ (s.cpu k).l "t" = τ := by
    intro τ; simp [own, arr, popped, run, pre, enq]
    intro e; exact e ▸ ht
  refine Inv.mk' k _ _ h rfl (fun q => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ⟨Q', ?_⟩
  · have := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at this ⊢; exact this
  · simp [holding, hp]
  · refine roles_upd k _ _ (fun c _ => (h.roles c).congr fun τ _ => hst τ) ?_
    refine ⟨fun τ ha => ?_, fun τ hp' => ?_, fun τ hr => ?_, fun τ hp' => ?_⟩
    · simp [arr] at ha
    · have := hp'.1; simp at this; subst this; rw [hst]; exact hst0
    · simp [run] at hr
    · simp [pre, enq] at hp'
  · refine actO_upd k _ _ h.actO (fun τ hs => Or.inl (by simpa [hst] using hs)) (fun τ ho _ => ?_)
    exact absurd (own_pc ho) (by omega)
  · exact ownU_upd k _ h.ownU (fun τ ho => Or.inr (by rw [← (hown' τ).1 ho]; exact hno))
  · refine ⟨fun j => ?_, fun j => ?_, fun j j' τ h1 h2 => ?_, fun j a hl hns => ?_, fun j τ hm hni' => ?_,
            fun τ hs => ?_, fun c τ j ho hni' => ?_, fun c => ?_⟩
    · show Chain (Nxt _) ((s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "qhead" j) (Q' j)
      by_cases hj : j = (s.cpu k).l "i"
      · subst hj; rw [hhdk]; simp only [Q', ite_true]
        exact hc'.congr_on fun a _ b => by simp [Nxt, hnx']
      · rw [hhd j hj]; simp only [Q', hj, ite_false]
        exact (hQ.chain j).congr_on fun a _ b => by simp [Nxt, hnx']
    · by_cases hj : j = (s.cpu k).l "i"
      · simp only [Q', hj, ite_true]
        have := hQ.nodup ((s.cpu k).l "i"); rw [hQi] at this; exact (List.nodup_cons.1 this).2
      · simp only [Q', hj, ite_false]; exact hQ.nodup j
    · exact hQ.disj j j' τ (hQ'sub j τ h1).1 (hQ'sub j' τ h2).1
    · show (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "qtail" j = a
      rw [htl]
      have hl' : (Q j).getLast? = some a := by
        by_cases hj : j = (s.cpu k).l "i"
        · subst hj; simp only [Q', ite_true] at hl; rw [hQi, List.getLast?_cons, hl]; rfl
        · simpa only [Q', hj, ite_false] using hl
      refine hQ.tail j a hl' fun c hs => ?_
      by_cases hck : c = k
      · subst hck; simp [stale, hp] at hs
      · exact hns c (by simp only [upd_ne _ _ _ _ hck]; exact hs)
    · obtain ⟨m1, hne⟩ := hQ'sub j τ hm
      have hni'' : ∀ c, ¬ insDone (s.cpu c) τ := fun c hc => by
        by_cases hck : c = k
        · subst hck; simp [insDone, hp] at hc
        · exact hni' c (by simp only [upd_ne _ _ _ _ hck]; exact hc)
      obtain ⟨hs, hno'⟩ := hQ.memS j τ m1 hni''
      refine ⟨?_, fun c hc => ?_⟩
      · show (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "state" τ = RUNNABLE
        rw [hst]; exact hs
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hne ((hown' τ).1 hc).symm
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hno' c hc
    · change (s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx")) "state" τ = RUNNABLE at hs
      rw [hst] at hs
      rcases hQ.runQ τ hs with ⟨j, hm⟩ | ⟨c, hc⟩
      · by_cases e : τ = (s.cpu k).l "t"
        · subst e; exact Or.inr ⟨k, by simp only [upd_same]; exact ⟨rfl, ht, Or.inl rfl⟩⟩
        · refine Or.inl ⟨j, ?_⟩
          by_cases hj : j = (s.cpu k).l "i"
          · subst hj; simp only [Q', ite_true]
            rw [hQi] at hm
            rcases List.mem_cons.1 hm with e' | hm'
            · exact absurd e' e
            · exact hm'
          · simp only [Q', hj, ite_false]; exact hm
      · refine Or.inr ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [popped, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at ho hni'
        rw [← (hown' τ).1 ho]
        intro hm; exact (hQ'sub j _ hm).2 rfl
      · simp only [upd_ne _ _ _ _ hck] at ho hni'
        intro hm; exact hQ.ownNQ c τ j ho hni' (hQ'sub j τ hm).1
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]
        simp [CpuOK]; exact ht
      · simp only [upd_ne _ _ _ _ hck]
        refine ((hQ.cpus c).congr_Q fun hr => ?_).congr (fun hr p' hp' => ?_) (fun _ _ _ => htl _) (fun _ => hnx' _)
        · simp only [Q', other_i h hQ hck hkc hi hlvl (by omega), ite_false]
        · exact hhd _ (hi ▸ other_head_idx h hck hkc (refsHead_inCrit hr) hlvl p' hp')


/-! ## Every step preserves the invariant -/

/-- The simp set that evaluates one step of `prog` at a known pc. -/
macro "step_simp" hp:ident : tactic =>
  `(tactic| simp [step, prog_eq, $hp:ident, execInstr, Expr.eval, Ref.eval, Cond.eval,
                  stateOf, qnextOf, qheadAt, qtailAt, lkNext, lkOwner, idx, Ref.at, Ref.scalar])

/-- A step that changes only `k`'s locals or pc and no role: every
obligation of `Inv.local` is discharged by evaluation at the pc. -/
macro "local_step" k:ident h:ident hp:ident : tactic =>
  `(tactic| (
      refine Inv.local $k _ $h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, $hp:ident, upd_apply]
      · intro τ; simp [popped, $hp:ident, upd_apply]
      · intro τ; simp [insDone, $hp:ident, upd_apply]
      · intro i; simp [stale, $hp:ident, upd_apply]
      · have hl := ($h).lock.2.1 $k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, upd_apply]
      · have hr := ($h).roles $k
        (simp [RoleOK, arr, popped, run, pre, enq, $hp:ident, upd_apply] at hr ⊢) <;> exact hr
      · intro Q hf
        (simp [CpuOK, found, notFound, $hp:ident, upd_apply] at hf ⊢) <;> first | exact hf | omega))

theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  lock := ⟨fun _ => Nat.le_refl _, fun c => by simp [init, LockCpu, holding, freshSv, inCrit],
           fun c c' _ hc => by simp [init, holding] at hc⟩
  roles := fun c => RoleOK.of_noown fun τ ho => by simp [init, own, arr, popped, run, pre, enq] at ho
  actO := fun τ hs => by simp [init, WAKING, RUNNING] at hs
  ownU := fun c c' τ ho _ => by simp [init, own, arr, popped, run, pre, enq] at ho
  q := ⟨fun _ => [], {
    chain := fun i => by simp [init]; exact .nil
    nodup := fun _ => List.nodup_nil
    disj := fun _ _ _ h => by simp at h
    tail := fun _ _ h => by simp at h
    memS := fun _ _ h => by simp at h
    runQ := fun τ h => by simp [init, RUNNABLE] at h
    ownNQ := fun _ _ _ _ _ h => by simp at h
    cpus := fun c => by simp [init, CpuOK] }⟩

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  obtain ⟨Q0, hQ0⟩ := h.q
  have hk := hQ0.cpus k
  rcases (by omega : (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3 ∨
      (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨ (s.cpu k).pc = 7 ∨ (s.cpu k).pc = 8 ∨
      (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨ (s.cpu k).pc = 11 ∨ (s.cpu k).pc = 12 ∨
      (s.cpu k).pc = 13 ∨ (s.cpu k).pc = 14 ∨ (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 16 ∨
      (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 20 ∨
      (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 23 ∨ (s.cpu k).pc = 24 ∨
      (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 28 ∨
      (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 31 ∨ (s.cpu k).pc = 32 ∨
      (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 36 ∨
      (s.cpu k).pc = 37 ∨ (s.cpu k).pc = 38 ∨ (s.cpu k).pc = 39 ∨ (s.cpu k).pc = 40 ∨
      (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 44 ∨
      (s.cpu k).pc = 45 ∨ (s.cpu k).pc = 46 ∨ (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 48 ∨
      (s.cpu k).pc = 49 ∨ (s.cpu k).pc = 50 ∨ (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 52 ∨
      (s.cpu k).pc = 53 ∨ (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 56 ∨
      (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 58 ∨ (s.cpu k).pc = 59 ∨ (s.cpu k).pc = 60 ∨
      (s.cpu k).pc = 61 ∨ (s.cpu k).pc = 62 ∨ (s.cpu k).pc = 63 ∨ (s.cpu k).pc = 64 ∨
      (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 66 ∨ (s.cpu k).pc = 67 ∨ (s.cpu k).pc = 68 ∨
      (s.cpu k).pc = 69 ∨ (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 71 ∨ (s.cpu k).pc = 72 ∨
      73 ≤ (s.cpu k).pc) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · -- 0: br tt
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 1 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 1: choose op
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 2, l := upd (s.cpu k).l "op" (if v < 2 then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; local_step k h hp
  · -- 2: branch on op == 0
    by_cases hop : (s.cpu k).l "op" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 3 } } := by step_simp hp; simp [hop]
      rw [e]; local_step k h hp
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 11 } } := by step_simp hp; simp [hop]
      rw [e]; local_step k h hp
  · -- 3: choose t
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 4, l := upd (s.cpu k).l "t" (if v < NTHREADS then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · simp [LockCpu, holding, freshSv, inCrit]
    · simp [holding]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK, upd_apply, NTHREADS]; by_cases hv : v < 64 <;> simp [hv]
  · -- 4: t = t + 1
    have ht := hk.t4 hp
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 5, l := upd (s.cpu k).l "t" ((s.cpu k).l "t" + 1) } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 5: the wake CAS
    by_cases h0 : s.g "state" ((s.cpu k).l "t") = BLOCKED
    · have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") WAKING, cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "old" BLOCKED } } := by step_simp hp; simp [h0]
      rw [e]; exact Inv.arrive k h hp h0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "old" (s.g "state" ((s.cpu k).l "t")) } } := by step_simp hp; simp [h0]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp, upd_apply, h0]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · simp [LockCpu, holding, freshSv, inCrit]
      · simp [holding]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq, upd_apply, h0] at ho
      · intro Q hf; simp [CpuOK, hp, upd_apply] at hf ⊢; exact hf
  · -- 6: branch on the CAS result
    by_cases hold : (s.cpu k).l "old" = BLOCKED
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 7 } } := by step_simp hp; simp [hold]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp, hold]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · simp [LockCpu, holding, freshSv, inCrit]
      · simp [holding]
      · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp, hold] at hr ⊢; exact hr
      · intro Q hf; simp [CpuOK, hp] at hf ⊢; exact hf
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 9 } } := by step_simp hp; simp [hold]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp, hold]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · simp [LockCpu, holding, freshSv, inCrit]
      · simp [holding]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
      · intro Q hf; simp [CpuOK, hp] at hf ⊢; exact hf
  · -- 7: mode = 1
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 8, l := upd (s.cpu k).l "mode" 1 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 8: jmp 10
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 10 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 9: mode = 0
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 10, l := upd (s.cpu k).l "mode" 0 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 10: jmp 49
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 49 } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · simp [LockCpu, holding, freshSv, inCrit]
    · simp [holding]
    · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp] at hr ⊢
      exact fun hm => Or.inl (hr hm)
    · intro Q hf; simp [CpuOK, hp] at hf ⊢; omega
  · -- 11: choose q
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 12, l := upd (s.cpu k).l "q" (if v < NQUEUES then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; local_step k h hp
  · -- 12: preempt_disable
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 13 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 13: take a ticket
    have e : step prog s k v = { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1), cpu := upd s.cpu k { s.cpu k with pc := 14, l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by step_simp hp
    rw [e]; exact Inv.lockTake k h 14 (Or.inl ⟨hp, rfl⟩)
  · -- 14: sv = owner
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 15, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 15: spin test
    by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 19 } } := by step_simp hp; simp [hc]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
      · intro Q hf; simp [CpuOK, hp] at hf ⊢
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 16 } } := by step_simp hp; simp [hc]
      rw [e]; local_step k h hp
  · -- 16: pause
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 17 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 17: sv = owner, again
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 18, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 18: back to the test
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 15 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 19: p = 0
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 20, l := upd (s.cpu k).l "p" 0 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 20: t = 0
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 21, l := upd (s.cpu k).l "t" 0 } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
    · simp [holding, hp]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK, notFound, found, emptyBelow, upd_apply, hk.p20 hp]
  · -- 21: loop test
    have hs := hk.s21 (Or.inl hp)
    by_cases hlt : (s.cpu k).l "p" < NPRIO
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 22 } } := by step_simp hp; simp [hlt]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
      · intro Q _; simp [CpuOK]
        rcases hs with hs | hs
        · exact ⟨hs, hlt⟩
        · exact absurd hs.2.1 (by omega)
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 30 } } := by step_simp hp; simp [hlt]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
      · intro Q _; simp [CpuOK]
        rcases hs with hs | hs
        · exact Or.inl hs.1
        · exact Or.inr hs
  · -- 22: i = q * NPRIO + p
    have hs := hk.s22 hp
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 23, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * NPRIO + (s.cpu k).l "p") } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
    · simp [holding, hp]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK, notFound, upd_apply]; exact ⟨hs.1, hs.2⟩
  · -- 23: t = qhead[i]
    have hs := hk.s23 hp
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 24, l := upd (s.cpu k).l "t" (s.g "qhead" ((s.cpu k).l "i")) } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
    · simp [holding, hp]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK, upd_apply]; exact ⟨hs.2.1, hs.2.2, hs.1.2.2⟩
  · -- 24: branch on t != 0
    have hs := hk.s24 (Or.inl hp)
    by_cases ht : (s.cpu k).l "t" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 28 } } := by step_simp hp; simp [ht]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
      · intro Q _; simp [CpuOK]
        refine ⟨ht, hs.1, emptyBelow_succ hs.2.2.2 ?_⟩
        rw [← hs.2.1, hs.2.2.1]; exact ht
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 25 } } := by step_simp hp; simp [ht]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
      · intro Q _; simp [CpuOK]; exact ⟨hs, ht⟩
  · -- 25: lvl = p
    have hs := hk.s24 (Or.inr hp)
    have ht := hk.s25 hp
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 26, l := upd (s.cpu k).l "lvl" ((s.cpu k).l "p") } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
    · simp [holding, hp]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK, upd_apply]; exact ⟨ht, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  · -- 26: p = NPRIO
    have hs := hk.s26 hp
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 27, l := upd (s.cpu k).l "p" NPRIO } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
    · simp [holding, hp]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK, found, upd_apply]
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
      exact ⟨a1, by omega, a4, a5, a6⟩
  · -- 27: jmp 29
    have hs := hk.s27 hp
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 29 } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
    · simp [holding, hp]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK]; exact Or.inr hs
  · -- 28: p = p + 1
    have hs := hk.s28 hp
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 29, l := upd (s.cpu k).l "p" ((s.cpu k).l "p" + 1) } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
    · simp [holding, hp]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK, notFound, found, upd_apply]
      exact Or.inl ⟨hs.1, by omega, hs.2.2⟩
  · -- 29: jmp 21
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 21 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 30: branch on t != 0 (found?)
    have hs := hk.s30 hp
    by_cases ht : (s.cpu k).l "t" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 34 } } := by step_simp hp; simp [ht]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; (simp [own, arr, popped, run, pre, enq, hp, ht]) <;> omega
      · intro τ; (simp [popped, hp, ht]) <;> omega
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · exact RoleOK.of_noown fun τ ho => by (simp [own, arr, popped, run, pre, enq, ht] at ho) <;> omega
      · intro Q _; simp [CpuOK]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 31 } } := by step_simp hp; simp [ht]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
      · intro Q _; simp [CpuOK]
        rcases hs with hs | hs
        · exact absurd hs ht
        · exact hs
  · -- 31: nx = qnext[t]
    have hs := hk.s31 hp
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 32, l := upd (s.cpu k).l "nx" (s.g "qnext" ((s.cpu k).l "t")) } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
    · simp [holding, hp]
    · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq] at ho
    · intro Q _; simp [CpuOK, found, upd_apply] at hs ⊢; exact hs
  · -- 32: pop the head
    have e : step prog s k v = { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "nx"), cpu := upd s.cpu k { s.cpu k with pc := 33 } } := by step_simp hp
    rw [e]; exact Inv.pop k h hp
  · -- 33: jmp 34
    have ht := hk.tPop (Or.inl hp)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 34 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 34: branch on t != 0 (claim?)
    by_cases ht : (s.cpu k).l "t" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 37 } } := by step_simp hp; simp [ht]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; (simp [own, arr, popped, run, pre, enq, hp, ht]) <;> omega
      · intro τ; (simp [popped, hp, ht]) <;> omega
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · exact RoleOK.of_noown fun τ ho => by (simp [own, arr, popped, run, pre, enq, ht] at ho) <;> omega
      · intro Q _; simp [CpuOK]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 35 } } := by step_simp hp; simp [ht]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp] at hr ⊢; exact hr
      · intro Q _; simp [CpuOK]; exact ht
  · -- 35: the claim CAS
    have ht := hk.tPop (Or.inr hp)
    have hst : s.g "state" ((s.cpu k).l "t") = RUNNABLE := (h.roles k).2.1 _ ⟨rfl, ht, Or.inr (Or.inr hp)⟩
    have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") RUNNING, cpu := upd s.cpu k { s.cpu k with pc := 36, l := upd (s.cpu k).l "old" RUNNABLE } } := by step_simp hp; simp [hst]
    rw [e]; exact Inv.claim k h hp
  · -- 36: jmp 37
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 37 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 37: release
    have e : step prog s k v = { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1), cpu := upd s.cpu k { s.cpu k with pc := 38, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by step_simp hp
    rw [e]; exact Inv.lockServe k h 38 (Or.inl ⟨hp, rfl⟩)
  · -- 38: preempt_enable
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 39 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 39: branch on t != 0 (run?)
    by_cases ht : (s.cpu k).l "t" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 48 } } := by step_simp hp; simp [ht]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; (simp [own, arr, popped, run, pre, enq, hp, ht]) <;> omega
      · intro τ; (simp [popped, hp, ht]) <;> omega
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · simp [LockCpu, holding, freshSv, inCrit]
      · simp [holding]
      · exact RoleOK.of_noown fun τ ho => by (simp [own, arr, popped, run, pre, enq, ht] at ho) <;> omega
      · intro Q _; simp [CpuOK]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 40 } } := by step_simp hp; simp [ht]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · simp [LockCpu, holding, freshSv, inCrit]
      · simp [holding]
      · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp] at hr ⊢; exact hr
      · intro Q _; simp [CpuOK]; exact ht
  · -- 40: running
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 41 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 41: choose b
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 42, l := upd (s.cpu k).l "b" (if v < 2 then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; local_step k h hp
  · -- 42: branch on b == 0
    by_cases hb : (s.cpu k).l "b" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 43 } } := by step_simp hp; simp [hb]
      rw [e]; local_step k h hp
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 45 } } := by step_simp hp; simp [hb]
      rw [e]; local_step k h hp
  · -- 43: mode = 1 (yield)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 44, l := upd (s.cpu k).l "mode" 1 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 44: jmp 47
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 47 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 45: block
    have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") BLOCKED, cpu := upd s.cpu k { s.cpu k with pc := 46 } } := by step_simp hp
    rw [e]; exact Inv.block k h hp
  · -- 46: mode = 0
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 47, l := upd (s.cpu k).l "mode" 0 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 47: jmp 49
    have ht := hk.tRun (by omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 49 } } := by step_simp hp
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      intro e _; rw [← e]; exact ht
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · simp [LockCpu, holding, freshSv, inCrit]
    · simp [holding]
    · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp] at hr ⊢
      exact fun hm => Or.inr (hr ht hm)
    · intro Q hf; simp [CpuOK, hp] at hf ⊢; exact fun _ => hf
  · -- 48: mode = 0 (nothing picked)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 49, l := upd (s.cpu k).l "mode" 0 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 49: branch on mode == 1
    by_cases hm : (s.cpu k).l "mode" = 1
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 50 } } := by step_simp hp; simp [hm]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp, hm]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · simp [LockCpu, holding, freshSv, inCrit]
      · simp [holding]
      · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp, hm] at hr ⊢; exact hr
      · intro Q hf; simp [CpuOK, hp, hm] at hf ⊢; exact hf
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 72 } } := by step_simp hp; simp [hm]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp, hm]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · simp [LockCpu, holding, freshSv, inCrit]
      · simp [holding]
      · exact RoleOK.of_noown fun τ ho => by simp [own, arr, popped, run, pre, enq, hm] at ho
      · intro Q _; simp [CpuOK]
  · -- 50: choose p
    have ht := hk.tEnq (by omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 51, l := upd (s.cpu k).l "p" (if v < NPRIO then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro τ; simp [own, arr, popped, run, pre, enq, hp]
    · intro τ; simp [popped, hp]
    · intro τ; simp [insDone, hp]
    · intro i; simp [stale, hp]
    · simp [LockCpu, holding, freshSv, inCrit]
    · simp [holding]
    · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp] at hr ⊢; exact hr
    · intro Q hf; simp [CpuOK, hp, upd_apply] at hf ⊢
      refine ⟨hf, ?_⟩
      by_cases hv : v < NPRIO <;> simp [hv]; exact NPRIO_pos
  · -- 51: choose q
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 52, l := upd (s.cpu k).l "q" (if v < NQUEUES then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; local_step k h hp
  · -- 52: preempt_disable
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 53 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 53: take a ticket
    have e : step prog s k v = { s with g := s.g.set "lk_next" ((s.cpu k).l "q") (s.g "lk_next" ((s.cpu k).l "q") + 1), cpu := upd s.cpu k { s.cpu k with pc := 54, l := upd (s.cpu k).l "tk" (s.g "lk_next" ((s.cpu k).l "q")) } } := by step_simp hp
    rw [e]; exact Inv.lockTake k h 54 (Or.inr ⟨hp, rfl⟩)
  · -- 54: sv = owner
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 55, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 55: spin test
    by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 59 } } := by step_simp hp; simp [hc]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp] at hr ⊢; exact hr
      · intro Q hf; simp [CpuOK, hp] at hf ⊢; exact hf
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 56 } } := by step_simp hp; simp [hc]
      rw [e]; local_step k h hp
  · -- 56: pause
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 57 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 57: sv = owner, again
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 58, l := upd (s.cpu k).l "sv" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 58: back to the test
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 55 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 59: i = q * NPRIO + p
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 60, l := upd (s.cpu k).l "i" ((s.cpu k).l "q" * NPRIO + (s.cpu k).l "p") } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 60: qnext[t] = 0
    have e : step prog s k v = { s with g := s.g.set "qnext" ((s.cpu k).l "t") 0, cpu := upd s.cpu k { s.cpu k with pc := 61 } } := by step_simp hp
    rw [e]; exact Inv.link0 k h hp
  · -- 61: hh = qhead[i]
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 62, l := upd (s.cpu k).l "hh" (s.g "qhead" ((s.cpu k).l "i")) } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 62: branch on hh == 0
    have hh := hk.hh62 hp
    by_cases h0 : (s.cpu k).l "hh" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 63 } } := by step_simp hp; simp [h0]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp] at hr ⊢; exact hr
      · intro Q hf; simp [CpuOK, hp] at hf ⊢
        obtain ⟨a1, a2, a3, a4, a5⟩ := hf
        exact ⟨a1, a2, a3, a4, by rw [← a5]; exact h0⟩
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 65 } } := by step_simp hp; simp [h0]
      rw [e]; refine Inv.local k _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro τ; simp [own, arr, popped, run, pre, enq, hp]
      · intro τ; simp [popped, hp]
      · intro τ; simp [insDone, hp]
      · intro i; simp [stale, hp]
      · have hl := h.lock.2.1 k; simp [LockCpu, holding, freshSv, inCrit, hp] at hl ⊢; omega
      · simp [holding, hp]
      · have hr := h.roles k; simp [RoleOK, arr, popped, run, pre, enq, hp] at hr ⊢; exact hr
      · intro Q hf; simp [CpuOK, hp] at hf ⊢
        obtain ⟨a1, a2, a3, a4, a5⟩ := hf
        exact ⟨a1, a2, a3, a4, by rw [← a5]; exact h0⟩
  · -- 63: qhead[i] = t
    have e : step prog s k v = { s with g := s.g.set "qhead" ((s.cpu k).l "i") ((s.cpu k).l "t"), cpu := upd s.cpu k { s.cpu k with pc := 64 } } := by step_simp hp
    rw [e]; exact Inv.headStore k h hp
  · -- 64: jmp 67
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 67 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 65: tl = qtail[i]
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 66, l := upd (s.cpu k).l "tl" (s.g "qtail" ((s.cpu k).l "i")) } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 66: qnext[tl] = t
    have e : step prog s k v = { s with g := s.g.set "qnext" ((s.cpu k).l "tl") ((s.cpu k).l "t"), cpu := upd s.cpu k { s.cpu k with pc := 67 } } := by step_simp hp
    rw [e]; exact Inv.tailLink k h hp
  · -- 67: qtail[i] = t
    have e : step prog s k v = { s with g := s.g.set "qtail" ((s.cpu k).l "i") ((s.cpu k).l "t"), cpu := upd s.cpu k { s.cpu k with pc := 68 } } := by step_simp hp
    rw [e]; exact Inv.tailStore k h hp
  · -- 68: state[t] = RUNNABLE
    have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") RUNNABLE, cpu := upd s.cpu k { s.cpu k with pc := 69 } } := by step_simp hp
    rw [e]; exact Inv.runnable k h hp
  · -- 69: release
    have e : step prog s k v = { s with g := s.g.set "lk_owner" ((s.cpu k).l "q") (s.g "lk_owner" ((s.cpu k).l "q") + 1), cpu := upd s.cpu k { s.cpu k with pc := 70, l := upd (s.cpu k).l "_" (s.g "lk_owner" ((s.cpu k).l "q")) } } := by step_simp hp
    rw [e]; exact Inv.lockServe k h 70 (Or.inr ⟨hp, rfl⟩)
  · -- 70: preempt_enable
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 71 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 71: jmp 72
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 72 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- 72: loop
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 0 } } := by step_simp hp
    rw [e]; local_step k h hp
  · -- off the end
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact h


/-! ## The theorems -/

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

theorem Nxt_functional {s : Sys n} {a b b' : Nat} (h1 : Nxt s a b) (h2 : Nxt s a b') : b = b' :=
  h1.symm.trans h2

/-- `τ` is on the FIFO at index `i`. -/
def onFifo (s : Sys n) (i τ : Nat) : Prop := ∃ L, Chain (Nxt s) (s.g "qhead" i) L ∧ τ ∈ L

theorem onFifo_mem {s : Sys n} {Q : Nat → List Nat} (hQ : QOK s Q) (i τ : Nat) :
    onFifo s i τ ↔ τ ∈ Q i := by
  constructor
  · rintro ⟨L, hc, hm⟩
    exact (Chain.unique (R := Nxt s) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hc (hQ.chain i)) ▸ hm
  · intro hm; exact ⟨_, hQ.chain i, hm⟩

/-- The FIFOs of every queue and level are duplicate-free and pairwise
disjoint: a thread is on at most one, at most once. -/
theorem queues_separate {s : Sys n} (h : Reach prog (init n) s) :
    (∀ i L, Chain (Nxt s) (s.g "qhead" i) L → L.Nodup) ∧
    (∀ i i' τ, onFifo s i τ → onFifo s i' τ → i = i') := by
  obtain ⟨Q, hQ⟩ := (inv_reach h).q
  refine ⟨fun i L hc => ?_, fun i i' τ h1 h2 => ?_⟩
  · rw [Chain.unique (R := Nxt s) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hc (hQ.chain i)]
    exact hQ.nodup i
  · exact hQ.disj i i' τ ((onFifo_mem hQ i τ).1 h1) ((onFifo_mem hQ i' τ).1 h2)

/-- RUNNABLE is exactly: on a FIFO with no CPU in the middle of
inserting it, or just popped and not yet claimed. -/
theorem runnable_iff {s : Sys n} (h : Reach prog (init n) s) (τ : Nat) :
    s.g "state" τ = RUNNABLE ↔
      ((∃ i, onFifo s i τ) ∧ ∀ c, ¬ insDone (s.cpu c) τ) ∨ ∃ c, popped (s.cpu c) τ := by
  have hi := inv_reach h
  obtain ⟨Q, hQ⟩ := hi.q
  constructor
  · intro hs
    rcases hQ.runQ τ hs with ⟨i, hm⟩ | hp
    · refine Or.inl ⟨⟨i, (onFifo_mem hQ i τ).2 hm⟩, fun c hin => ?_⟩
      have := (hi.roles c).2.2.2 τ (Or.inr ⟨hin.1, by unfold insDone at hin; omega, by unfold insDone at hin; omega⟩)
      rw [hs] at this; rcases this with e | e <;> exact absurd e (by decide)
    · exact Or.inr hp
  · rintro (⟨⟨i, hf⟩, hni⟩ | ⟨c, hp⟩)
    · exact (hQ.memS i τ ((onFifo_mem hQ i τ).1 hf) hni).1
    · exact (hi.roles c).2.1 τ hp

/-- A WAKING or RUNNING thread is owned by exactly one CPU. -/
theorem active_owned {s : Sys n} (h : Reach prog (init n) s) (τ : Nat)
    (hs : s.g "state" τ = WAKING ∨ s.g "state" τ = RUNNING) :
    ∃ c, own (s.cpu c) τ ∧ ∀ c', own (s.cpu c') τ → c' = c := by
  have hi := inv_reach h
  obtain ⟨c, hc⟩ := hi.actO τ hs
  exact ⟨c, hc, fun c' hc' => hi.ownU c' c τ hc' hc⟩

/-- An owned thread is on no FIFO, except inside the lock section that
is inserting it. -/
theorem owned_off_fifo {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (τ : Nat)
    (ho : own (s.cpu c) τ) (hni : ¬ insDone (s.cpu c) τ) : ∀ i, ¬ onFifo s i τ := by
  obtain ⟨Q, hQ⟩ := (inv_reach h).q
  intro i hf; exact hQ.ownNQ c τ i ho hni ((onFifo_mem hQ i τ).1 hf)

/-- A BLOCKED thread is owned by nobody and on no FIFO. -/
theorem blocked_nowhere {s : Sys n} (h : Reach prog (init n) s) (τ : Nat)
    (hb : s.g "state" τ = BLOCKED) : (∀ c, ¬ own (s.cpu c) τ) ∧ ∀ i, ¬ onFifo s i τ := by
  have hi := inv_reach h
  obtain ⟨Q, hQ⟩ := hi.q
  obtain ⟨h1, h2⟩ := blocked_free hi hQ hb
  exact ⟨h1, fun i hf => h2 i ((onFifo_mem hQ i τ).1 hf)⟩

/-- At the pop (pc 32), `t` is the head of level `lvl` of queue `q`
and every level above it is empty: the oldest thread at the highest
non-empty priority. -/
theorem take_is_best {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 32) :
    (s.cpu c).l "lvl" < NPRIO ∧
    (s.cpu c).l "i" = (s.cpu c).l "q" * NPRIO + (s.cpu c).l "lvl" ∧
    (∃ L, Chain (Nxt s) (s.g "qhead" ((s.cpu c).l "i")) ((s.cpu c).l "t" :: L)) ∧
    (∀ p', p' < (s.cpu c).l "lvl" → s.g "qhead" ((s.cpu c).l "q" * NPRIO + p') = 0) := by
  have hi := inv_reach h
  obtain ⟨Q, hQ⟩ := hi.q
  obtain ⟨⟨ht, _, hlvl, hidx, hhead, hemp⟩, _⟩ := (hQ.cpus c).s32 hp
  refine ⟨hlvl, hidx, ?_, hemp⟩
  have hc := hQ.chain ((s.cpu c).l "i")
  rw [hhead] at hc
  obtain ⟨_, L', hL, _, _⟩ := hc.uncons ht
  exact ⟨L', by rw [hhead, ← hL]; exact hc⟩

/-- The claim after a pop never fails: the popped thread is RUNNABLE
at the CAS, and the CAS has returned RUNNABLE afterwards. -/
theorem claim_wins {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 35 → s.g "state" ((s.cpu c).l "t") = RUNNABLE) ∧
    ((s.cpu c).pc = 36 → (s.cpu c).l "old" = RUNNABLE) := by
  have hi := inv_reach h
  obtain ⟨Q, hQ⟩ := hi.q
  refine ⟨fun hp => ?_, fun hp => (hQ.cpus c).old36 hp⟩
  exact (hi.roles c).2.1 _ ⟨rfl, (hQ.cpus c).tPop (Or.inr hp), Or.inr (Or.inr hp)⟩

/-- No two CPUs are inside the same queue's lock section. -/
theorem lock_exclusive {s : Sys n} (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c')) (hq : (s.cpu c).l "q" = (s.cpu c').l "q") :
    c = c' :=
  (inv_reach h).lock.mutex c c' hc hc' hq

/-! ## The section bound

A ranking function over the pcs of a lock section that every step
inside the section decreases, so a CPU takes at most `SECTION_MAX`
steps between its ticket being served and its release. The scan is
the only loop; its rank counts the levels not yet visited. -/

/-- Steps remaining, at most, in the lock section. -/
def rank (c : Cpu) : Nat :=
  if c.pc = 19 then 26 + 10 * NPRIO
  else if c.pc = 20 then 25 + 10 * NPRIO
  else if 21 ≤ c.pc ∧ c.pc ≤ 29 then
    (if c.l "t" ≠ 0 then
       (if c.pc = 24 then 14 else if c.pc = 25 then 13 else if c.pc = 26 then 12
        else if c.pc = 27 then 11 else if c.pc = 29 then 10 else 9)
     else 14 + (NPRIO - c.l "p") * 10 +
       (if c.pc = 21 then 9 else if c.pc = 22 then 8 else if c.pc = 23 then 7
        else if c.pc = 24 then 6 else if c.pc = 28 then 2 else if c.pc = 29 then 10 else 0))
  else if 30 ≤ c.pc ∧ c.pc ≤ 37 then 38 - c.pc
  else if 59 ≤ c.pc ∧ c.pc ≤ 69 then 70 - c.pc
  else 0

/-- The bound, in model steps. The first concrete value for CORE_MAX:
the run-queue lock class is held for at most this many. -/
def SECTION_MAX : Nat := 26 + 10 * NPRIO

theorem rank_le (c : Cpu) : rank c ≤ SECTION_MAX := by
  unfold rank SECTION_MAX
  (split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
   (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split)) <;> omega

/-- Every step inside a lock section decreases the rank. -/
theorem rank_dec {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hin : inCrit (s.cpu k)) (hin' : inCrit ((step prog s k v).cpu k)) :
    rank ((step prog s k v).cpu k) < rank (s.cpu k) := by
  obtain ⟨Q, hQ⟩ := h.q
  have hk := hQ.cpus k
  have hN := NPRIO_pos
  rcases (by unfold inCrit at hin; omega : (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 20 ∨
      (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 23 ∨ (s.cpu k).pc = 24 ∨
      (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 28 ∨
      (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 31 ∨ (s.cpu k).pc = 32 ∨
      (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 36 ∨
      (s.cpu k).pc = 37 ∨ (s.cpu k).pc = 59 ∨ (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 61 ∨
      (s.cpu k).pc = 62 ∨ (s.cpu k).pc = 63 ∨ (s.cpu k).pc = 64 ∨ (s.cpu k).pc = 65 ∨
      (s.cpu k).pc = 66 ∨ (s.cpu k).pc = 67 ∨ (s.cpu k).pc = 68 ∨ (s.cpu k).pc = 69) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp, hk.p20 hp]; omega
  · -- 21: loop test
    have hs := hk.s21 (Or.inl hp)
    by_cases hlt : (s.cpu k).l "p" < NPRIO
    · step_simp hp; simp [hlt, rank, hp]
      rcases hs with ⟨ht, _, _⟩ | ⟨ht, hpN, _⟩
      · simp [ht]
      · exact absurd hpN (by omega)
    · step_simp hp; simp [hlt, rank, hp]
      rcases hs with ⟨ht, hpN, _⟩ | ⟨ht, hpN, _⟩
      · simp [ht]
      · simp [ht]
  · have hs := hk.s22 hp
    step_simp hp; simp [rank, hp, hs.1.1]
  · have hs := hk.s23 hp
    step_simp hp; simp [rank, hp, hs.1.1]
    by_cases ht : s.g "qhead" ((s.cpu k).l "i") = 0 <;> simp [ht] <;> omega
  · have hs := hk.s24 (Or.inl hp)
    by_cases ht : (s.cpu k).l "t" = 0
    · step_simp hp; simp [ht, rank, hp]
    · step_simp hp; simp [ht, rank, hp]
  · have ht := hk.s25 hp
    step_simp hp; simp [rank, hp, ht]
  · have hs := hk.s26 hp
    step_simp hp; simp [rank, hp, hs.1]
  · have hs := hk.s27 hp
    step_simp hp; simp [rank, hp, hs.1]
  · have hs := hk.s28 hp
    step_simp hp; simp [rank, hp, hs.1]; omega
  · have hs := hk.s21 (Or.inr hp)
    step_simp hp; simp [rank, hp]
    rcases hs with ⟨ht, _, _⟩ | ⟨ht, _, _⟩ <;> simp [ht]
  · by_cases ht : (s.cpu k).l "t" = 0
    · step_simp hp; simp [ht, rank, hp]
    · step_simp hp; simp [ht, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · by_cases ht : (s.cpu k).l "t" = 0
    · step_simp hp; simp [ht, rank, hp]
    · step_simp hp; simp [ht, rank, hp]
  · by_cases hst : s.g "state" ((s.cpu k).l "t") = RUNNABLE
    · step_simp hp; simp [hst, rank, hp]
    · step_simp hp; simp [hst, rank, hp]
  · step_simp hp; simp [rank, hp]
  · -- 37: the release leaves the section
    exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, lkOwner, Ref.at, inCrit] at hin'
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · by_cases hh : (s.cpu k).l "hh" = 0
    · step_simp hp; simp [hh, rank, hp]
    · step_simp hp; simp [hh, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, lkOwner, Ref.at, inCrit] at hin'

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK k (step prog s k v) vs

/-- `k` is inside a lock section at every state the run passes
through, the start included and the end excluded. -/
def allIn (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => inCrit (s.cpu k) ∧ allIn k (step prog s k v) vs

theorem Inv.runK {s : Sys n} (h : Inv s) (k : Fin n) (vs : List Nat) : Inv (runK k s vs) := by
  induction vs generalizing s with
  | nil => exact h
  | cons v vs ih => exact ih (inv_step s k v h)

theorem rank_trace {s : Sys n} (h : Inv s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : inCrit ((runK k s vs).cpu k)) :
    vs.length + rank ((runK k s vs).cpu k) ≤ rank (s.cpu k) := by
  induction vs generalizing s with
  | nil => simp [runK]
  | cons v vs ih =>
    obtain ⟨hc, hin'⟩ := hin
    have hmid : inCrit ((step prog s k v).cpu k) := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin'.1
    have hd := rank_dec h k v hc hmid
    have := ih (inv_step s k v h) hin' (by simpa [runK] using hend)
    simp only [runK, List.length_cons]
    omega

/-- A CPU inside a lock section leaves it within `SECTION_MAX` of its
own steps: a run of `k` alone that stays in the section is that short.
This is the run-queue lock class's CORE_MAX, in model steps. -/
theorem section_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : inCrit ((runK k s vs).cpu k)) : vs.length ≤ SECTION_MAX := by
  have := rank_trace (inv_reach h) k vs hin hend
  have := rank_le (s.cpu k)
  omega

/-- info: 'Scheduler.RunQueue.queues_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queues_separate

/-- info: 'Scheduler.RunQueue.runnable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runnable_iff

/-- info: 'Scheduler.RunQueue.take_is_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_is_best

/-- info: 'Scheduler.RunQueue.claim_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_wins

/-- info: 'Scheduler.RunQueue.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

/-- info: 'Scheduler.RunQueue.section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"{i}->state"
    else if g = "qnext" then s!"{i}->qnext"
    else if g = "qhead" then s!"RQ_HEAD({i})"
    else if g = "qtail" then s!"RQ_TAIL({i})" else s!"{g}[{i}]"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "t" ∨ x = "hh" ∨ x = "tl" ∨ x = "nx" then "struct thread *" else "uint64_t"
  wordType  := fun x => if x = "qnext" ∨ x = "qhead" ∨ x = "qtail" then "struct thread *" else "uint64_t"
  indexType := fun x => if x = "state" ∨ x = "qnext" then "struct thread *" else "uint64_t"

def insertFn : Fn :=
  { name := "runqueue_insert", params := "uint64_t q, struct thread *t, uint64_t p",
    paramNames := ["q", "t", "p"], body := insert }
def takeFn : Fn :=
  { name := "runqueue_take", params := "uint64_t q", paramNames := ["q"], body := take,
    retType := "struct thread *", retVal := some (.var "t"), ghost := ["lvl"] }
def enqueueFn : Fn :=
  { name := "sched_enqueue", params := "uint64_t q, struct thread *t, uint64_t p",
    paramNames := ["q", "t", "p"], body := enqueue }
def pickFn : Fn :=
  { name := "sched_pick", params := "uint64_t q", paramNames := ["q"], body := pick,
    retType := "struct thread *", retVal := some (.var "t"), extraLocals := ["t"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/runqueue.lean by `lake build runqueue_gen`.
 * Do not edit. The Lean file holds the model, the proofs that a thread
 * is on at most one FIFO, that RUNNABLE means on a FIFO, that the pop
 * takes the oldest thread at the highest non-empty priority, and that
 * every lock section is bounded, and the printer that produced this
 * text. The lock calls are concurrency/corelock.c inlined in the
 * proofs; see `call` in model/Lang.lean.
 */
#include <stdint.h>
#include \"scheduler/runqueue.h\"
#include \"scheduler/runqueue_prims.h\"
"

end Scheduler.RunQueue

def main : IO Unit :=
  IO.print (Model.emit Scheduler.RunQueue.ctx Scheduler.RunQueue.header
    [Scheduler.RunQueue.insertFn, Scheduler.RunQueue.takeFn,
     Scheduler.RunQueue.enqueueFn, Scheduler.RunQueue.pickFn])
