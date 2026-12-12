-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.corelock

set_option warningAsError true

namespace Scheduler.RunQueue3
open Model

/-!
# scheduler/runqueue3.lean

The run queue that reads a thread's level under its lock (PLAN.md,
G8's list (c), G8o). The third family: scheduler/runqueue2.lean's
queue, doubly linked lists by level under a core lock, with the
entry and the requeue mended for a kernel that lends priority. The
source of runqueue3.c (scheduler/runqueue3_gen.lean). It is what the
kernel calls since 2026-11-16 (G8p): sched_enqueue_home is
sched_enqueue_lent. The loop with this enqueue at its three sites is
scheduler/whole4.lean, which refines scheduler/whole3.lean, the loop
with the second family's enqueue; scheduler/INVARIANTS.md, "What the
kernel runs", says which theorems are of which. The second family
(runqueue2.lean) stands beside it: its pick is this family's text,
and whole3's proofs are what the refinement reads.

## Why

A thread's effective level is its base or a better level lent to it
by a thread that waits for a lock it holds: the first level below
the base at which its two lending counts differ (concurrency/
lend.lean). The counts move under chain locks the run queue knows
nothing of, and after each move the mover calls lend_changed. With
the second family's text the callers read the level and pass it:
sched_enqueue(q, t, p), sched_requeue(t, p). Three schedules then
leave a RUNNABLE thread queued at a level that is not its own, with
no CPU left to mend it (scheduler/runqueue3_sim.py runs them):

1. two lenders: the first reads, the second lends better and
   requeues, the first requeues at what it read;
2. a lender and an enqueue: the enqueue reads, the lender lends and
   finds the thread on no list (`qof` is 0 until the insert's last
   store), the enqueue inserts at what it read;
3. a lender and a requeue in mid-move: the mover has unlinked the
   thread and cleared `qof`, the lender finds it on no list, the
   mover links it at what it read.

Reading the level under the queue's lock mends the first. The other
two are a lender walking away on a read of `qof` as 0, and want the
word to name the queue for as long as the queue has the thread.

## The text

    sched_enqueue(q, t)    lock; exchange qof[t] := q + 1; read the
                           base; scan the counts; insert at the
                           level; RUNNABLE; unlock
    sched_requeue(t)       read qof[t] with no lock; 0: return 0.
                           Lock that queue; read qof[t] again; not
                           it: unlock, return 0. Read the base; scan;
                           at that level already: unlock, return 1.
                           Else remove, insert, unlock, return 1
    runqueue_insert        as the second family's, less its store of
                           qof: the word is the caller's
    runqueue_remove        as the second family's, less its clearing
                           of qof: the thread is the queue's still
    runqueue_take, sched_pick    the second family's, word for word
    sched_relevel(t, self) the body of lend_changed: `self` not 0
                           (t is the caller's own running thread):
                           store 1 in this CPU's need-resched word;
                           else sched_requeue(t)

The exchange is the enqueue's half of a store-then-load: it names
the queue, and drains the store buffer, before the scan loads counts
that lenders write with no lock held; the lender's half is its add
of a count, a read-modify-write, before its load of `qof`. One of
the two sees the other. A plain store there fails under x86-TSO
(the simulator's mutant `plain`; scheduler/runqueue3_tso.lean says
where the proof needs the exchange). The scan is concurrency/
lend.lean's `scan` (lend_epri) with its locals renamed, inlined as
the lock's calls are.

In the C the functions are runqueue_link, runqueue_unlink,
sched_enqueue_lent, sched_requeue_lent and sched_relevel, the second
family having the other names until it goes.

## The test

Every CPU forever: arrives a thread (wins the wake CAS, may set its
base, enqueues it); or picks from some queue, runs the thread, and
yields, blocks, or gives back a level (a count of its own thread
moves, it is marked, and it goes to its enqueue: mode 3); or is a
lender (a count of some thread moves, and it requeues the thread:
mode 2). The counts move by any add: the run queue assumes nothing
of the lending record but that a mover calls.

## What is here, and the map

This module is the program: the bodies, the test and its listing
(`prog_eq`). The modules are the second family's at this listing's
pcs, printed or ported by scheduler/runqueue3_mkstep.py (`map`: for
each pc of runqueue2.lean's listing the pc of the same instruction
here; the second family's 5 and 116, the test's choice of a level,
and 45, 58 and 137, the stores of qof in the removal and the insert,
have no image; 52 pcs are new, the count of loans taken back, 137
to 142, and the mark of a thread found on no queue, 146 to 148,
among them since PEB-1099's S6): the invariant runqueue3_inv.lean, its
step theorem runqueue3_loc, _lock, _w, _st and _qs.lean over
runqueue3_lem, _fr and _q.lean, the theorems runqueue3_thm.lean, the
section bound runqueue3_bound.lean, x86-TSO runqueue3_tso.lean, the
requeue that returns 0 runqueue3_zero.lean. New with this family:
the level's layer, runqueue3_lent.lean and runqueue3_lent_step.lean
(`lent_queued`: queued at the level lent), and the releaser's mark,
runqueue3_mark.lean.
-/

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def RUNNABLE : Nat := 2
def WAKING   : Nat := 3

/-- Threads are 1..NTHREADS; 0 means "no thread". -/
def NTHREADS : Nat := 64
/-- Queues are 0..NQUEUES-1 (scheduler/ccb.h). -/
def NQUEUES : Nat := 16
/-- Priority levels; lower is higher priority. -/
def NPRIO : Nat := 4

def stateOf (t : Expr) : Ref := Ref.at "state" t
def qnextOf (t : Expr) : Ref := Ref.at "qnext" t
def qprevOf (t : Expr) : Ref := Ref.at "qprev" t
/-- The queue `t` is on, plus one; 0 on no list. -/
def qofOf (t : Expr) : Ref := Ref.at "qof" t
/-- The level `t` is on, while `qof[t]` is not 0. -/
def qlvOf (t : Expr) : Ref := Ref.at "qlv" t
/-- No thread (threads/thread.h, THREAD_NONE). -/
def cNONE : Expr := .sym "THREAD_NONE" 0
def qheadAt (i : Expr) : Ref := Ref.at "qhead" i
def qtailAt (i : Expr) : Ref := Ref.at "qtail" i
def lkNext (q : Expr) : Ref := Ref.at "lk_next" q
def lkOwner (q : Expr) : Ref := Ref.at "lk_owner" q

/-- `q * NPRIO + p` -/
def idx (q p : Expr) : Expr := .add (.mul q (.lit NPRIO)) p

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- The lock of queue `q` (local). -/
def acquire : Stmt :=
  Concurrency.CoreLock.acquire (lkNext (.var "q")) (lkOwner (.var "q")) "tk" "sv"
def release : Stmt := Concurrency.CoreLock.release (lkOwner (.var "q"))


/-- The base level of `t`: assigned by whoever makes the thread, while
it is on no list (threads/thread.h, prio). -/
def prioOf (t : Expr) : Ref := Ref.at "prio" t
/-- The lending counts of thread `t` at level `p`
(concurrency/lend.lean's words, at its index). -/
def lentAt (t p : Expr) : Ref := Ref.at "lent" (idx t p)
def backAt (t p : Expr) : Ref := Ref.at "back" (idx t p)
/-- This CPU's need-resched word (scheduler/ccb.h). -/
def nrsHere : Ref := Ref.at "need_resched" .cpu

/-- `p = lend_epri(t, bs)`: the effective level of thread `t` whose
base is `bs`: the first level below the base at which `t`'s two
counts differ, or the base. concurrency/lend.lean's `scan` with its
locals `q`, `b`, `r` named `sq`, `bs`, `p` (`q` is the queue here). -/
def scanOf (t bs sq bk ln p : String) : Stmt := .block (seqs [
  .assign sq (.lit 0),
  .«while» (.lt (.var sq) (.var bs)) (seqs [
    .load bk (backAt (.var t) (.var sq)),
    .load ln (lentAt (.var t) (.var sq)),
    .ite (.ne (.var bk) (.var ln)) (.seq (.assign p (.var sq)) .ret) .skip,
    .assign sq (.add (.var sq) (.lit 1))]),
  .assign p (.var bs)])

def scan : Stmt := scanOf "t" "bs" "sq" "bk" "ln" "p"

/-- `lw = sched_pick_limit(cur, idl, st)`: the worst level a pass
may pick at, of the thread `cur` it would take the CPU from (Linear
PEB-726). A thread that stays runnable (the pass was entered with
SCHED_YIELD: a preemption or a yield) and is not the idle thread
`idl` gives the CPU up only to its own level or a better one: the
limit is its level NOW, by its base and its lending counts, the
scan the enqueue makes of it after the switch. A thread that
blocks, and the idle thread, give it to any: NPRIO - 1. Read with no
lock, preemption off; scheduler/INVARIANTS.md, "Preemption is
bounded", has what a stale answer costs. Not in this module's test:
the loop's program has it (scheduler/whole4.lean), and this
module's test chooses `lw` freely. -/
def limit : Stmt := seqs [
  .assign "lw" (.sub (.sym "NPRIO" NPRIO) (.lit 1)),
  .ite (.and (.ne (.var "cur") (.var "idl")) (.eq (.var "st") (.sym "SCHED_YIELD" 1)))
    (seqs [.load "lbs" (prioOf (.var "cur")),
           .call "lw = lend_epri(cur, lbs)" (scanOf "cur" "lbs" "lsq" "lbk" "lln" "lw")])
    .skip]

/-- `runqueue_insert(q, t, p)`: append `t` to level `p` of queue `q`.
Lock held; `t` on no list. `qof[t]` is the caller's: it names `q`
already. -/
def insert : Stmt := seqs [
  .assign "i" (idx (.var "q") (.var "p")),
  .store (qnextOf (.var "t")) cNONE,
  .load "hh" (qheadAt (.var "i")),
  .ite (.eq (.var "hh") cNONE)
    (.seq (.store (qprevOf (.var "t")) cNONE)
          (.store (qheadAt (.var "i")) (.var "t")))
    (seqs [.load "tl" (qtailAt (.var "i")),
           .store (qprevOf (.var "t")) (.var "tl"),
           .store (qnextOf (.var "tl")) (.var "t")]),
  .store (qtailAt (.var "i")) (.var "t"),
  .store (qlvOf (.var "t")) (.var "p")]

/-- `t = runqueue_take(q, lw)`: pop into `t` the head of the best
level of queue `q` that is not empty among the levels 0 to `lw`, or
0 if those are all empty. Lock held. `lw` is the worst level the
caller will take (Linear PEB-726): NPRIO - 1 for no limit. The scan
never leaves the queue's four levels, whatever `lw` holds, and it
always looks at level 0. -/
def take : Stmt := seqs [
  .assign "p" (.lit 0),
  .assign "t" cNONE,
  .«while» (.and (.lt (.var "p") (.lit NPRIO)) (.lt (.var "p") (.add (.var "lw") (.lit 1))))
    (seqs [.assign "i" (idx (.var "q") (.var "p")),
           .load "t" (qheadAt (.var "i")),
           .ite (.ne (.var "t") cNONE)
             (.seq (.assign "lvl" (.var "p")) (.assign "p" (.lit NPRIO)))
             (.assign "p" (.add (.var "p") (.lit 1)))]),
  .ite (.ne (.var "t") cNONE)
    (seqs [.load "nx" (qnextOf (.var "t")),
           .store (qheadAt (.var "i")) (.var "nx"),
           .ite (.ne (.var "nx") cNONE) (.store (qprevOf (.var "nx")) cNONE) .skip,
           .store (qofOf (.var "t")) (.lit 0)])
    .skip]

/-- `runqueue_remove(q, t)`: unlink `t` from the level of queue `q` it
stands on, wherever in the level. Lock held; `qof[t] = q + 1`, and it
stays: the thread is the queue's while it is moved. -/
def remove : Stmt := seqs [
  .load "lv" (qlvOf (.var "t")),
  .assign "i" (idx (.var "q") (.var "lv")),
  .load "pv" (qprevOf (.var "t")),
  .load "nx" (qnextOf (.var "t")),
  .ite (.eq (.var "pv") cNONE)
    (.store (qheadAt (.var "i")) (.var "nx"))
    (.store (qnextOf (.var "pv")) (.var "nx")),
  .ite (.eq (.var "nx") cNONE)
    (.store (qtailAt (.var "i")) (.var "pv"))
    (.store (qprevOf (.var "nx")) (.var "pv"))]

/-- `sched_enqueue(q, t)`: under queue `q`'s lock, name the queue in
`qof[t]` by an exchange, read `t`'s level from its base and its
lending counts, insert there and make RUNNABLE. -/
def enqueue : Stmt := seqs [
  .call "corelock_acquire(RQ_LOCK(q))" acquire,
  .xchg "_" (qofOf (.var "t")) (.add (.var "q") (.lit 1)),
  .load "bs" (prioOf (.var "t")),
  .call "p = lend_epri(t, bs)" scan,
  .call "runqueue_link(q, t, p)" insert,
  .store (stateOf (.var "t")) (.lit RUNNABLE),
  .call "corelock_release(RQ_LOCK(q))" release]

/-- `sched_pick(q, lw)`: take from queue `q`, no worse a level than
`lw`, and claim, under its lock. -/
def pick : Stmt := seqs [
  .call "corelock_acquire(RQ_LOCK(q))" acquire,
  .call "t = runqueue_take(q, lw)" take,
  .ite (.ne (.var "t") cNONE)
    (.cas "old" (stateOf (.var "t")) (.lit RUNNABLE) (.lit RUNNING))
    .skip,
  .call "corelock_release(RQ_LOCK(q))" release]

/-- The loans taken back from `t` in this stay on a run queue
(threads/thread.h, qback): written under the lock of the queue
`qof[t]` names, here alone; cleared by the trusted enqueue's caller
while the thread is on no queue (scheduler/sched.c,
sched_enqueue_home). -/
def qbackOf (t : Expr) : Ref := Ref.at "qback" t

/-- The most loans a thread may have taken back in one stay on a run
queue (scheduler/runqueue.h, LEND_BACK_MAX): a constant of the C; no
theorem reads its value. -/
def cBACKMAX : Expr := .sym "LEND_BACK_MAX" 2

/-- The requeue's count, after its move and under the queue's lock:
a move to a worse level (`lv < p`) is a loan taken back, and puts
the thread at the tail of that level behind peers that never yield
(concurrency/INVARIANTS.md, "Priority is lent"). One locked add to
the thread's count, and a panic past the constant. No theorem is
about the count: it has no loop and writes one word that nothing
else here reads. -/
def backCount : Stmt :=
  .ite (.lt (.var "lv") (.var "p"))
    (.seq (.fetchAdd "nb" (qbackOf (.var "t")) (.lit 1))
          (.ite (.lt cBACKMAX (.add (.var "nb") (.lit 1))) (.prim "lend_back_panic") .skip))
    .skip

/-- `rq = sched_requeue(t)`: move `t` to the level its base and its
lending counts say, on the queue it is on, if it is on one. No lock
held on entry. A move to a worse level is counted before the lock
is released (`backCount`). -/
def requeue : Stmt := .block (seqs [
  .load "on" (qofOf (.var "t")),
  .ite (.eq (.var "on") (.lit 0)) (.seq (.assign "rq" (.lit 0)) .ret) .skip,
  .assign "q" (.sub (.var "on") (.lit 1)),
  .call "corelock_acquire(RQ_LOCK(q))" acquire,
  .load "on" (qofOf (.var "t")),
  .ite (.ne (.var "on") (.add (.var "q") (.lit 1)))
    (seqs [.call "corelock_release(RQ_LOCK(q))" release, .assign "rq" (.lit 0), .ret]) .skip,
  .load "bs" (prioOf (.var "t")),
  .call "p = lend_epri(t, bs)" scan,
  .load "lv" (qlvOf (.var "t")),
  .ite (.eq (.var "lv") (.var "p"))
    (seqs [.call "corelock_release(RQ_LOCK(q))" release, .assign "rq" (.lit 1), .ret]) .skip,
  .call "runqueue_unlink(q, t)" remove,
  .call "runqueue_link(q, t, p)" insert,
  backCount,
  .call "corelock_release(RQ_LOCK(q))" release,
  .assign "rq" (.lit 1)])

/-- `sched_relevel(t, self)`: what a change of `t`'s lending counts
owes the scheduler (the body of lend_changed). `self` is not 0 when
`t` is the caller's own thread: it is running, so on no list, and
the CPU is marked to reschedule, the enqueue of the pass that follows
reading the level afresh. Any other thread is requeued. The caller
has preemption off (it holds a chain lock). The call prints as
lender_requeue(t), trusted (scheduler/lender_prims.h): the requeue
below with the CPU masked and marked a lender around it, so that
its tenure of the run-queue lock is this listing's own section and
no interrupt stub's (PEB-1099, S6; PEB-1165). The model has no
interrupt flag: the mask is that header's text, read. A requeue
that answers 0 found the thread on no queue: it may be RUNNING on
another CPU at the level it has just lost or gained, where no
queue's order can reach it, so that CPU is marked
(sched_mark_runner(t), trusted, scheduler/lender_prims.h: a look at
each CPU's current thread with no lock; Linear PEB-1169's (b)). The
model's step is a primitive's: nothing proved here reads the mark,
and a look that misses is mended by the next tick, which judges the
runner by its level now. -/
def relevel : Stmt :=
  .ite (.ne (.var "self") (.lit 0))
    (.store nrsHere (.lit 1))
    (.seq (.call "rq = lender_requeue(t)" requeue)
          (.ite (.eq (.var "rq") (.lit 0)) (.prim "sched_mark_runner") .skip))

/-- One of `t`'s lending counts moves: what concurrency/lend.lean's
three writers do before they call lend_changed. -/
def bump : Stmt := seqs [
  .choose "w" (.lit 2),
  .choose "pl" (.lit NPRIO),
  .ite (.eq (.var "w") (.lit 0))
    (.fetchAdd "_" (lentAt (.var "t") (.var "pl")) (.lit 1))
    (.fetchAdd "_" (backAt (.var "t") (.var "pl")) (.lit 1))]

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 3),
    .ite (.eq (.var "op") (.lit 2))
      -- a lender: some thread's counts will move (mode 2)
      (seqs [.choose "t" (.lit NTHREADS),
             .assign "t" (.add (.var "t") (.lit 1)),
             .assign "mode" (.lit 2)])
      (.ite (.eq (.var "op") (.lit 0))
        -- arrive: win the wake CAS, as the drainer of wakebatch.lean
        -- does; the thread is this CPU's, and its base may be set
        (seqs [.choose "t" (.lit NTHREADS),
               .assign "t" (.add (.var "t") (.lit 1)),
               .cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING),
               .ite (.eq (.var "old") (.lit BLOCKED))
                 (seqs [.choose "bp" (.lit NPRIO),
                        .store (prioOf (.var "t")) (.var "bp"),
                        .assign "mode" (.lit 1)])
                 (.assign "mode" (.lit 0))])
        -- pick from some queue and run
        (seqs [.choose "q" (.lit NQUEUES),
               pick,
               .ite (.ne (.var "t") cNONE)
                 (seqs [.label "running",
                        .choose "b" (.lit 3),
                        .ite (.eq (.var "b") (.lit 0))
                          (.assign "mode" (.lit 1))
                          (.ite (.eq (.var "b") (.lit 1))
                            (.seq (.store (stateOf (.var "t")) (.lit BLOCKED))
                                  (.assign "mode" (.lit 0)))
                            -- release: its own counts will move (mode 3)
                            (.assign "mode" (.lit 3)))])
                 (.assign "mode" (.lit 0))])),
    -- modes 2 and 3: a count of t moves, then lend_changed(t); the
    -- releaser (3) goes on to its enqueue, need-resched being set
    .ite (.lt (.lit 1) (.var "mode"))
      (seqs [bump,
             .assign "self" (.sub (.var "mode") (.lit 2)),
             relevel,
             .assign "mode" (.var "self")])
      .skip,
    -- mode 1: enqueue t on some queue
    .ite (.eq (.var "mode") (.lit 1))
      (seqs [.choose "q" (.lit NQUEUES), enqueue])
      .skip,
    -- the worst level the next pick will take: any (the loop's is
    -- `limit`'s, of the thread it would take the CPU from)
    .choose "lw" (.lit NPRIO)])

def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
theorem prog_length : prog.length = 191 := by decide

set_option maxRecDepth 16000 in
theorem prog_eq : prog =
    [
      .br .tt 191,   -- 0
      .choose "op" (.lit 3),   -- 1
      .br (.eq (.var "op") (.lit 2)) 7,   -- 2
      .choose "t" (.lit 64),   -- 3
      .assign "t" (.add (.var "t") (.lit 1)),   -- 4
      .assign "mode" (.lit 2),   -- 5
      .jmp 63,   -- 6
      .br (.eq (.var "op") (.lit 0)) 18,   -- 7
      .choose "t" (.lit 64),   -- 8
      .assign "t" (.add (.var "t") (.lit 1)),   -- 9
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 10
      .br (.eq (.var "old") (.lit 0)) 16,   -- 11
      .choose "bp" (.lit 4),   -- 12
      .store (Ref.at "prio" (.var "t")) (.var "bp"),   -- 13
      .assign "mode" (.lit 1),   -- 14
      .jmp 17,   -- 15
      .assign "mode" (.lit 0),   -- 16
      .jmp 63,   -- 17
      .choose "q" (.lit 16),   -- 18
      .prim "preempt_disable",   -- 19
      .fetchAdd "tk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 20
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 21
      .br (.ne (.var "sv") (.var "tk")) 26,   -- 22
      .prim "pause",   -- 23
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 24
      .jmp 22,   -- 25
      .assign "p" (.lit 0),   -- 26
      .assign "t" (.sym "THREAD_NONE" 0),   -- 27
      .br (.and (.lt (.var "p") (.lit 4)) (.lt (.var "p") (.add (.var "lw") (.lit 1)))) 37,   -- 28
      .assign "i" (.add (.mul (.var "q") (.lit 4)) (.var "p")),   -- 29
      .load "t" (Ref.at "qhead" (.var "i")),   -- 30
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 35,   -- 31
      .assign "lvl" (.var "p"),   -- 32
      .assign "p" (.lit 4),   -- 33
      .jmp 36,   -- 34
      .assign "p" (.add (.var "p") (.lit 1)),   -- 35
      .jmp 28,   -- 36
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 45,   -- 37
      .load "nx" (Ref.at "qnext" (.var "t")),   -- 38
      .store (Ref.at "qhead" (.var "i")) (.var "nx"),   -- 39
      .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 43,   -- 40
      .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 41
      .jmp 43,   -- 42
      .store (Ref.at "qof" (.var "t")) (.lit 0),   -- 43
      .jmp 45,   -- 44
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 48,   -- 45
      .cas "old" (Ref.at "state" (.var "t")) (.lit 2) (.lit 1),   -- 46
      .jmp 48,   -- 47
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 48
      .prim "preempt_enable",   -- 49
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 62,   -- 50
      .label "running",   -- 51
      .choose "b" (.lit 3),   -- 52
      .br (.eq (.var "b") (.lit 0)) 56,   -- 53
      .assign "mode" (.lit 1),   -- 54
      .jmp 61,   -- 55
      .br (.eq (.var "b") (.lit 1)) 60,   -- 56
      .store (Ref.at "state" (.var "t")) (.lit 0),   -- 57
      .assign "mode" (.lit 0),   -- 58
      .jmp 61,   -- 59
      .assign "mode" (.lit 3),   -- 60
      .jmp 63,   -- 61
      .assign "mode" (.lit 0),   -- 62
      .br (.lt (.lit 1) (.var "mode")) 151,   -- 63
      .choose "w" (.lit 2),   -- 64
      .choose "pl" (.lit 4),   -- 65
      .br (.eq (.var "w") (.lit 0)) 69,   -- 66
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "pl"))) (.lit 1),   -- 67
      .jmp 70,   -- 68
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "pl"))) (.lit 1),   -- 69
      .assign "self" (.sub (.var "mode") (.lit 2)),   -- 70
      .br (.ne (.var "self") (.lit 0)) 74,   -- 71
      .store (Ref.at "need_resched" .cpu) (.lit 1),   -- 72
      .jmp 149,   -- 73
      .load "on" (Ref.at "qof" (.var "t")),   -- 74
      .br (.eq (.var "on") (.lit 0)) 79,   -- 75
      .assign "rq" (.lit 0),   -- 76
      .jmp 146,   -- 77
      .jmp 79,   -- 78
      .assign "q" (.sub (.var "on") (.lit 1)),   -- 79
      .prim "preempt_disable",   -- 80
      .fetchAdd "tk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 81
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 82
      .br (.ne (.var "sv") (.var "tk")) 87,   -- 83
      .prim "pause",   -- 84
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 85
      .jmp 83,   -- 86
      .load "on" (Ref.at "qof" (.var "t")),   -- 87
      .br (.ne (.var "on") (.add (.var "q") (.lit 1))) 94,   -- 88
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 89
      .prim "preempt_enable",   -- 90
      .assign "rq" (.lit 0),   -- 91
      .jmp 146,   -- 92
      .jmp 94,   -- 93
      .load "bs" (Ref.at "prio" (.var "t")),   -- 94
      .assign "sq" (.lit 0),   -- 95
      .br (.lt (.var "sq") (.var "bs")) 105,   -- 96
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "sq"))),   -- 97
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "sq"))),   -- 98
      .br (.ne (.var "bk") (.var "ln")) 103,   -- 99
      .assign "p" (.var "sq"),   -- 100
      .jmp 106,   -- 101
      .jmp 103,   -- 102
      .assign "sq" (.add (.var "sq") (.lit 1)),   -- 103
      .jmp 96,   -- 104
      .assign "p" (.var "bs"),   -- 105
      .load "lv" (Ref.at "qlv" (.var "t")),   -- 106
      .br (.eq (.var "lv") (.var "p")) 113,   -- 107
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 108
      .prim "preempt_enable",   -- 109
      .assign "rq" (.lit 1),   -- 110
      .jmp 146,   -- 111
      .jmp 113,   -- 112
      .load "lv" (Ref.at "qlv" (.var "t")),   -- 113
      .assign "i" (.add (.mul (.var "q") (.lit 4)) (.var "lv")),   -- 114
      .load "pv" (Ref.at "qprev" (.var "t")),   -- 115
      .load "nx" (Ref.at "qnext" (.var "t")),   -- 116
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 120,   -- 117
      .store (Ref.at "qhead" (.var "i")) (.var "nx"),   -- 118
      .jmp 121,   -- 119
      .store (Ref.at "qnext" (.var "pv")) (.var "nx"),   -- 120
      .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 124,   -- 121
      .store (Ref.at "qtail" (.var "i")) (.var "pv"),   -- 122
      .jmp 125,   -- 123
      .store (Ref.at "qprev" (.var "nx")) (.var "pv"),   -- 124
      .assign "i" (.add (.mul (.var "q") (.lit 4)) (.var "p")),   -- 125
      .store (Ref.at "qnext" (.var "t")) (.sym "THREAD_NONE" 0),   -- 126
      .load "hh" (Ref.at "qhead" (.var "i")),   -- 127
      .br (.eq (.var "hh") (.sym "THREAD_NONE" 0)) 132,   -- 128
      .store (Ref.at "qprev" (.var "t")) (.sym "THREAD_NONE" 0),   -- 129
      .store (Ref.at "qhead" (.var "i")) (.var "t"),   -- 130
      .jmp 135,   -- 131
      .load "tl" (Ref.at "qtail" (.var "i")),   -- 132
      .store (Ref.at "qprev" (.var "t")) (.var "tl"),   -- 133
      .store (Ref.at "qnext" (.var "tl")) (.var "t"),   -- 134
      .store (Ref.at "qtail" (.var "i")) (.var "t"),   -- 135
      .store (Ref.at "qlv" (.var "t")) (.var "p"),   -- 136
      .br (.lt (.var "lv") (.var "p")) 143,   -- 137
      .fetchAdd "nb" (Ref.at "qback" (.var "t")) (.lit 1),   -- 138
      .br (.lt (.sym "LEND_BACK_MAX" 2) (.add (.var "nb") (.lit 1))) 142,   -- 139
      .prim "lend_back_panic",   -- 140
      .jmp 142,   -- 141
      .jmp 143,   -- 142
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 143
      .prim "preempt_enable",   -- 144
      .assign "rq" (.lit 1),   -- 145
      .br (.eq (.var "rq") (.lit 0)) 149,   -- 146
      .prim "sched_mark_runner",   -- 147
      .jmp 149,   -- 148
      .assign "mode" (.var "self"),   -- 149
      .jmp 151,   -- 150
      .br (.eq (.var "mode") (.lit 1)) 189,   -- 151
      .choose "q" (.lit 16),   -- 152
      .prim "preempt_disable",   -- 153
      .fetchAdd "tk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 154
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 155
      .br (.ne (.var "sv") (.var "tk")) 160,   -- 156
      .prim "pause",   -- 157
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 158
      .jmp 156,   -- 159
      .xchg "_" (Ref.at "qof" (.var "t")) (.add (.var "q") (.lit 1)),   -- 160
      .load "bs" (Ref.at "prio" (.var "t")),   -- 161
      .assign "sq" (.lit 0),   -- 162
      .br (.lt (.var "sq") (.var "bs")) 172,   -- 163
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "sq"))),   -- 164
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "sq"))),   -- 165
      .br (.ne (.var "bk") (.var "ln")) 170,   -- 166
      .assign "p" (.var "sq"),   -- 167
      .jmp 173,   -- 168
      .jmp 170,   -- 169
      .assign "sq" (.add (.var "sq") (.lit 1)),   -- 170
      .jmp 163,   -- 171
      .assign "p" (.var "bs"),   -- 172
      .assign "i" (.add (.mul (.var "q") (.lit 4)) (.var "p")),   -- 173
      .store (Ref.at "qnext" (.var "t")) (.sym "THREAD_NONE" 0),   -- 174
      .load "hh" (Ref.at "qhead" (.var "i")),   -- 175
      .br (.eq (.var "hh") (.sym "THREAD_NONE" 0)) 180,   -- 176
      .store (Ref.at "qprev" (.var "t")) (.sym "THREAD_NONE" 0),   -- 177
      .store (Ref.at "qhead" (.var "i")) (.var "t"),   -- 178
      .jmp 183,   -- 179
      .load "tl" (Ref.at "qtail" (.var "i")),   -- 180
      .store (Ref.at "qprev" (.var "t")) (.var "tl"),   -- 181
      .store (Ref.at "qnext" (.var "tl")) (.var "t"),   -- 182
      .store (Ref.at "qtail" (.var "i")) (.var "t"),   -- 183
      .store (Ref.at "qlv" (.var "t")) (.var "p"),   -- 184
      .store (Ref.at "state" (.var "t")) (.lit 2),   -- 185
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 186
      .prim "preempt_enable",   -- 187
      .jmp 189,   -- 188
      .choose "lw" (.lit 4),   -- 189
      .jmp 0   -- 190
    ] := by
  decide

end Scheduler.RunQueue3

