-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import concurrency.corelock

/-!
# scheduler/runqueue2.lean

The run queue with doubly linked lists, and the requeue (PLAN.md,
"Lending", (d): a RUNNABLE thread whose effective priority changed is
requeued under its run queue's lock). IT PRINTS NOTHING and is the
family before: until the pick limited by level (Linear PEB-726,
2026-12-12) it was the source of runqueue.c, which since PEB-1099's
S7 had the pop and the pick alone; the kernel's pop and pick are
now runqueue3.lean's, limited by level, with its enqueue and
requeue. The model and its theorems stand, and the loop before
(scheduler/whole3.lean) has this family's requeue beside it. It is
the second family: the first,
runqueue.lean with singly linked FIFOs, stood beside it until the
modules built on it had moved here, and is deleted (PLAN.md, "In
flight": expand, port, contract; git has it). Where a module of this
family says "the first X.lean", it means that family's.

Why a second structure. The first family's FIFOs were singly linked, so
a thread could leave one only at its head. A requeue takes a named
thread from wherever it stands in its level. Walking the level to find
its predecessor would make the lock section's bound grow with the number
of threads queued, and a core lock's tenure is a constant
(concurrency/INVARIANTS.md, "Spinning is bounded"). So each thread
carries its predecessor too, and removal is a fixed number of stores.

The structure. Queue `q` has, for each level `p < NPRIO`, a list with
head `qhead[q*NPRIO+p]` and tail `qtail[q*NPRIO+p]`, linked forward
through `qnext[t]` and backward through `qprev[t]`. A thread on a list
says which: `qof[t]` is its queue plus one, 0 on no list, and `qlv[t]`
its level. All five are written only inside the queue's lock section.

    runqueue_insert(q, t, p)  append t to level p of q; links, then
                              the tail, then qlv and qof
    runqueue_take(q)          pop the head of the lowest non-empty
                              level, or 0, as the first family's; the
                              new head's qprev and the thread's qof
                              are cleared
    runqueue_remove(q, t)     unlink t from its level of q, wherever
                              it stands; clear qof
    sched_enqueue, sched_pick as the first family's, on these bodies
    sched_requeue(t, p)       read qof[t] with no lock; if t is on no
                              list, return 0. Take that queue's lock
                              and read qof[t] again: if t has left
                              the queue (picked, or moved), release
                              and return 0. If it stands at level p
                              already, release and return 1 (its
                              place in the level is kept). Else
                              remove, insert at p, release, return 1.

A requeue that returns 0 has done nothing: the thread was RUNNING or
on its way (its next enqueue reads its effective priority afresh), or
it changed queues between the two reads; the caller retries a bounded
number of times or leaves it to the next call (PLAN.md, "Lending",
(d)). The first read of `qof` is the one read of a list word outside
its lock, and it decides only which lock to take. The caller holds no
run queue lock, and at most two sleep queue locks, in ascending index
(the lending walk's: the hop's chain lock and the next; rq is
innermost, concurrency/INVARIANTS.md, "Rank order"). That is relied
on, of the caller, and not checked here.

## What is here

This module is the program: the bodies, the test and its listing
(`prog_eq`). scheduler/runqueue2_sim.py runs the listing on random
interleavings and checks the invariant the proof states: lists
duplicate-free and disjoint, each `qprev` the mirror of `qnext`, the
tail the last element, `qof` and `qlv` naming the list a thread is
on, a requeue's return telling the truth. The invariant is
runqueue2_inv.lean's, its step theorem runqueue2_loc, _lock, _w, _st
and _qs.lean's; the theorems under the first family's names and the
requeue's own are runqueue2_thm.lean's, the section bound
runqueue2_bound.lean's, x86-TSO runqueue2_h and _tso.lean's.

The test: every CPU forever arrives a thread (wins the wake CAS and
enqueues it), or picks from some queue, runs the thread and yields or
blocks it, as in the first family; or requeues some thread at some
level.
-/

set_option warningAsError true

namespace Scheduler.RunQueue2
open Model

/-! ## Constants and the program -/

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

/-- `runqueue_insert(q, t, p)`: append `t` to level `p` of queue `q`.
Lock held; `t` on no list. -/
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
  .store (qlvOf (.var "t")) (.var "p"),
  .store (qofOf (.var "t")) (.add (.var "q") (.lit 1))]

/-- `t = runqueue_take(q)`: pop the head of the lowest non-empty level
of queue `q` into `t`, or 0. Lock held. -/
def take : Stmt := seqs [
  .assign "p" (.lit 0),
  .assign "t" cNONE,
  .«while» (.lt (.var "p") (.lit NPRIO))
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
stands on, wherever in the level. Lock held; `qof[t] = q + 1`. -/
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
    (.store (qprevOf (.var "nx")) (.var "pv")),
  .store (qofOf (.var "t")) (.lit 0)]

/-- `sched_enqueue(q, t, p)`: insert on queue `q` and make RUNNABLE,
under that queue's lock. -/
def enqueue : Stmt := seqs [
  .call "corelock_acquire(RQ_LOCK(q))" acquire,
  .call "runqueue_insert(q, t, p)" insert,
  .store (stateOf (.var "t")) (.lit RUNNABLE),
  .call "corelock_release(RQ_LOCK(q))" release]

/-- `sched_pick(q)`: take from queue `q` and claim, under its lock. -/
def pick : Stmt := seqs [
  .call "corelock_acquire(RQ_LOCK(q))" acquire,
  .call "t = runqueue_take(q)" take,
  .ite (.ne (.var "t") cNONE)
    (.cas "old" (stateOf (.var "t")) (.lit RUNNABLE) (.lit RUNNING))
    .skip,
  .call "corelock_release(RQ_LOCK(q))" release]

/-- `rq = sched_requeue(t, p)`: move `t` to level `p` of the queue it
is on, if it is on one. No lock held on entry. -/
def requeue : Stmt := .block (seqs [
  .load "on" (qofOf (.var "t")),
  .ite (.eq (.var "on") (.lit 0)) (.seq (.assign "rq" (.lit 0)) .ret) .skip,
  .assign "q" (.sub (.var "on") (.lit 1)),
  .call "corelock_acquire(RQ_LOCK(q))" acquire,
  .load "on" (qofOf (.var "t")),
  .ite (.ne (.var "on") (.add (.var "q") (.lit 1)))
    (seqs [.call "corelock_release(RQ_LOCK(q))" release, .assign "rq" (.lit 0), .ret]) .skip,
  .load "lv" (qlvOf (.var "t")),
  .ite (.eq (.var "lv") (.var "p"))
    (seqs [.call "corelock_release(RQ_LOCK(q))" release, .assign "rq" (.lit 1), .ret]) .skip,
  .call "runqueue_remove(q, t)" remove,
  .call "runqueue_insert(q, t, p)" insert,
  .call "corelock_release(RQ_LOCK(q))" release,
  .assign "rq" (.lit 1)])

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 3),
    .ite (.eq (.var "op") (.lit 2))
      -- requeue some thread at some level
      (seqs [.choose "t" (.lit NTHREADS),
             .assign "t" (.add (.var "t") (.lit 1)),
             .choose "p" (.lit NPRIO),
             requeue,
             .assign "mode" (.lit 0)])
      (.ite (.eq (.var "op") (.lit 0))
        -- arrive: win the wake CAS, as the drainer of wakelist.lean does
        (seqs [.choose "t" (.lit NTHREADS),
               .assign "t" (.add (.var "t") (.lit 1)),
               .cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING),
               .ite (.eq (.var "old") (.lit BLOCKED))
                 (.assign "mode" (.lit 1))
                 (.assign "mode" (.lit 0))])
        -- pick from some queue and run
        (seqs [.choose "q" (.lit NQUEUES),
               pick,
               .ite (.ne (.var "t") cNONE)
                 (seqs [.label "running",
                        .choose "b" (.lit 2),
                        .ite (.eq (.var "b") (.lit 0))
                          (.assign "mode" (.lit 1))
                          (.seq (.store (stateOf (.var "t")) (.lit BLOCKED))
                                (.assign "mode" (.lit 0)))])
                 (.assign "mode" (.lit 0))])),
    -- mode 1: enqueue t on some queue at a chosen level
    .ite (.eq (.var "mode") (.lit 1))
      (seqs [.choose "p" (.lit NPRIO), .choose "q" (.lit NQUEUES), enqueue])
      .skip])

def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
theorem prog_length : prog.length = 143 := by decide

set_option maxRecDepth 16000 in
theorem prog_eq : prog =
    [
      .br .tt 143,   -- 0
      .choose "op" (.lit 3),   -- 1
      .br (.eq (.var "op") (.lit 2)) 64,   -- 2
      .choose "t" (.lit 64),   -- 3
      .assign "t" (.add (.var "t") (.lit 1)),   -- 4
      .choose "p" (.lit 4),   -- 5
      .load "on" (Ref.at "qof" (.var "t")),   -- 6
      .br (.eq (.var "on") (.lit 0)) 11,   -- 7
      .assign "rq" (.lit 0),   -- 8
      .jmp 62,   -- 9
      .jmp 11,   -- 10
      .assign "q" (.sub (.var "on") (.lit 1)),   -- 11
      .prim "preempt_disable",   -- 12
      .fetchAdd "tk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 13
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 14
      .br (.ne (.var "sv") (.var "tk")) 19,   -- 15
      .prim "pause",   -- 16
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 17
      .jmp 15,   -- 18
      .load "on" (Ref.at "qof" (.var "t")),   -- 19
      .br (.ne (.var "on") (.add (.var "q") (.lit 1))) 26,   -- 20
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 21
      .prim "preempt_enable",   -- 22
      .assign "rq" (.lit 0),   -- 23
      .jmp 62,   -- 24
      .jmp 26,   -- 25
      .load "lv" (Ref.at "qlv" (.var "t")),   -- 26
      .br (.eq (.var "lv") (.var "p")) 33,   -- 27
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 28
      .prim "preempt_enable",   -- 29
      .assign "rq" (.lit 1),   -- 30
      .jmp 62,   -- 31
      .jmp 33,   -- 32
      .load "lv" (Ref.at "qlv" (.var "t")),   -- 33
      .assign "i" (.add (.mul (.var "q") (.lit 4)) (.var "lv")),   -- 34
      .load "pv" (Ref.at "qprev" (.var "t")),   -- 35
      .load "nx" (Ref.at "qnext" (.var "t")),   -- 36
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 40,   -- 37
      .store (Ref.at "qhead" (.var "i")) (.var "nx"),   -- 38
      .jmp 41,   -- 39
      .store (Ref.at "qnext" (.var "pv")) (.var "nx"),   -- 40
      .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 44,   -- 41
      .store (Ref.at "qtail" (.var "i")) (.var "pv"),   -- 42
      .jmp 45,   -- 43
      .store (Ref.at "qprev" (.var "nx")) (.var "pv"),   -- 44
      .store (Ref.at "qof" (.var "t")) (.lit 0),   -- 45
      .assign "i" (.add (.mul (.var "q") (.lit 4)) (.var "p")),   -- 46
      .store (Ref.at "qnext" (.var "t")) (.sym "THREAD_NONE" 0),   -- 47
      .load "hh" (Ref.at "qhead" (.var "i")),   -- 48
      .br (.eq (.var "hh") (.sym "THREAD_NONE" 0)) 53,   -- 49
      .store (Ref.at "qprev" (.var "t")) (.sym "THREAD_NONE" 0),   -- 50
      .store (Ref.at "qhead" (.var "i")) (.var "t"),   -- 51
      .jmp 56,   -- 52
      .load "tl" (Ref.at "qtail" (.var "i")),   -- 53
      .store (Ref.at "qprev" (.var "t")) (.var "tl"),   -- 54
      .store (Ref.at "qnext" (.var "tl")) (.var "t"),   -- 55
      .store (Ref.at "qtail" (.var "i")) (.var "t"),   -- 56
      .store (Ref.at "qlv" (.var "t")) (.var "p"),   -- 57
      .store (Ref.at "qof" (.var "t")) (.add (.var "q") (.lit 1)),   -- 58
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 59
      .prim "preempt_enable",   -- 60
      .assign "rq" (.lit 1),   -- 61
      .assign "mode" (.lit 0),   -- 62
      .jmp 115,   -- 63
      .br (.eq (.var "op") (.lit 0)) 73,   -- 64
      .choose "t" (.lit 64),   -- 65
      .assign "t" (.add (.var "t") (.lit 1)),   -- 66
      .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 67
      .br (.eq (.var "old") (.lit 0)) 71,   -- 68
      .assign "mode" (.lit 1),   -- 69
      .jmp 72,   -- 70
      .assign "mode" (.lit 0),   -- 71
      .jmp 115,   -- 72
      .choose "q" (.lit 16),   -- 73
      .prim "preempt_disable",   -- 74
      .fetchAdd "tk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 75
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 76
      .br (.ne (.var "sv") (.var "tk")) 81,   -- 77
      .prim "pause",   -- 78
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 79
      .jmp 77,   -- 80
      .assign "p" (.lit 0),   -- 81
      .assign "t" (.sym "THREAD_NONE" 0),   -- 82
      .br (.lt (.var "p") (.lit 4)) 92,   -- 83
      .assign "i" (.add (.mul (.var "q") (.lit 4)) (.var "p")),   -- 84
      .load "t" (Ref.at "qhead" (.var "i")),   -- 85
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 90,   -- 86
      .assign "lvl" (.var "p"),   -- 87
      .assign "p" (.lit 4),   -- 88
      .jmp 91,   -- 89
      .assign "p" (.add (.var "p") (.lit 1)),   -- 90
      .jmp 83,   -- 91
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 100,   -- 92
      .load "nx" (Ref.at "qnext" (.var "t")),   -- 93
      .store (Ref.at "qhead" (.var "i")) (.var "nx"),   -- 94
      .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 98,   -- 95
      .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 96
      .jmp 98,   -- 97
      .store (Ref.at "qof" (.var "t")) (.lit 0),   -- 98
      .jmp 100,   -- 99
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 103,   -- 100
      .cas "old" (Ref.at "state" (.var "t")) (.lit 2) (.lit 1),   -- 101
      .jmp 103,   -- 102
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 103
      .prim "preempt_enable",   -- 104
      .br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 114,   -- 105
      .label "running",   -- 106
      .choose "b" (.lit 2),   -- 107
      .br (.eq (.var "b") (.lit 0)) 111,   -- 108
      .assign "mode" (.lit 1),   -- 109
      .jmp 113,   -- 110
      .store (Ref.at "state" (.var "t")) (.lit 0),   -- 111
      .assign "mode" (.lit 0),   -- 112
      .jmp 115,   -- 113
      .assign "mode" (.lit 0),   -- 114
      .br (.eq (.var "mode") (.lit 1)) 142,   -- 115
      .choose "p" (.lit 4),   -- 116
      .choose "q" (.lit 16),   -- 117
      .prim "preempt_disable",   -- 118
      .fetchAdd "tk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 119
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 120
      .br (.ne (.var "sv") (.var "tk")) 125,   -- 121
      .prim "pause",   -- 122
      .load "sv" (Ref.at "lk_owner" (.var "q")),   -- 123
      .jmp 121,   -- 124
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
      .store (Ref.at "qof" (.var "t")) (.add (.var "q") (.lit 1)),   -- 137
      .store (Ref.at "state" (.var "t")) (.lit 2),   -- 138
      .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 139
      .prim "preempt_enable",   -- 140
      .jmp 142,   -- 141
      .jmp 0   -- 142
    ] := by
  decide

end Scheduler.RunQueue2
