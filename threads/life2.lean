-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import scheduler.whole3
import threads.thread_life
import threads.thread_alloc
import arch.x86_64.hal.fpu_loop
import model.Tactics
import model.Sim
import scheduler.loop_tso3

/-!
# threads/life2.lean

A thread's making and its end in the scheduler's real program: the
first module of the composition PLAN.md's "In flight" has on row S4.
threads/thread_life.lean proves the lifetime theorem of scheduler/
loop.lean's abstract program with an exit and the reaper's pass
beside it, assuming a discipline of the wakers (`Allowed`) and with
no creation; threads/thread_alloc.lean proves the thread cache of a
program of its own; arch/x86_64/hal/fpu_loop.lean has the
floating-point code in scheduler/whole3.lean's program with neither
a making nor an end. This module is the one program with all of it,
and the first of its theorems: it simulates whole3.lean's.

## The program

`prog` is scheduler/whole3.lean's program with `work` (pcs 7 to 206)
at the head of the loop's body, and five of that program's choices
made by the work (`swap`). In the work a thread, or a CPU's idle
thread where it says so:

* reads `current` (7), and forgets the last call's target (8, 9);
* 12 to 19, `firstAct`: if it is new, copies its start block's image
  into its own area, as user_thread_start does;
* then one of:
  - `reap`, threads/thread_life.lean's `thread_reap()`, its call of
    thread_free with a body: `unitReset` (the record's area and mark
    zeroed, the ghosts with them), threads/thread_alloc.lean's push
    onto the cache and the live count's drop, each under the cache's
    lock (`freeCap`);
  - `create`, thread_create's bookkeeping: threads/
    thread_alloc.lean's `thread_alloc()` (`allocCap`: a place among
    the live threads, THREAD_NONE at the cap; then a pop, or
    `unitNew`, the place given back when there is neither), the
    start block with the maker's saved image, and the record named
    as the target (`tg`) of the arrival this call of `schedule`
    makes: the first enqueue; an answer of THREAD_NONE makes no
    thread and names no target;
  - `wake`, a waker standing for every queue's: it takes an
    enrolled thread (`enr`) by compare-and-swap and names it as the
    target if it then reads it published BLOCKED, and gives the
    enrolment back if not;
  - hal/fpu_loop.lean's work: a write of its own area, or a return
    to ring 3 and the entry's save (not an idle thread);
  - `exitPre`, thread_life.lean's `thread_exit()` up to its call of
    `schedule` (not an idle thread): the ghost mark, the push onto
    the zombie list; the call is the loop's own, entered as a block
    with no sleep-queue lock, where thread_life.lean inlined a second
    copy of `schedule`;
* and, if it is about to block and is not exiting, enrols itself.

The five choices. scheduler/whole3.lean's body chooses to yield or to
block and which sleep-queue lock it holds (`op`, `sq`); its drain
chooses how many threads arrive and which (`more`, `t`). Here the
first two are the work's (`xop`, `xsq`: thread_exit's are a block
and no lock), the drain makes one arrival when the work named a
target and none otherwise, and the arrival is of that target. So no
thread arrives that a creation did not just make or a waker did not
just take off its queue: the discipline thread_life.lean assumes of
its schedules is the program's text here, with `enr` a stand-in for
the queues (a sleep queue's list, a turnstile's FIFO, an armed
callout), not the queues. The stub's wake of its interrupt thread
(thread_wakers.lean's set `M`) is not in it.

## What is proved

`rel_reach`: every state the program reaches projects to a state
scheduler/whole3.lean's program reaches (model/Sim.lean; `rm` keeps
that program's words and every local but the work's own). Each
instruction of the work is no step of it (`classes`: none writes a
word or a local of the loop's); each of the loop's is its own; each
of the five assignments is the loop's choice of the value assigned
(`choice_rel`: the value is below the choice's bound, by a `mod` in
the text); the read of `current` is no step because the loop's
invariant says it is `self` already. So scheduler/whole3_thm.lean's
theorems and scheduler/loop.lean's invariant hold beneath this
program, and `Sched` reads off what the work needs of them.

## What is proved of it since, and what is owed

The invariants of the words this program adds, with the scheduler's
facts through `rel_reach`: the lifetime theorem with no discipline
assumed (threads/life2_thm.lean: `recycle_published`,
`recycle_unlisted`, `zombie_states`, `wake_not_zombie`); the cache's
lock (threads/life2_cache.lean) and its chain (the token's,
life2_thm.lean's `cache_ok`); the token (threads/life2_tok.lean,
with `enr` its enrolled half); arch/x86_64/hal/fpu_life.lean,
fpu_loop.lean's `FInv` with the first act, the reset and the fork (a
new thread's state after its first act is its maker's at the fork);
x86-TSO, of the drained view (threads/life2_tso.lean,
arch/x86_64/hal/fpu_life_tso.lean). threads/life2_sim.py checks them
on executions (the arrival's compare-and-swap never fails and is
never of an exited thread; a record is reset only when exited,
published BLOCKED, owned by no CPU, no arrival's target and off both
lists; the cache holds only such records once each; the
floating-point clauses), and four wrong programs fail there.

## Over the capped allocation (2026-11-15)

Until 2026-11-15 the program took thread_alloc.lean's allocation
before the cap on threads (410 instructions); it takes `allocCap`
and `freeCap` now, the statements thread_alloc.c is emitted from
(449). New: thread_free's drop of the live count after its push
(57..67); thread_alloc's take of a place and its test (80..93), the
drop of a place no unit was found for where the bad path's prim was
(124..134), the answer THREAD_NONE at the cap (137) and the name's
test (138, 139). The count `clive` is read and written inside the
cache's lock only. Every other instruction is the old one moved:
old 0..56 stay, 57..68 move by 11, 69..98 by 25, 100 is 135, 101 on
by 39; old 99 (the prim) is gone. threads/life2_renum.py wrote the
listing, threads/life2_at.lean and the map, and renumbered the
family. A thread_alloc that answers THREAD_NONE makes no thread: it
holds no record from its answer on and names no target.

Found on the way to the invariant, then on executions with a waker
stalled at its take: a waker that reads the state and then takes the
enrolment can take a thread that was woken by another, ran and
enrolled again while still running; its arrival then fails and the
thread's wake is lost. The read is after the take here.

Found by the simulator: a new thread's clear of its mark in its first
act and thread_free's zeroing of the record each suffice alone for
the lazy restore; the theorem fails only without both.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2
open Model
open Scheduler.Whole (Stmt.ren Stmt.recall)
open Scheduler.Loop (stateOf curOf)
open Threads.Life (deadOf rnextOf)
open Threads.Alloc (seqs)
open Arch.FpuEntry (areaOf valOf)
open Arch.FpuLazy (fcpuOf)

/-! ## The words this program adds -/

def cNONE : Expr := .sym "THREAD_NONE" 0
def cBLOCKED : Expr := .sym "THREAD_BLOCKED" Threads.BLOCKED
/-- `enr[t]`: thread `t` is enrolled, on some queue a waker pops. -/
def enrOf (t : Expr) : Ref := Ref.at "enr" t
/-- `start[t]`: `t` is new and has not copied its start block. -/
def startOf (t : Expr) : Ref := Ref.at "start" t
/-- `sblk[t]`: the image in the start block made for `t`. -/
def sblkOf (t : Expr) : Ref := Ref.at "sblk" t
/-- `want[t]`, a ghost: the state `t`'s maker had at the fork. -/
def wantOf (t : Expr) : Ref := Ref.at "want" t

/-! ## The cache's statements, in this program's names -/

/-- The cache's record in hand is `ct` here: scheduler/whole3.lean's
`t` is the arrival's. -/
def renC : String → String
  | "t" => "ct" | x => x

/-- The cache's lock under names of its own (whole3.lean's `lk_next`
and `lk_owner` are the run queues'), and its link under the name the
zombie list has for the same field of the record, `reap_next`. -/
def renCW : String → String
  | "lk_next" => "tc_next" | "lk_owner" => "tc_owner" | "cnext" => "reap_next" | x => x

/-- `thread_unit_new()`, as threads/thread_alloc.lean specifies it,
over the records the loop has for workers. -/
def unitNew : Stmt := seqs
  [ .choose "u" (.lit Scheduler.Loop.NWORK),
    .assign "u" (.add (.var "u") (.lit (Scheduler.Loop.NCPU + 1))),
    .cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1),
    .ite (.eq (.var "ub") (.lit 0)) (.assign "ct" (.var "u")) .skip ]

/-- `thread_unit_reset(t)`: the record zeroed. Of what this program
models: the save area and its mark, with the ghosts (the thread that
was is no more). -/
def unitReset : Stmt := seqs
  [ .store (fcpuOf (.var "ct")) (.lit 0),
    .store (areaOf (.var "ct")) (.lit 0),
    .ghost (.store (valOf (.var "ct")) (.lit 0)),
    .ghost (.store (deadOf (.var "ct")) (.lit 0)) ]

def cacheBodies (txt : String) (b : Stmt) : Stmt :=
  if txt = "t = thread_unit_new()" then unitNew
  else if txt = "thread_unit_reset(t)" then unitReset
  else b

/-- `thread_alloc()` and `thread_free(t)`: threads/thread_alloc.lean's
statements, the capped ones the C is emitted from (`allocCap`,
`freeCap`; until 2026-11-15 the allocation before the cap). -/
def alloc : Stmt := Stmt.recall cacheBodies (Stmt.ren renC renCW Threads.Alloc.allocCap)
def free : Stmt := Stmt.recall cacheBodies (Stmt.ren renC renCW Threads.Alloc.freeCap)

/-! ## The reaper's pass and the exit -/

/-- `thread_reap()`: threads/thread_life.lean's statement, with
thread_free's body in its call. -/
def reap : Stmt :=
  Stmt.recall (fun txt b => if txt = "thread_free(rz)" then .seq (.assign "ct" (.var "rz")) free
    else b) Threads.Life.threadReap

/-- `thread_exit()` up to its call of `schedule`: threads/
thread_life.lean's text. The call is the loop's own, entered with
SCHED_BLOCK and no sleep-queue lock (`xop`, `xsq`). -/
def exitPre : Stmt := seqs
  [ .prim "intr_disable",
    .load "xt" (curOf .cpu),
    .ghost (.store (deadOf (.var "xt")) (.lit 1)),
    .load "xold" "zombies",
    .store (rnextOf (.var "xt")) (.var "xold"),
    .cas "xseen" "zombies" (.var "xold") (.var "xt"),
    .«while» (.ne (.var "xseen") (.var "xold")) (seqs
      [ .assign "xold" (.var "xseen"),
        .store (rnextOf (.var "xt")) (.var "xold"),
        .cas "xseen" "zombies" (.var "xold") (.var "xt") ]),
    .assign "xop" (.lit 1),
    .assign "xsq" (.lit 0) ]

/-! ## The making -/

/-- thread_create's bookkeeping: a record from the cache, its start
block with the maker's saved image, and the record named as the
target of this call of `schedule`'s arrival, the first enqueue. -/
def create : Stmt := seqs
  [ .call "ct = thread_alloc()" alloc,
    .ite (.ne (.var "ct") cNONE) (seqs
      [ .load "im" (areaOf (.var "self")),
        .store (sblkOf (.var "ct")) (.var "im"),
        .ghost (.seq (.load "gv" (valOf (.var "self"))) (.store (wantOf (.var "ct")) (.var "gv"))),
        .store (startOf (.var "ct")) (.lit 1),
        .assign "tg" (.var "ct"),
        .assign "hv" (.lit 1) ]) .skip ]

/-- A new thread's first act (user_thread_start): its start block's
image into its own area, the mark cleared first as fpu_area_copy
does. -/
def firstAct : Stmt := seqs
  [ .load "sb" (startOf (.var "self")),
    .ite (.eq (.var "sb") (.lit 1)) (seqs
      [ .store (fcpuOf (.var "self")) (.lit 0),
        .load "im" (sblkOf (.var "self")),
        .store (areaOf (.var "self")) (.var "im"),
        .ghost (.store (valOf (.var "self")) (.var "im")),
        .store (startOf (.var "self")) (.lit 0) ]) .skip ]

/-- A waker, standing for every queue's: it takes an enrolled thread
by compare-and-swap, and names it as the arrival's target if it then
finds it published BLOCKED; a thread that has enrolled and not yet
switched out is given its enrolment back, as a queue's lock held
across the switch keeps a waker from one. The read is after the
take: before it, a thread found BLOCKED could be woken by another
waker, run, and enrol again. -/
def wake : Stmt := seqs
  [ .choose "wx" (.lit Scheduler.Loop.NWORK),
    .assign "wx" (.add (.var "wx") (.lit (Scheduler.Loop.NCPU + 1))),
    .cas "wo" (enrOf (.var "wx")) (.lit 1) (.lit 0),
    .ite (.eq (.var "wo") (.lit 1)) (seqs
      [ .load "ws" (stateOf (.var "wx")),
        .ite (.eq (.var "ws") cBLOCKED)
          (seqs [ .assign "tg" (.var "wx"), .assign "hv" (.lit 1) ])
          (.store (enrOf (.var "wx")) (.lit 1)) ]) .skip ]

/-! ## The work and the program -/

def notIdle : Cond := .ne (.var "self") (.add .cpu (.lit 1))

/-- What a thread does between two calls of `schedule`. -/
def work : Stmt := seqs
  [ Arch.FpuLoop.threadSelf,
    .assign "tg" cNONE,
    .assign "hv" (.lit 0),
    .choose "xop" (.lit 2),
    .choose "xsq" (.lit 3),
    firstAct,
    .choose "role" (.lit 7),
    .ite (.eq (.var "role") (.lit 1)) (.call "thread_reap()" reap) .skip,
    .ite (.eq (.var "role") (.lit 2)) create .skip,
    .ite (.eq (.var "role") (.lit 3)) wake .skip,
    .ite (.and (.eq (.var "role") (.lit 4)) notIdle) Arch.FpuLazy.exec .skip,
    .ite (.and (.eq (.var "role") (.lit 5)) notIdle)
      (seqs [ .label "cli", Arch.FpuLazy.load, Arch.FpuEntry.user, Arch.FpuEntry.save ]) .skip,
    .ite (.and (.eq (.var "role") (.lit 6)) notIdle) exitPre
      (.ite (.and (.eq (.var "xop") (.lit 1)) notIdle)
        (.store (enrOf (.var "self")) (.lit 1)) .skip) ]

def workL : List Instr := compile work 7

/-- The number of instructions of `work`. -/
def LEN : Nat := 200

/-- Where scheduler/whole3.lean's pc `t` is in this program. -/
def shift (t : Nat) : Nat := if 7 ≤ t then t + LEN else t

/-- An instruction with its targets moved. -/
def retarget : Instr → Instr
  | .br c t => .br c (shift t)
  | .jmp t => .jmp (shift t)
  | .ctxinit t pc => .ctxinit t (shift pc)
  | i => i

/-- scheduler/whole3.lean's instruction at its pc `p`, as this program
has it: moved, and five of its choices made by the work. The body's
yield or block and its sleep-queue lock are the work's `xop` and
`xsq` (thread_exit's are a block with no lock); the drain makes one
arrival when the work named a target and none otherwise, and the
arrival is aimed at that target and at no other thread. -/
def swap (p : Nat) (i : Instr) : Instr :=
  if p = 7 then .assign "op" (.mod (.var "xop") (.lit 2))
  else if p = 14 then .assign "sq" (.mod (.var "xsq") (.lit 3))
  else if p = 21 then .assign "more" (.mod (.var "hv") (.lit 2))
  else if p = 23 then .assign "t" (.mod (.sub (.var "tg") (.lit 5)) (.lit 8))
  else if p = 68 then .assign "more" (.lit 0)
  else retarget i

/-- What every CPU and every thread's context runs: scheduler/
whole3.lean's program with `work` at the head of the loop's body. -/
def prog : List Instr :=
  (Scheduler.Whole3.progL.take 7).map retarget ++ workL ++
  (List.range 242).map fun j => swap (j + 7) (Scheduler.Whole3.progL.getD (j + 7) .fence)

set_option maxRecDepth 16000 in
/-- The program as a literal, so pcs can be named. -/
def progL : List Instr :=
  [
    .assign "me" .cpu,   -- 0
    .assign "self" (.add .cpu (.lit 1)),   -- 1
    .assign "fresh" (.lit 0),   -- 2
    .store (Ref.at "state" (.var "self")) (.lit 1),   -- 3
    .store (Ref.at "current" (.var "me")) (.var "self"),   -- 4
    .store (Ref.at "idle" (.var "me")) (.var "self"),   -- 5
    .br .tt 449,   -- 6
    .load "self" (Ref.at "current" .cpu),   -- 7
    .assign "tg" (.sym "THREAD_NONE" 0),   -- 8
    .assign "hv" (.lit 0),   -- 9
    .choose "xop" (.lit 2),   -- 10
    .choose "xsq" (.lit 3),   -- 11
    .load "sb" (Ref.at "start" (.var "self")),   -- 12
    .br (.eq (.var "sb") (.lit 1)) 20,   -- 13
    .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 14
    .load "im" (Ref.at "sblk" (.var "self")),   -- 15
    .store (Ref.at "area" (.var "self")) (.var "im"),   -- 16
    .store (Ref.at "val" (.var "self")) (.var "im"),   -- 17
    .store (Ref.at "start" (.var "self")) (.lit 0),   -- 18
    .jmp 20,   -- 19
    .choose "role" (.lit 7),   -- 20
    .br (.eq (.var "role") (.lit 1)) 79,   -- 21
    .xchg "rb" (Ref.scalar "reap_busy") (.lit 1),   -- 22
    .assign "rmore" (.lit 1),   -- 23
    .br (.ne (.var "rb") (.lit 0)) 27,   -- 24
    .jmp 78,   -- 25
    .jmp 27,   -- 26
    .load "rz" (Ref.scalar "reaping"),   -- 27
    .br (.eq (.var "rz") (.sym "THREAD_NONE" 0)) 32,   -- 28
    .xchg "rz" (Ref.scalar "zombies") (.sym "THREAD_NONE" 0),   -- 29
    .store (Ref.scalar "reaping") (.var "rz"),   -- 30
    .jmp 32,   -- 31
    .assign "rgo" (.lit 1),   -- 32
    .br (.and (.eq (.var "rgo") (.lit 1)) (.ne (.var "rz") (.sym "THREAD_NONE" 0))) 73,   -- 33
    .load "rseen" (Ref.at "state" (.var "rz")),   -- 34
    .br (.eq (.var "rseen") (.sym "THREAD_BLOCKED" 0)) 71,   -- 35
    .load "rn" (Ref.at "reap_next" (.var "rz")),   -- 36
    .store (Ref.scalar "reaping") (.var "rn"),   -- 37
    .assign "ct" (.var "rz"),   -- 38
    .store (Ref.at "fcpu" (.var "ct")) (.lit 0),   -- 39
    .store (Ref.at "area" (.var "ct")) (.lit 0),   -- 40
    .store (Ref.at "val" (.var "ct")) (.lit 0),   -- 41
    .store (Ref.at "dead" (.var "ct")) (.lit 0),   -- 42
    .prim "preempt_disable",   -- 43
    .fetchAdd "tk" (Ref.scalar "tc_next") (.lit 1),   -- 44
    .load "sv" (Ref.scalar "tc_owner"),   -- 45
    .br (.ne (.var "sv") (.var "tk")) 50,   -- 46
    .prim "pause",   -- 47
    .load "sv" (Ref.scalar "tc_owner"),   -- 48
    .jmp 46,   -- 49
    .load "h" (Ref.scalar "chead"),   -- 50
    .store (Ref.at "reap_next" (.var "ct")) (.var "h"),   -- 51
    .store (Ref.scalar "chead") (.var "ct"),   -- 52
    .load "nf" (Ref.scalar "cfree"),   -- 53
    .store (Ref.scalar "cfree") (.add (.var "nf") (.lit 1)),   -- 54
    .fetchAdd "_" (Ref.scalar "tc_owner") (.lit 1),   -- 55
    .prim "preempt_enable",   -- 56
    .prim "preempt_disable",   -- 57
    .fetchAdd "tk" (Ref.scalar "tc_next") (.lit 1),   -- 58
    .load "sv" (Ref.scalar "tc_owner"),   -- 59
    .br (.ne (.var "sv") (.var "tk")) 64,   -- 60
    .prim "pause",   -- 61
    .load "sv" (Ref.scalar "tc_owner"),   -- 62
    .jmp 60,   -- 63
    .load "nl" (Ref.scalar "clive"),   -- 64
    .store (Ref.scalar "clive") (.sub (.var "nl") (.lit 1)),   -- 65
    .fetchAdd "_" (Ref.scalar "tc_owner") (.lit 1),   -- 66
    .prim "preempt_enable",   -- 67
    .fetchAdd "_" (Ref.scalar "reaped") (.lit 1),   -- 68
    .assign "rz" (.var "rn"),   -- 69
    .jmp 72,   -- 70
    .assign "rgo" (.lit 0),   -- 71
    .jmp 33,   -- 72
    .assign "rmore" (.lit 0),   -- 73
    .br (.ne (.var "rz") (.sym "THREAD_NONE" 0)) 77,   -- 74
    .assign "rmore" (.lit 1),   -- 75
    .jmp 77,   -- 76
    .store (Ref.scalar "reap_busy") (.lit 0),   -- 77
    .jmp 79,   -- 78
    .br (.eq (.var "role") (.lit 2)) 150,   -- 79
    .prim "preempt_disable",   -- 80
    .fetchAdd "tk" (Ref.scalar "tc_next") (.lit 1),   -- 81
    .load "sv" (Ref.scalar "tc_owner"),   -- 82
    .br (.ne (.var "sv") (.var "tk")) 87,   -- 83
    .prim "pause",   -- 84
    .load "sv" (Ref.scalar "tc_owner"),   -- 85
    .jmp 83,   -- 86
    .load "nl" (Ref.scalar "clive"),   -- 87
    .br (.lt (.var "nl") (.sym "THREADS_MAX" 1024)) 91,   -- 88
    .store (Ref.scalar "clive") (.add (.var "nl") (.lit 1)),   -- 89
    .jmp 91,   -- 90
    .fetchAdd "_" (Ref.scalar "tc_owner") (.lit 1),   -- 91
    .prim "preempt_enable",   -- 92
    .br (.lt (.var "nl") (.sym "THREADS_MAX" 1024)) 137,   -- 93
    .prim "preempt_disable",   -- 94
    .fetchAdd "tk" (Ref.scalar "tc_next") (.lit 1),   -- 95
    .load "sv" (Ref.scalar "tc_owner"),   -- 96
    .br (.ne (.var "sv") (.var "tk")) 101,   -- 97
    .prim "pause",   -- 98
    .load "sv" (Ref.scalar "tc_owner"),   -- 99
    .jmp 97,   -- 100
    .load "ct" (Ref.scalar "chead"),   -- 101
    .br (.ne (.var "ct") (.sym "THREAD_NONE" 0)) 109,   -- 102
    .load "h" (Ref.at "reap_next" (.var "ct")),   -- 103
    .store (Ref.scalar "chead") (.var "h"),   -- 104
    .store (Ref.at "reap_next" (.var "ct")) (.sym "THREAD_NONE" 0),   -- 105
    .load "nf" (Ref.scalar "cfree"),   -- 106
    .store (Ref.scalar "cfree") (.sub (.var "nf") (.lit 1)),   -- 107
    .jmp 109,   -- 108
    .fetchAdd "_" (Ref.scalar "tc_owner") (.lit 1),   -- 109
    .prim "preempt_enable",   -- 110
    .br (.eq (.var "ct") (.sym "THREAD_NONE" 0)) 123,   -- 111
    .choose "mb" (.lit 2),   -- 112
    .br (.ne (.var "mb") (.lit 0)) 122,   -- 113
    .label "refill",   -- 114
    .choose "u" (.lit 8),   -- 115
    .assign "u" (.add (.var "u") (.lit 5)),   -- 116
    .cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1),   -- 117
    .br (.eq (.var "ub") (.lit 0)) 121,   -- 118
    .assign "ct" (.var "u"),   -- 119
    .jmp 121,   -- 120
    .jmp 122,   -- 121
    .jmp 123,   -- 122
    .br (.eq (.var "ct") (.sym "THREAD_NONE" 0)) 136,   -- 123
    .prim "preempt_disable",   -- 124
    .fetchAdd "tk" (Ref.scalar "tc_next") (.lit 1),   -- 125
    .load "sv" (Ref.scalar "tc_owner"),   -- 126
    .br (.ne (.var "sv") (.var "tk")) 131,   -- 127
    .prim "pause",   -- 128
    .load "sv" (Ref.scalar "tc_owner"),   -- 129
    .jmp 127,   -- 130
    .load "nl" (Ref.scalar "clive"),   -- 131
    .store (Ref.scalar "clive") (.sub (.var "nl") (.lit 1)),   -- 132
    .fetchAdd "_" (Ref.scalar "tc_owner") (.lit 1),   -- 133
    .prim "preempt_enable",   -- 134
    .jmp 136,   -- 135
    .jmp 138,   -- 136
    .assign "ct" (.sym "THREAD_NONE" 0),   -- 137
    .br (.ne (.var "ct") (.sym "THREAD_NONE" 0)) 140,   -- 138
    .jmp 140,   -- 139
    .br (.ne (.var "ct") (.sym "THREAD_NONE" 0)) 149,   -- 140
    .load "im" (Ref.at "area" (.var "self")),   -- 141
    .store (Ref.at "sblk" (.var "ct")) (.var "im"),   -- 142
    .load "gv" (Ref.at "val" (.var "self")),   -- 143
    .store (Ref.at "want" (.var "ct")) (.var "gv"),   -- 144
    .store (Ref.at "start" (.var "ct")) (.lit 1),   -- 145
    .assign "tg" (.var "ct"),   -- 146
    .assign "hv" (.lit 1),   -- 147
    .jmp 149,   -- 148
    .jmp 150,   -- 149
    .br (.eq (.var "role") (.lit 3)) 163,   -- 150
    .choose "wx" (.lit 8),   -- 151
    .assign "wx" (.add (.var "wx") (.lit 5)),   -- 152
    .cas "wo" (Ref.at "enr" (.var "wx")) (.lit 1) (.lit 0),   -- 153
    .br (.eq (.var "wo") (.lit 1)) 162,   -- 154
    .load "ws" (Ref.at "state" (.var "wx")),   -- 155
    .br (.eq (.var "ws") (.sym "THREAD_BLOCKED" 0)) 160,   -- 156
    .assign "tg" (.var "wx"),   -- 157
    .assign "hv" (.lit 1),   -- 158
    .jmp 161,   -- 159
    .store (Ref.at "enr" (.var "wx")) (.lit 1),   -- 160
    .jmp 162,   -- 161
    .jmp 163,   -- 162
    .br (.and (.eq (.var "role") (.lit 4)) (.ne (.var "self") (.add .cpu (.lit 1)))) 169,   -- 163
    .choose "v" (.lit 4),   -- 164
    .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 165
    .store (Ref.at "area" (.var "self")) (.var "v"),   -- 166
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 167
    .jmp 169,   -- 168
    .br (.and (.eq (.var "role") (.lit 5)) (.ne (.var "self") (.add .cpu (.lit 1)))) 189,   -- 169
    .label "cli",   -- 170
    .load "o" (Ref.at "owner" .cpu),   -- 171
    .load "f" (Ref.at "fcpu" (.var "self")),   -- 172
    .br (.and (.eq (.var "o") (.var "self")) (.eq (.var "f") (.add .cpu (.lit 1)))) 177,   -- 173
    .label "this CPU's registers are the thread's",   -- 174
    .load "a" (Ref.at "area" (.var "self")),   -- 175
    .jmp 181,   -- 176
    .store (Ref.at "owner" .cpu) (.var "self"),   -- 177
    .load "a" (Ref.at "area" (.var "self")),   -- 178
    .store (Ref.at "reg" (.var "me")) (.var "a"),   -- 179
    .store (Ref.at "fcpu" (.var "self")) (.add .cpu (.lit 1)),   -- 180
    .label "leave",   -- 181
    .choose "v" (.lit 4),   -- 182
    .store (Ref.at "reg" (.var "me")) (.var "v"),   -- 183
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 184
    .label "enter",   -- 185
    .load "r" (Ref.at "reg" (.var "me")),   -- 186
    .store (Ref.at "area" (.var "self")) (.var "r"),   -- 187
    .jmp 189,   -- 188
    .br (.and (.eq (.var "role") (.lit 6)) (.ne (.var "self") (.add .cpu (.lit 1)))) 204,   -- 189
    .prim "intr_disable",   -- 190
    .load "xt" (Ref.at "current" .cpu),   -- 191
    .store (Ref.at "dead" (.var "xt")) (.lit 1),   -- 192
    .load "xold" (Ref.scalar "zombies"),   -- 193
    .store (Ref.at "reap_next" (.var "xt")) (.var "xold"),   -- 194
    .cas "xseen" (Ref.scalar "zombies") (.var "xold") (.var "xt"),   -- 195
    .br (.ne (.var "xseen") (.var "xold")) 201,   -- 196
    .assign "xold" (.var "xseen"),   -- 197
    .store (Ref.at "reap_next" (.var "xt")) (.var "xold"),   -- 198
    .cas "xseen" (Ref.scalar "zombies") (.var "xold") (.var "xt"),   -- 199
    .jmp 196,   -- 200
    .assign "xop" (.lit 1),   -- 201
    .assign "xsq" (.lit 0),   -- 202
    .jmp 207,   -- 203
    .br (.and (.eq (.var "xop") (.lit 1)) (.ne (.var "self") (.add .cpu (.lit 1)))) 207,   -- 204
    .store (Ref.at "enr" (.var "self")) (.lit 1),   -- 205
    .jmp 207,   -- 206
    .assign "op" (.mod (.var "xop") (.lit 2)),   -- 207
    .assign "st" (.lit 1),   -- 208
    .br (.eq (.var "op") (.lit 1)) 217,   -- 209
    .load "idl" (Ref.at "idle" .cpu),   -- 210
    .br (.eq (.var "self") (.var "idl")) 213,   -- 211
    .jmp 216,   -- 212
    .assign "st" (.lit 2),   -- 213
    .assign "sq" (.mod (.var "xsq") (.lit 3)),   -- 214
    .store (Ref.at "blk" .cpu) (.var "sq"),   -- 215
    .jmp 217,   -- 216
    .assign "me" .cpu,   -- 217
    .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 218
    .load "cur" (Ref.at "current" (.var "me")),   -- 219
    .load "idl" (Ref.at "idle" (.var "me")),   -- 220
    .assign "more" (.mod (.var "hv") (.lit 2)),   -- 221
    .br (.eq (.var "more") (.lit 1)) 270,   -- 222
    .assign "t" (.mod (.sub (.var "tg") (.lit 5)) (.lit 8)),   -- 223
    .assign "t" (.add (.var "t") (.lit 5)),   -- 224
    .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 225
    .br (.eq (.var "old") (.lit 0)) 268,   -- 226
    .assign "fresh" (.lit 1),   -- 227
    .ctxinit (.var "t") 393,   -- 228
    .assign "fresh" (.lit 0),   -- 229
    .choose "kind" (.lit 2),   -- 230
    .br (.eq (.var "kind") (.lit 0)) 263,   -- 231
    .assign "et" (.var "t"),   -- 232
    .choose "ep" (.lit 4),   -- 233
    .choose "pin" (.lit 2),   -- 234
    .br (.eq (.var "pin") (.lit 1)) 238,   -- 235
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 236
    .jmp 239,   -- 237
    .assign "eq" .cpu,   -- 238
    .prim "preempt_disable",   -- 239
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 240
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 241
    .br (.ne (.var "es") (.var "ek")) 246,   -- 242
    .prim "pause",   -- 243
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 244
    .jmp 242,   -- 245
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 246
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 247
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 248
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 253,   -- 249
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 250
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 251
    .jmp 256,   -- 252
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 253
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 254
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 255
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 256
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 257
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 258
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 259
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 260
    .prim "preempt_enable",   -- 261
    .jmp 267,   -- 262
    .choose "d" (.lit 4),   -- 263
    .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 264
    .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 265
    .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 266
    .jmp 268,   -- 267
    .assign "more" (.lit 0),   -- 268
    .jmp 222,   -- 269
    .xchg "wr" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.sym "THREAD_NONE" 0),   -- 270
    .br (.eq (.var "wr") (.sym "THREAD_NONE" 0)) 274,   -- 271
    .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 272
    .jmp 275,   -- 273
    .assign "wc" (.var "wr"),   -- 274
    .assign "wi" (.lit 0),   -- 275
    .br (.and (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.lt (.var "wi") (.sym "DRAIN_BATCH" 2))) 314,   -- 276
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 277
    .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 281,   -- 278
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 279
    .jmp 278,   -- 280
    .assign "et" (.var "wc"),   -- 281
    .choose "ep" (.lit 4),   -- 282
    .choose "pin" (.lit 2),   -- 283
    .br (.eq (.var "pin") (.lit 1)) 287,   -- 284
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 285
    .jmp 288,   -- 286
    .assign "eq" .cpu,   -- 287
    .prim "preempt_disable",   -- 288
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 289
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 290
    .br (.ne (.var "es") (.var "ek")) 295,   -- 291
    .prim "pause",   -- 292
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 293
    .jmp 291,   -- 294
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 295
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 296
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 297
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 302,   -- 298
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 299
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 300
    .jmp 305,   -- 301
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 302
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 303
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 304
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 305
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 306
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 307
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 308
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 309
    .prim "preempt_enable",   -- 310
    .assign "wc" (.var "wn"),   -- 311
    .assign "wi" (.add (.var "wi") (.lit 1)),   -- 312
    .jmp 276,   -- 313
    .xchg "_" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.var "wc"),   -- 314
    .br (.or (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.ne (.var "wr") (.sym "THREAD_NONE" 0))) 318,   -- 315
    .prim "wakelist_rearm",   -- 316
    .jmp 318,   -- 317
    .choose "nc" (.lit 5),   -- 318
    .assign "lim" (.lit 2),   -- 319
    .br (.eq (.var "cur") (.var "idl")) 323,   -- 320
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 321
    .jmp 323,   -- 322
    .assign "next" (.sym "THREAD_NONE" 0),   -- 323
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 324
    .assign "off" (.lit 1),   -- 325
    .assign "rnd" (.lit 0),   -- 326
    .br (.lt (.var "rnd") (.var "lim")) 368,   -- 327
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 361,   -- 328
    .prim "preempt_disable",   -- 329
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 330
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 331
    .br (.ne (.var "ps") (.var "pk")) 336,   -- 332
    .prim "pause",   -- 333
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 334
    .jmp 332,   -- 335
    .assign "pp" (.lit 0),   -- 336
    .assign "next" (.sym "THREAD_NONE" 0),   -- 337
    .br (.lt (.var "pp") (.lit 4)) 347,   -- 338
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 339
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 340
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 345,   -- 341
    .assign "lvl" (.var "pp"),   -- 342
    .assign "pp" (.lit 4),   -- 343
    .jmp 346,   -- 344
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 345
    .jmp 338,   -- 346
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 355,   -- 347
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 348
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 349
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 353,   -- 350
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 351
    .jmp 353,   -- 352
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 353
    .jmp 355,   -- 354
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 358,   -- 355
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 356
    .jmp 358,   -- 357
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 358
    .prim "preempt_enable",   -- 359
    .jmp 361,   -- 360
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 361
    .br (.eq (.var "rnd") (.lit 1)) 365,   -- 362
    .assign "q" (.var "me"),   -- 363
    .jmp 367,   -- 364
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 365
    .assign "off" (.add (.var "off") (.lit 1)),   -- 366
    .jmp 327,   -- 367
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 385,   -- 368
    .assign "keep" (.lit 0),   -- 369
    .br (.eq (.var "cur") (.var "idl")) 373,   -- 370
    .assign "keep" (.lit 1),   -- 371
    .jmp 373,   -- 372
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 376,   -- 373
    .assign "keep" (.lit 1),   -- 374
    .jmp 376,   -- 375
    .br (.eq (.var "keep") (.lit 1)) 382,   -- 376
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 377
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 378
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 379
    .assign "dosw" (.lit 0),   -- 380
    .jmp 384,   -- 381
    .assign "next" (.var "idl"),   -- 382
    .assign "dosw" (.lit 1),   -- 383
    .jmp 386,   -- 384
    .assign "dosw" (.lit 1),   -- 385
    .br (.eq (.var "dosw") (.lit 1)) 448,   -- 386
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 387
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 388
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 389
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 390
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 391
    .switch (.var "cur") (.var "next"),   -- 392
    .br (.eq (.var "fresh") (.lit 1)) 397,   -- 393
    .assign "self" (.var "t"),   -- 394
    .assign "fresh" (.lit 0),   -- 395
    .jmp 397,   -- 396
    .assign "me" .cpu,   -- 397
    .load "p" (Ref.at "prev" (.var "me")),   -- 398
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 399
    .load "n" (Ref.at "next" (.var "me")),   -- 400
    .load "idl" (Ref.at "idle" (.var "me")),   -- 401
    .br (.eq (.var "p") (.var "idl")) 405,   -- 402
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 403
    .jmp 446,   -- 404
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 438,   -- 405
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 406
    .assign "et" (.var "p"),   -- 407
    .choose "ep" (.lit 4),   -- 408
    .choose "pin" (.lit 2),   -- 409
    .br (.eq (.var "pin") (.lit 1)) 413,   -- 410
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 411
    .jmp 414,   -- 412
    .assign "eq" .cpu,   -- 413
    .prim "preempt_disable",   -- 414
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 415
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 416
    .br (.ne (.var "es") (.var "ek")) 421,   -- 417
    .prim "pause",   -- 418
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 419
    .jmp 417,   -- 420
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 421
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 422
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 423
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 428,   -- 424
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 425
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 426
    .jmp 431,   -- 427
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 428
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 429
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 430
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 431
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 432
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 433
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 434
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 435
    .prim "preempt_enable",   -- 436
    .jmp 446,   -- 437
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 438
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 439
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 440
    .load "lk" (Ref.at "blk" (.var "me")),   -- 441
    .br (.ne (.var "lk") (.lit 0)) 446,   -- 442
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 443
    .prim "sq_serve",   -- 444
    .jmp 446,   -- 445
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 446
    .jmp 448,   -- 447
    .jmp 6   -- 448
  ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 449 := by decide +kernel

set_option maxRecDepth 2000

/-! ## The map onto the loop's program -/

/-- The pc map: the work stands before the first instruction of the
loop's body; the rest is scheduler/whole3.lean's instruction, `LEN`
on. -/
def phi (p : Nat) : Nat := if p ≤ 7 then p else if p ≤ 207 then 7 else p - 200

/-- The words of scheduler/whole3.lean's program. -/
def loopW : List String :=
  ["blk", "current", "idle", "lk_next", "lk_owner", "need_resched", "next", "pcount", "prev",
   "prevst", "qhead", "qlv", "qnext", "qof", "qprev", "qtail", "slice", "state", "whead", "wnext"]

/-- The work's own locals (and the discarded `_`). -/
def workLoc : List String :=
  ["_", "tg", "hv", "xop", "xsq", "sb", "im", "role", "rb", "rmore", "rz", "rgo", "rseen", "rn",
   "ct", "h", "nf", "tk", "sv", "u", "ub", "mb", "gv", "wx", "ws", "wo", "fk", "v", "o", "f",
   "a", "r", "xt", "xold", "xseen", "nl"]

/-- What the loop's program has: its words, and every local but the
work's own. -/
def rm : RMap where
  keepW := fun w => loopW.contains w
  keepL := fun x => !workLoc.contains x
  φ := phi

/-- A pc whose instruction is no step of the loop's program. -/
def chkS (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => stutterOK rm p ins
  | none => false

/-- A pc whose instruction is the loop's program's at `phi p`. -/
def chkM (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => matchOK rm Scheduler.Whole3.progL p ins
  | none => false

/-- A pc where the loop's program chooses and this one assigns a
value below the choice's bound. -/
def chkC (p : Nat) : Bool :=
  match progL[p]?, Scheduler.Whole3.progL[phi p]? with
  | some (.assign x (.mod _ (.lit b))), some (.choose x' (.lit b')) =>
      x == x' && b == b' && decide (0 < b) && rm.keepL x && (phi (p + 1) == phi p + 1)
  | some (.assign x (.lit 0)), some (.choose x' (.lit b')) =>
      x == x' && decide (0 < b') && rm.keepL x && (phi (p + 1) == phi p + 1)
  | _, _ => false

set_option maxRecDepth 100000 in
/-- Every pc stutters, matches or assigns for a choice, but the read
of `current`, the prepared context and the switch. -/
theorem classes : ∀ p, p < 449 →
    (chkS p || chkM p || chkC p || p == 7 || p == 228 || p == 392) = true := by
  decide +kernel

variable {n : Nat}

theorem sim_stutter {c a : Sys n} {k : Fin n} {v : Nat} (he : rm.absS c = rm.projS a)
    (h : chkS (c.cpu k).pc = true) : rm.absS (step prog c k v) = rm.projS a := by
  unfold chkS at h
  rw [prog_eq]
  cases hins : progL[(c.cpu k).pc]? with
  | none => rw [hins] at h; cases h
  | some ins => rw [hins] at h; exact stutter_rel rm he hins h

theorem sim_match {c a : Sys n} {k : Fin n} {v : Nat} (he : rm.absS c = rm.projS a)
    (h : chkM (c.cpu k).pc = true) :
    rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole3.prog a k v) := by
  unfold chkM at h
  rw [prog_eq, Scheduler.Whole3.prog_eq]
  cases hins : progL[(c.cpu k).pc]? with
  | none => rw [hins] at h; cases h
  | some ins =>
    rw [hins] at h
    obtain ⟨insA, hA, hk⟩ := matchOK_abs h
    have hA' : Scheduler.Whole3.progL[(a.cpu k).pc]? = some insA := by
      rw [rel_pc rm he k]; exact hA
    exact match_rel rm he hins h hA' hk

/-- An assignment of `val`, below the bound, where the loop's program
chooses: the loop's step that chooses `val`. -/
theorem choice_rel {c a : Sys n} {k : Fin n} {v : Nat} {x : String} {e : Expr} {b : Nat}
    (he : rm.absS c = rm.projS a)
    (hc : progL[(c.cpu k).pc]? = some (.assign x e))
    (ha : Scheduler.Whole3.progL[phi (c.cpu k).pc]? = some (.choose x (.lit b)))
    (hlt : e.eval (c.cpu k) < b) (hx : rm.keepL x = true)
    (hφ : phi ((c.cpu k).pc + 1) = phi (c.cpu k).pc + 1) :
    rm.absS (step prog c k v) =
      rm.projS (step Scheduler.Whole3.prog a k (e.eval (c.cpu k))) := by
  have hA : Scheduler.Whole3.progL[(a.cpu k).pc]? = some (.choose x (.lit b)) := by
    rw [rel_pc rm he k]; exact ha
  rw [prog_eq, Scheduler.Whole3.prog_eq]
  simp only [step, hc, hA, execInstr, Expr.eval, hlt, ite_true]
  refine Sys.ext' ?_ ?_ ?_
  · show rm.store c.g = rm.store a.g
    exact rel_g rm he
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · show phi ((c.cpu i).pc + 1) = (a.cpu i).pc + 1
        rw [hφ, rel_pc rm he i]; rfl
      · exact (rel_id rm he i).symm
      · show rm.locals (upd (c.cpu i).l x _) = rm.locals (upd (a.cpu i).l x _)
        rw [rm.locals_upd_kept hx, rm.locals_upd_kept hx, rel_locals rm he i]
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu rm he i
  · funext t; exact rel_ctx rm he t

theorem sim_choice {c a : Sys n} {k : Fin n} {v : Nat} (he : rm.absS c = rm.projS a)
    (h : chkC (c.cpu k).pc = true) :
    ∃ v', rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole3.prog a k v') := by
  unfold chkC at h
  split at h
  · rename_i x e b x' b' hc ha
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hb⟩, hx⟩, hφ⟩ := h
    exact ⟨_, choice_rel he hc ha (by show _ % b < b; exact Nat.mod_lt _ hb) hx hφ⟩
  · rename_i x x' b' hc ha
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hb⟩, hx⟩, hφ⟩ := h
    exact ⟨_, choice_rel he hc ha hb hx hφ⟩
  · cases h

/-- The read of `current`: it is `self` already. -/
theorem sim_self {c a : Sys n} {k : Fin n} {v : Nat} (he : rm.absS c = rm.projS a)
    (hp : (c.cpu k).pc = 7)
    (hcur : c.g "current" (c.cpu k).id = (c.cpu k).l "self") :
    rm.absS (step prog c k v) = rm.projS a := by
  have hc : step prog c k v = { c with cpu := upd c.cpu k { c.cpu k with pc := 8 } } := by
    step_simp hp prog_eq with [progL]
    rw [hcur, upd_eq_self]
  rw [hc, ← he]
  refine Sys.ext' rfl ?_ rfl
  funext i
  by_cases hik : i = k
  · subst hik
    simp only [RMap.absS, upd_same]
    refine Cpu.ext' ?_ rfl rfl
    show phi 8 = phi (c.cpu i).pc
    rw [hp]; decide
  · simp only [RMap.absS, upd_ne _ _ _ _ hik]

theorem prog_none {p : Nat} (h : 449 ≤ p) : prog[p]? = none := by
  apply List.getElem?_eq_none; rw [prog_length]; exact h

/-- Every step of the program is a step of the loop's program at the
mapped pc, or none. -/
theorem sim {c a : Sys n} (k : Fin n) (v : Nat) (he : rm.absS c = rm.projS a)
    (hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self") :
    rm.absS (step prog c k v) = rm.projS a ∨
      ∃ v', rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole3.prog a k v') := by
  by_cases hlt : (c.cpu k).pc < 449
  · have hcl := classes _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq] at hcl
    rcases hcl with ((((hs | hm) | hch) | hp) | hp) | hp
    · exact Or.inl (sim_stutter he hs)
    · exact Or.inr ⟨v, sim_match he hm⟩
    · exact Or.inr (sim_choice he hch)
    · exact Or.inl (sim_self he hp (hcur hp))
    · right
      refine ⟨v, ctxinit_rel rm he (t := .var "t") (p0 := 393) (p0' := 193) ?_ ?_ (by decide)
        (by decide) ?_⟩
      · rw [hp, prog_eq]; rfl
      · rw [rel_pc rm he k, hp]; show Scheduler.Whole3.prog[28]? = _
        rw [Scheduler.Whole3.prog_eq]; rfl
      · rw [hp]; decide
    · right
      refine ⟨v, switch_rel rm he (sv := .var "cur") (ld := .var "next") ?_ ?_ (by decide)
        (by decide) ?_⟩
      · rw [hp, prog_eq]; rfl
      · rw [rel_pc rm he k, hp]; show Scheduler.Whole3.prog[192]? = _
        rw [Scheduler.Whole3.prog_eq]; rfl
      · rw [hp]; decide
  · left
    have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]; exact he

/-! ## What the loop gives the work -/

/-- The pcs of the work, and the loop's instruction after it. -/
def inWork (pc : Nat) : Prop := 7 ≤ pc ∧ pc ≤ 207

/-- What the work needs of the scheduler (arch/x86_64/hal/
fpu_loop.lean's `Sched`, of this program). -/
structure Sched (c : Sys n) : Prop where
  ids : ∀ k : Fin n, (c.cpu k).id = k.val
  me : ∀ k : Fin n, inWork (c.cpu k).pc → (c.cpu k).l "me" = k.val
  cur : ∀ k : Fin n, inWork (c.cpu k).pc → c.g "current" k.val = (c.cpu k).l "self"
  uniq : ∀ j k : Fin n, inWork (c.cpu j).pc → inWork (c.cpu k).pc →
    (c.cpu j).l "self" = (c.cpu k).l "self" → j = k
  kind : ∀ k : Fin n, inWork (c.cpu k).pc →
    (c.cpu k).l "self" = k.val + 1 ∨ Scheduler.Loop.isWorker ((c.cpu k).l "self")
  running : ∀ k : Fin n, inWork (c.cpu k).pc →
    c.g "state" ((c.cpu k).l "self") = Threads.RUNNING

theorem phi_work {p : Nat} (h : inWork p) : phi p = 7 := by
  unfold inWork at h; unfold phi
  split
  · omega
  · split
    · rfl
    · omega

theorem sched_of_rel (hn : n ≤ Scheduler.Loop.NCPU) {c a : Sys n}
    (he : rm.absS c = rm.projS a) (ha : Reach Scheduler.Whole3.prog (init n) a) : Sched c := by
  obtain ⟨b, hb, hE, -, Q, L, -, -, hSt, -, -⟩ := Scheduler.Whole3.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hid : ∀ k : Fin n, (c.cpu k).id = k.val := fun k => by
    rw [← rel_id rm he k, ← hE.id k]; exact hI.ids k
  have hpc : ∀ k : Fin n, inWork (c.cpu k).pc → (b.cpu k).pc = 7 := fun k hw => by
    rw [hE.pc k, rel_pc rm he k]
    show Scheduler.Whole3.phi (phi (c.cpu k).pc) = 7
    rw [phi_work hw]; rfl
  have hns : ∀ k : Fin n, inWork (c.cpu k).pc → ¬ Scheduler.Whole3.inScan (a.cpu k).pc :=
    fun k hw => by
      rw [rel_pc rm he k]
      show ¬ Scheduler.Whole3.inScan (phi (c.cpu k).pc)
      rw [phi_work hw]; unfold Scheduler.Whole3.inScan; omega
  have hself : ∀ k : Fin n, inWork (c.cpu k).pc →
      Scheduler.Loop.run (b.cpu k) = (c.cpu k).l "self" := fun k hw => by
    have h7 := hpc k hw
    unfold Scheduler.Loop.run
    split
    · omega
    · rw [hE.locOut k (hns k hw) (by decide)]
      exact rel_local rm he k (by decide)
  refine ⟨hid, fun k hw => ?_, fun k hw => ?_, fun j k hj hk hjk => ?_, fun k hw => ?_,
    fun k hw => ?_⟩
  · have h7 := hpc k hw
    have := (hI.cpu k).me (Or.inl ⟨by omega, by omega⟩)
    rw [hE.locOut k (hns k hw) (by decide), rel_local rm he k (by decide), hI.ids k] at this
    exact this
  · have h7 := hpc k hw
    have := (hI.cpu k).curRun (Or.inl ⟨by omega, by omega⟩)
    rw [hself k hw, hI.ids k, hE.word (by decide), rel_word rm he (by decide)] at this
    exact this
  · have h7j := hpc j hj
    have h7k := hpc k hk
    have hrun : Scheduler.Loop.run (b.cpu j) = Scheduler.Loop.run (b.cpu k) := by
      rw [hself j hj, hself k hk]; exact hjk
    rcases (hI.cpu j).runKind (by omega) with hi | hw
    · rw [hrun, hI.ids j] at hi
      exact (hI.idleHome k j hi).symm
    · exact hI.ownU j k _ hw (Or.inl rfl) (Or.inl hrun.symm)
  · have h7 := hpc k hw
    have := (hI.cpu k).runKind (by omega)
    rwa [hself k hw, hI.ids k] at this
  · have h7 := hpc k hw
    have := Scheduler.Whole3.state_of_abs hSt ((hI.cpu k).runState (by omega)) (by decide)
    rwa [hself k hw, rel_word rm he (by decide)] at this

theorem rel_init (n : Nat) : rm.absS (init n) = rm.projS (init n) := by
  refine Sys.ext' rfl ?_ ?_
  · funext i; rfl
  · funext t; rfl

/-- **The scheduler under the making and the end.** Every state the
program reaches projects to a state scheduler/whole3.lean's program
reaches: the same scheduler words, contexts and locals, each CPU at
the loop's instruction its pc maps to. The work is no step of that
program; the five choices the work makes for the loop are choices
the loop's program could make. So every theorem of the loop's
program holds here. -/
theorem rel_reach (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    ∃ a, Reach Scheduler.Whole3.prog (init n) a ∧ rm.absS c = rm.projS a := by
  refine sim_reach (Rel := fun c a => rm.absS c = rm.projS a) (rel_init n) ?_ h
  intro c a k v _ ha he
  have hS := sched_of_rel hn he ha
  have hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self" := fun hp => by
    rw [hS.ids k]; exact hS.cur k (by unfold inWork; omega)
  rcases sim k v he hcur with e | ⟨v', e⟩
  · exact ⟨a, ha, e⟩
  · exact ⟨_, Reach.next k v' ha, e⟩

/-- What the loop gives the work, of every state the program reaches. -/
theorem sched (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    Sched c := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  exact sched_of_rel hn he ha

/-- info: 'Threads.Life2.rel_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rel_reach

end Threads.Life2
