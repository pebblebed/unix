-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import scheduler.whole2
import threads.thread_life
import threads.thread_alloc
import arch.x86_64.hal.fpu_loop
import model.Tactics
import model.Sim
import scheduler.loop_tso2

/-!
# threads/life2.lean

A thread's making and its end in the scheduler's real program: the
first module of the composition PLAN.md's "In flight" has on row S4.
threads/thread_life.lean proves the lifetime theorem of scheduler/
loop.lean's abstract program with an exit and the reaper's pass
beside it, assuming a discipline of the wakers (`Allowed`) and with
no creation; threads/thread_alloc.lean proves the thread cache of a
program of its own; arch/x86_64/hal/fpu_loop.lean has the
floating-point code in scheduler/whole2.lean's program with neither
a making nor an end. This module is the one program with all of it,
and the first of its theorems: it simulates whole2.lean's.

## The program

`prog` is scheduler/whole2.lean's program with `work` (pcs 7 to 166)
at the head of the loop's body, and five of that program's choices
made by the work (`swap`). In the work a thread, or a CPU's idle
thread where it says so:

* reads `current` (7), and forgets the last call's target (8, 9);
* 12 to 19, `firstAct`: if it is new, copies its start block's image
  into its own area, as user_thread_start does;
* then one of:
  - `reap`, threads/thread_life.lean's `thread_reap()`, its call of
    thread_free with a body: `unitReset` (the record's area and mark
    zeroed, the ghosts with them) and threads/thread_alloc.lean's
    push onto the cache under its lock;
  - `create`, thread_create's bookkeeping: threads/
    thread_alloc.lean's `thread_alloc()` (a pop, or `unitNew`), the
    start block with the maker's saved image, and the record named
    as the target (`tg`) of the arrival this call of `schedule`
    makes: the first enqueue;
  - `wake`, a waker standing for every queue's: it takes by
    compare-and-swap a thread that is enrolled (`enr`) and published
    BLOCKED and names it as the target;
  - hal/fpu_loop.lean's work: a write of its own area, or a return
    to ring 3 and the entry's save (not an idle thread);
  - `exitPre`, thread_life.lean's `thread_exit()` up to its call of
    `schedule` (not an idle thread): the ghost mark, the push onto
    the zombie list; the call is the loop's own, entered as a block
    with no sleep-queue lock, where thread_life.lean inlined a second
    copy of `schedule`;
* and, if it is about to block and is not exiting, enrols itself.

The five choices. scheduler/whole2.lean's body chooses to yield or to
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
scheduler/whole2.lean's program reaches (model/Sim.lean; `rm` keeps
that program's words and every local but the work's own). Each
instruction of the work is no step of it (`classes`: none writes a
word or a local of the loop's); each of the loop's is its own; each
of the five assignments is the loop's choice of the value assigned
(`choice_rel`: the value is below the choice's bound, by a `mod` in
the text); the read of `current` is no step because the loop's
invariant says it is `self` already. So scheduler/whole2_thm.lean's
theorems and scheduler/loop.lean's invariant hold beneath this
program, and `Sched` reads off what the work needs of them.

## What is owed

The invariants of the words this program adds, each proved of its
own program today and to be proved of this one, with the scheduler's
facts through `rel_reach`: the lifetime theorem (thread_life_thm.lean's
`recycle_published`, `recycle_unlisted`, `zombie_states`,
`wake_not_zombie`) with no discipline assumed; the cache's hands
(thread_alloc_step.lean); the token (thread_wakers.lean's `W`, with
`enr` the token's enrolled half); hal/fpu_loop.lean's `FInv` with two
more windows (the first act, the reset), and the fork (a new
thread's state after its first act is its maker's at the fork); then
x86-TSO. threads/life2_sim.py checks every one of them on executions
(the arrival's compare-and-swap never fails and is never of an exited
thread; a record is reset only when exited, published BLOCKED, owned
by no CPU, no arrival's target and off both lists; the cache holds
only such records once each; the floating-point clauses), and three
wrong programs fail there.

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

/-- The cache's record in hand is `ct` here: scheduler/whole2.lean's
`t` is the arrival's. -/
def renC : String → String
  | "t" => "ct" | x => x

/-- The cache's lock under names of its own (whole2.lean's `lk_next`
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
statements. -/
def alloc : Stmt := Stmt.recall cacheBodies (Stmt.ren renC renCW Threads.Alloc.alloc)
def free : Stmt := Stmt.recall cacheBodies (Stmt.ren renC renCW Threads.Alloc.free)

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

/-- A waker, standing for every queue's: it takes a thread that is
enrolled and published BLOCKED, by compare-and-swap, and names it as
the arrival's target. -/
def wake : Stmt := seqs
  [ .choose "wx" (.lit Scheduler.Loop.NWORK),
    .assign "wx" (.add (.var "wx") (.lit (Scheduler.Loop.NCPU + 1))),
    .load "ws" (stateOf (.var "wx")),
    .ite (.eq (.var "ws") cBLOCKED) (seqs
      [ .cas "wo" (enrOf (.var "wx")) (.lit 1) (.lit 0),
        .ite (.eq (.var "wo") (.lit 1))
          (seqs [ .assign "tg" (.var "wx"), .assign "hv" (.lit 1) ]) .skip ]) .skip ]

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
def LEN : Nat := 160

/-- Where scheduler/whole2.lean's pc `t` is in this program. -/
def shift (t : Nat) : Nat := if 7 ≤ t then t + LEN else t

/-- An instruction with its targets moved. -/
def retarget : Instr → Instr
  | .br c t => .br c (shift t)
  | .jmp t => .jmp (shift t)
  | .ctxinit t pc => .ctxinit t (shift pc)
  | i => i

/-- scheduler/whole2.lean's instruction at its pc `p`, as this program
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
whole2.lean's program with `work` at the head of the loop's body. -/
def prog : List Instr :=
  (Scheduler.Whole2.progL.take 7).map retarget ++ workL ++
  (List.range 232).map fun j => swap (j + 7) (Scheduler.Whole2.progL.getD (j + 7) .fence)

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
    .br .tt 399,   -- 6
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
    .br (.eq (.var "role") (.lit 1)) 68,   -- 21
    .xchg "rb" (Ref.scalar "reap_busy") (.lit 1),   -- 22
    .assign "rmore" (.lit 1),   -- 23
    .br (.ne (.var "rb") (.lit 0)) 27,   -- 24
    .jmp 67,   -- 25
    .jmp 27,   -- 26
    .load "rz" (Ref.scalar "reaping"),   -- 27
    .br (.eq (.var "rz") (.sym "THREAD_NONE" 0)) 32,   -- 28
    .xchg "rz" (Ref.scalar "zombies") (.sym "THREAD_NONE" 0),   -- 29
    .store (Ref.scalar "reaping") (.var "rz"),   -- 30
    .jmp 32,   -- 31
    .assign "rgo" (.lit 1),   -- 32
    .br (.and (.eq (.var "rgo") (.lit 1)) (.ne (.var "rz") (.sym "THREAD_NONE" 0))) 62,   -- 33
    .load "rseen" (Ref.at "state" (.var "rz")),   -- 34
    .br (.eq (.var "rseen") (.sym "THREAD_BLOCKED" 0)) 60,   -- 35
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
    .fetchAdd "_" (Ref.scalar "reaped") (.lit 1),   -- 57
    .assign "rz" (.var "rn"),   -- 58
    .jmp 61,   -- 59
    .assign "rgo" (.lit 0),   -- 60
    .jmp 33,   -- 61
    .assign "rmore" (.lit 0),   -- 62
    .br (.ne (.var "rz") (.sym "THREAD_NONE" 0)) 66,   -- 63
    .assign "rmore" (.lit 1),   -- 64
    .jmp 66,   -- 65
    .store (Ref.scalar "reap_busy") (.lit 0),   -- 66
    .jmp 68,   -- 67
    .br (.eq (.var "role") (.lit 2)) 111,   -- 68
    .prim "preempt_disable",   -- 69
    .fetchAdd "tk" (Ref.scalar "tc_next") (.lit 1),   -- 70
    .load "sv" (Ref.scalar "tc_owner"),   -- 71
    .br (.ne (.var "sv") (.var "tk")) 76,   -- 72
    .prim "pause",   -- 73
    .load "sv" (Ref.scalar "tc_owner"),   -- 74
    .jmp 72,   -- 75
    .load "ct" (Ref.scalar "chead"),   -- 76
    .br (.ne (.var "ct") (.sym "THREAD_NONE" 0)) 84,   -- 77
    .load "h" (Ref.at "reap_next" (.var "ct")),   -- 78
    .store (Ref.scalar "chead") (.var "h"),   -- 79
    .store (Ref.at "reap_next" (.var "ct")) (.sym "THREAD_NONE" 0),   -- 80
    .load "nf" (Ref.scalar "cfree"),   -- 81
    .store (Ref.scalar "cfree") (.sub (.var "nf") (.lit 1)),   -- 82
    .jmp 84,   -- 83
    .fetchAdd "_" (Ref.scalar "tc_owner") (.lit 1),   -- 84
    .prim "preempt_enable",   -- 85
    .br (.eq (.var "ct") (.sym "THREAD_NONE" 0)) 98,   -- 86
    .choose "mb" (.lit 2),   -- 87
    .br (.ne (.var "mb") (.lit 0)) 97,   -- 88
    .label "refill",   -- 89
    .choose "u" (.lit 8),   -- 90
    .assign "u" (.add (.var "u") (.lit 5)),   -- 91
    .cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1),   -- 92
    .br (.eq (.var "ub") (.lit 0)) 96,   -- 93
    .assign "ct" (.var "u"),   -- 94
    .jmp 96,   -- 95
    .jmp 97,   -- 96
    .jmp 98,   -- 97
    .br (.eq (.var "ct") (.sym "THREAD_NONE" 0)) 101,   -- 98
    .prim "thread_cache_empty",   -- 99
    .jmp 101,   -- 100
    .br (.ne (.var "ct") (.sym "THREAD_NONE" 0)) 110,   -- 101
    .load "im" (Ref.at "area" (.var "self")),   -- 102
    .store (Ref.at "sblk" (.var "ct")) (.var "im"),   -- 103
    .load "gv" (Ref.at "val" (.var "self")),   -- 104
    .store (Ref.at "want" (.var "ct")) (.var "gv"),   -- 105
    .store (Ref.at "start" (.var "ct")) (.lit 1),   -- 106
    .assign "tg" (.var "ct"),   -- 107
    .assign "hv" (.lit 1),   -- 108
    .jmp 110,   -- 109
    .jmp 111,   -- 110
    .br (.eq (.var "role") (.lit 3)) 123,   -- 111
    .choose "wx" (.lit 8),   -- 112
    .assign "wx" (.add (.var "wx") (.lit 5)),   -- 113
    .load "ws" (Ref.at "state" (.var "wx")),   -- 114
    .br (.eq (.var "ws") (.sym "THREAD_BLOCKED" 0)) 122,   -- 115
    .cas "wo" (Ref.at "enr" (.var "wx")) (.lit 1) (.lit 0),   -- 116
    .br (.eq (.var "wo") (.lit 1)) 121,   -- 117
    .assign "tg" (.var "wx"),   -- 118
    .assign "hv" (.lit 1),   -- 119
    .jmp 121,   -- 120
    .jmp 122,   -- 121
    .jmp 123,   -- 122
    .br (.and (.eq (.var "role") (.lit 4)) (.ne (.var "self") (.add .cpu (.lit 1)))) 129,   -- 123
    .choose "v" (.lit 4),   -- 124
    .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 125
    .store (Ref.at "area" (.var "self")) (.var "v"),   -- 126
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 127
    .jmp 129,   -- 128
    .br (.and (.eq (.var "role") (.lit 5)) (.ne (.var "self") (.add .cpu (.lit 1)))) 149,   -- 129
    .label "cli",   -- 130
    .load "o" (Ref.at "owner" .cpu),   -- 131
    .load "f" (Ref.at "fcpu" (.var "self")),   -- 132
    .br (.and (.eq (.var "o") (.var "self")) (.eq (.var "f") (.add .cpu (.lit 1)))) 137,   -- 133
    .label "this CPU's registers are the thread's",   -- 134
    .load "a" (Ref.at "area" (.var "self")),   -- 135
    .jmp 141,   -- 136
    .store (Ref.at "owner" .cpu) (.var "self"),   -- 137
    .load "a" (Ref.at "area" (.var "self")),   -- 138
    .store (Ref.at "reg" (.var "me")) (.var "a"),   -- 139
    .store (Ref.at "fcpu" (.var "self")) (.add .cpu (.lit 1)),   -- 140
    .label "leave",   -- 141
    .choose "v" (.lit 4),   -- 142
    .store (Ref.at "reg" (.var "me")) (.var "v"),   -- 143
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 144
    .label "enter",   -- 145
    .load "r" (Ref.at "reg" (.var "me")),   -- 146
    .store (Ref.at "area" (.var "self")) (.var "r"),   -- 147
    .jmp 149,   -- 148
    .br (.and (.eq (.var "role") (.lit 6)) (.ne (.var "self") (.add .cpu (.lit 1)))) 164,   -- 149
    .prim "intr_disable",   -- 150
    .load "xt" (Ref.at "current" .cpu),   -- 151
    .store (Ref.at "dead" (.var "xt")) (.lit 1),   -- 152
    .load "xold" (Ref.scalar "zombies"),   -- 153
    .store (Ref.at "reap_next" (.var "xt")) (.var "xold"),   -- 154
    .cas "xseen" (Ref.scalar "zombies") (.var "xold") (.var "xt"),   -- 155
    .br (.ne (.var "xseen") (.var "xold")) 161,   -- 156
    .assign "xold" (.var "xseen"),   -- 157
    .store (Ref.at "reap_next" (.var "xt")) (.var "xold"),   -- 158
    .cas "xseen" (Ref.scalar "zombies") (.var "xold") (.var "xt"),   -- 159
    .jmp 156,   -- 160
    .assign "xop" (.lit 1),   -- 161
    .assign "xsq" (.lit 0),   -- 162
    .jmp 167,   -- 163
    .br (.and (.eq (.var "xop") (.lit 1)) (.ne (.var "self") (.add .cpu (.lit 1)))) 167,   -- 164
    .store (Ref.at "enr" (.var "self")) (.lit 1),   -- 165
    .jmp 167,   -- 166
    .assign "op" (.mod (.var "xop") (.lit 2)),   -- 167
    .assign "st" (.lit 1),   -- 168
    .br (.eq (.var "op") (.lit 1)) 177,   -- 169
    .load "idl" (Ref.at "idle" .cpu),   -- 170
    .br (.eq (.var "self") (.var "idl")) 173,   -- 171
    .jmp 176,   -- 172
    .assign "st" (.lit 2),   -- 173
    .assign "sq" (.mod (.var "xsq") (.lit 3)),   -- 174
    .store (Ref.at "blk" .cpu) (.var "sq"),   -- 175
    .jmp 177,   -- 176
    .assign "me" .cpu,   -- 177
    .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 178
    .load "cur" (Ref.at "current" (.var "me")),   -- 179
    .load "idl" (Ref.at "idle" (.var "me")),   -- 180
    .assign "more" (.mod (.var "hv") (.lit 2)),   -- 181
    .br (.eq (.var "more") (.lit 1)) 230,   -- 182
    .assign "t" (.mod (.sub (.var "tg") (.lit 5)) (.lit 8)),   -- 183
    .assign "t" (.add (.var "t") (.lit 5)),   -- 184
    .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 185
    .br (.eq (.var "old") (.lit 0)) 228,   -- 186
    .assign "fresh" (.lit 1),   -- 187
    .ctxinit (.var "t") 343,   -- 188
    .assign "fresh" (.lit 0),   -- 189
    .choose "kind" (.lit 2),   -- 190
    .br (.eq (.var "kind") (.lit 0)) 223,   -- 191
    .assign "et" (.var "t"),   -- 192
    .choose "ep" (.lit 4),   -- 193
    .choose "pin" (.lit 2),   -- 194
    .br (.eq (.var "pin") (.lit 1)) 198,   -- 195
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 196
    .jmp 199,   -- 197
    .assign "eq" .cpu,   -- 198
    .prim "preempt_disable",   -- 199
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 200
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 201
    .br (.ne (.var "es") (.var "ek")) 206,   -- 202
    .prim "pause",   -- 203
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 204
    .jmp 202,   -- 205
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 206
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 207
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 208
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 213,   -- 209
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 210
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 211
    .jmp 216,   -- 212
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 213
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 214
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 215
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 216
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 217
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 218
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 219
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 220
    .prim "preempt_enable",   -- 221
    .jmp 227,   -- 222
    .choose "d" (.lit 4),   -- 223
    .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 224
    .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 225
    .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 226
    .jmp 228,   -- 227
    .assign "more" (.lit 0),   -- 228
    .jmp 182,   -- 229
    .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 230
    .br (.ne (.var "wc") (.sym "THREAD_NONE" 0)) 268,   -- 231
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 232
    .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 236,   -- 233
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 234
    .jmp 233,   -- 235
    .assign "et" (.var "wc"),   -- 236
    .choose "ep" (.lit 4),   -- 237
    .choose "pin" (.lit 2),   -- 238
    .br (.eq (.var "pin") (.lit 1)) 242,   -- 239
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 240
    .jmp 243,   -- 241
    .assign "eq" .cpu,   -- 242
    .prim "preempt_disable",   -- 243
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 244
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 245
    .br (.ne (.var "es") (.var "ek")) 250,   -- 246
    .prim "pause",   -- 247
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 248
    .jmp 246,   -- 249
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 250
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 251
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 252
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 257,   -- 253
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 254
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 255
    .jmp 260,   -- 256
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 257
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 258
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 259
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 260
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 261
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 262
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 263
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 264
    .prim "preempt_enable",   -- 265
    .assign "wc" (.var "wn"),   -- 266
    .jmp 231,   -- 267
    .choose "nc" (.lit 5),   -- 268
    .assign "lim" (.lit 2),   -- 269
    .br (.eq (.var "cur") (.var "idl")) 273,   -- 270
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 271
    .jmp 273,   -- 272
    .assign "next" (.sym "THREAD_NONE" 0),   -- 273
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 274
    .assign "off" (.lit 1),   -- 275
    .assign "rnd" (.lit 0),   -- 276
    .br (.lt (.var "rnd") (.var "lim")) 318,   -- 277
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 311,   -- 278
    .prim "preempt_disable",   -- 279
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 280
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 281
    .br (.ne (.var "ps") (.var "pk")) 286,   -- 282
    .prim "pause",   -- 283
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 284
    .jmp 282,   -- 285
    .assign "pp" (.lit 0),   -- 286
    .assign "next" (.sym "THREAD_NONE" 0),   -- 287
    .br (.lt (.var "pp") (.lit 4)) 297,   -- 288
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 289
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 290
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 295,   -- 291
    .assign "lvl" (.var "pp"),   -- 292
    .assign "pp" (.lit 4),   -- 293
    .jmp 296,   -- 294
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 295
    .jmp 288,   -- 296
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 305,   -- 297
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 298
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 299
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 303,   -- 300
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 301
    .jmp 303,   -- 302
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 303
    .jmp 305,   -- 304
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 308,   -- 305
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 306
    .jmp 308,   -- 307
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 308
    .prim "preempt_enable",   -- 309
    .jmp 311,   -- 310
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 311
    .br (.eq (.var "rnd") (.lit 1)) 315,   -- 312
    .assign "q" (.var "me"),   -- 313
    .jmp 317,   -- 314
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 315
    .assign "off" (.add (.var "off") (.lit 1)),   -- 316
    .jmp 277,   -- 317
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 335,   -- 318
    .assign "keep" (.lit 0),   -- 319
    .br (.eq (.var "cur") (.var "idl")) 323,   -- 320
    .assign "keep" (.lit 1),   -- 321
    .jmp 323,   -- 322
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 326,   -- 323
    .assign "keep" (.lit 1),   -- 324
    .jmp 326,   -- 325
    .br (.eq (.var "keep") (.lit 1)) 332,   -- 326
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 327
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 328
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 329
    .assign "dosw" (.lit 0),   -- 330
    .jmp 334,   -- 331
    .assign "next" (.var "idl"),   -- 332
    .assign "dosw" (.lit 1),   -- 333
    .jmp 336,   -- 334
    .assign "dosw" (.lit 1),   -- 335
    .br (.eq (.var "dosw") (.lit 1)) 398,   -- 336
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 337
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 338
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 339
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 340
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 341
    .switch (.var "cur") (.var "next"),   -- 342
    .br (.eq (.var "fresh") (.lit 1)) 347,   -- 343
    .assign "self" (.var "t"),   -- 344
    .assign "fresh" (.lit 0),   -- 345
    .jmp 347,   -- 346
    .assign "me" .cpu,   -- 347
    .load "p" (Ref.at "prev" (.var "me")),   -- 348
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 349
    .load "n" (Ref.at "next" (.var "me")),   -- 350
    .load "idl" (Ref.at "idle" (.var "me")),   -- 351
    .br (.eq (.var "p") (.var "idl")) 355,   -- 352
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 353
    .jmp 396,   -- 354
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 388,   -- 355
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 356
    .assign "et" (.var "p"),   -- 357
    .choose "ep" (.lit 4),   -- 358
    .choose "pin" (.lit 2),   -- 359
    .br (.eq (.var "pin") (.lit 1)) 363,   -- 360
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 361
    .jmp 364,   -- 362
    .assign "eq" .cpu,   -- 363
    .prim "preempt_disable",   -- 364
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 365
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 366
    .br (.ne (.var "es") (.var "ek")) 371,   -- 367
    .prim "pause",   -- 368
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 369
    .jmp 367,   -- 370
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 371
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 372
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 373
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 378,   -- 374
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 375
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 376
    .jmp 381,   -- 377
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 378
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 379
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 380
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 381
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 382
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 383
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 384
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 385
    .prim "preempt_enable",   -- 386
    .jmp 396,   -- 387
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 388
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 389
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 390
    .load "lk" (Ref.at "blk" (.var "me")),   -- 391
    .br (.ne (.var "lk") (.lit 0)) 396,   -- 392
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 393
    .prim "sq_serve",   -- 394
    .jmp 396,   -- 395
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 396
    .jmp 398,   -- 397
    .jmp 6   -- 398
  ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 399 := by decide +kernel

set_option maxRecDepth 2000

/-! ## The map onto the loop's program -/

/-- The pc map: the work stands before the first instruction of the
loop's body; the rest is scheduler/whole2.lean's instruction, `LEN`
on. -/
def phi (p : Nat) : Nat := if p ≤ 7 then p else if p ≤ 167 then 7 else p - 160

/-- The words of scheduler/whole2.lean's program. -/
def loopW : List String :=
  ["blk", "current", "idle", "lk_next", "lk_owner", "need_resched", "next", "pcount", "prev",
   "prevst", "qhead", "qlv", "qnext", "qof", "qprev", "qtail", "slice", "state", "whead", "wnext"]

/-- The work's own locals (and the discarded `_`). -/
def workLoc : List String :=
  ["_", "tg", "hv", "xop", "xsq", "sb", "im", "role", "rb", "rmore", "rz", "rgo", "rseen", "rn",
   "ct", "h", "nf", "tk", "sv", "u", "ub", "mb", "gv", "wx", "ws", "wo", "fk", "v", "o", "f",
   "a", "r", "xt", "xold", "xseen"]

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
  | some ins => matchOK rm Scheduler.Whole2.progL p ins
  | none => false

/-- A pc where the loop's program chooses and this one assigns a
value below the choice's bound. -/
def chkC (p : Nat) : Bool :=
  match progL[p]?, Scheduler.Whole2.progL[phi p]? with
  | some (.assign x (.mod _ (.lit b))), some (.choose x' (.lit b')) =>
      x == x' && b == b' && decide (0 < b) && rm.keepL x && (phi (p + 1) == phi p + 1)
  | some (.assign x (.lit 0)), some (.choose x' (.lit b')) =>
      x == x' && decide (0 < b') && rm.keepL x && (phi (p + 1) == phi p + 1)
  | _, _ => false

set_option maxRecDepth 100000 in
/-- Every pc stutters, matches or assigns for a choice, but the read
of `current`, the prepared context and the switch. -/
theorem classes : ∀ p, p < 399 →
    (chkS p || chkM p || chkC p || p == 7 || p == 188 || p == 342) = true := by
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
    rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole2.prog a k v) := by
  unfold chkM at h
  rw [prog_eq, Scheduler.Whole2.prog_eq]
  cases hins : progL[(c.cpu k).pc]? with
  | none => rw [hins] at h; cases h
  | some ins =>
    rw [hins] at h
    obtain ⟨insA, hA, hk⟩ := matchOK_abs h
    have hA' : Scheduler.Whole2.progL[(a.cpu k).pc]? = some insA := by
      rw [rel_pc rm he k]; exact hA
    exact match_rel rm he hins h hA' hk

/-- An assignment of `val`, below the bound, where the loop's program
chooses: the loop's step that chooses `val`. -/
theorem choice_rel {c a : Sys n} {k : Fin n} {v : Nat} {x : String} {e : Expr} {b : Nat}
    (he : rm.absS c = rm.projS a)
    (hc : progL[(c.cpu k).pc]? = some (.assign x e))
    (ha : Scheduler.Whole2.progL[phi (c.cpu k).pc]? = some (.choose x (.lit b)))
    (hlt : e.eval (c.cpu k) < b) (hx : rm.keepL x = true)
    (hφ : phi ((c.cpu k).pc + 1) = phi (c.cpu k).pc + 1) :
    rm.absS (step prog c k v) =
      rm.projS (step Scheduler.Whole2.prog a k (e.eval (c.cpu k))) := by
  have hA : Scheduler.Whole2.progL[(a.cpu k).pc]? = some (.choose x (.lit b)) := by
    rw [rel_pc rm he k]; exact ha
  rw [prog_eq, Scheduler.Whole2.prog_eq]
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
    ∃ v', rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole2.prog a k v') := by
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

theorem prog_none {p : Nat} (h : 399 ≤ p) : prog[p]? = none := by
  apply List.getElem?_eq_none; rw [prog_length]; exact h

/-- Every step of the program is a step of the loop's program at the
mapped pc, or none. -/
theorem sim {c a : Sys n} (k : Fin n) (v : Nat) (he : rm.absS c = rm.projS a)
    (hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self") :
    rm.absS (step prog c k v) = rm.projS a ∨
      ∃ v', rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole2.prog a k v') := by
  by_cases hlt : (c.cpu k).pc < 399
  · have hcl := classes _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq] at hcl
    rcases hcl with ((((hs | hm) | hch) | hp) | hp) | hp
    · exact Or.inl (sim_stutter he hs)
    · exact Or.inr ⟨v, sim_match he hm⟩
    · exact Or.inr (sim_choice he hch)
    · exact Or.inl (sim_self he hp (hcur hp))
    · right
      refine ⟨v, ctxinit_rel rm he (t := .var "t") (p0 := 343) (p0' := 183) ?_ ?_ (by decide)
        (by decide) ?_⟩
      · rw [hp, prog_eq]; rfl
      · rw [rel_pc rm he k, hp]; show Scheduler.Whole2.prog[28]? = _
        rw [Scheduler.Whole2.prog_eq]; rfl
      · rw [hp]; decide
    · right
      refine ⟨v, switch_rel rm he (sv := .var "cur") (ld := .var "next") ?_ ?_ (by decide)
        (by decide) ?_⟩
      · rw [hp, prog_eq]; rfl
      · rw [rel_pc rm he k, hp]; show Scheduler.Whole2.prog[182]? = _
        rw [Scheduler.Whole2.prog_eq]; rfl
      · rw [hp]; decide
  · left
    have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]; exact he

/-! ## What the loop gives the work -/

/-- The pcs of the work, and the loop's instruction after it. -/
def inWork (pc : Nat) : Prop := 7 ≤ pc ∧ pc ≤ 167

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
    (he : rm.absS c = rm.projS a) (ha : Reach Scheduler.Whole2.prog (init n) a) : Sched c := by
  obtain ⟨b, hb, hE, -, Q, L, -, -, hSt, -, -⟩ := Scheduler.Whole2.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hid : ∀ k : Fin n, (c.cpu k).id = k.val := fun k => by
    rw [← rel_id rm he k, ← hE.id k]; exact hI.ids k
  have hpc : ∀ k : Fin n, inWork (c.cpu k).pc → (b.cpu k).pc = 7 := fun k hw => by
    rw [hE.pc k, rel_pc rm he k]
    show Scheduler.Whole2.phi (phi (c.cpu k).pc) = 7
    rw [phi_work hw]; rfl
  have hns : ∀ k : Fin n, inWork (c.cpu k).pc → ¬ Scheduler.Whole2.inScan (a.cpu k).pc :=
    fun k hw => by
      rw [rel_pc rm he k]
      show ¬ Scheduler.Whole2.inScan (phi (c.cpu k).pc)
      rw [phi_work hw]; unfold Scheduler.Whole2.inScan; omega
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
    have := Scheduler.Whole2.state_of_abs hSt ((hI.cpu k).runState (by omega)) (by decide)
    rwa [hself k hw, rel_word rm he (by decide)] at this

theorem rel_init (n : Nat) : rm.absS (init n) = rm.projS (init n) := by
  refine Sys.ext' rfl ?_ ?_
  · funext i; rfl
  · funext t; rfl

/-- **The scheduler under the making and the end.** Every state the
program reaches projects to a state scheduler/whole2.lean's program
reaches: the same scheduler words, contexts and locals, each CPU at
the loop's instruction its pc maps to. The work is no step of that
program; the five choices the work makes for the loop are choices
the loop's program could make. So every theorem of the loop's
program holds here. -/
theorem rel_reach (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    ∃ a, Reach Scheduler.Whole2.prog (init n) a ∧ rm.absS c = rm.projS a := by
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
