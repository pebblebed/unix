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

`prog` is scheduler/whole2.lean's program with `work` (pcs 7 to 167)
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

## What is proved of it since, and what is owed

The invariants of the words this program adds, with the scheduler's
facts through `rel_reach`: the lifetime theorem with no discipline
assumed (threads/life2_thm.lean: `recycle_published`,
`recycle_unlisted`, `zombie_states`, `wake_not_zombie`); the cache's
lock (threads/life2_cache.lean) and its chain (the token's,
life2_thm.lean's `cache_ok`); the token (threads/life2_tok.lean,
with `enr` its enrolled half); arch/x86_64/hal/fpu_life.lean,
fpu_loop.lean's `FInv` with the first act, the reset and the fork (a
new thread's state after its first act is its maker's at the fork).
Owed: x86-TSO. threads/life2_sim.py checks them on executions (the
arrival's compare-and-swap never fails and is never of an exited
thread; a record is reset only when exited, published BLOCKED, owned
by no CPU, no arrival's target and off both lists; the cache holds
only such records once each; the floating-point clauses), and four
wrong programs fail there.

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
def LEN : Nat := 161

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
    .br .tt 400,   -- 6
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
    .br (.eq (.var "role") (.lit 3)) 124,   -- 111
    .choose "wx" (.lit 8),   -- 112
    .assign "wx" (.add (.var "wx") (.lit 5)),   -- 113
    .cas "wo" (Ref.at "enr" (.var "wx")) (.lit 1) (.lit 0),   -- 114
    .br (.eq (.var "wo") (.lit 1)) 123,   -- 115
    .load "ws" (Ref.at "state" (.var "wx")),   -- 116
    .br (.eq (.var "ws") (.sym "THREAD_BLOCKED" 0)) 121,   -- 117
    .assign "tg" (.var "wx"),   -- 118
    .assign "hv" (.lit 1),   -- 119
    .jmp 122,   -- 120
    .store (Ref.at "enr" (.var "wx")) (.lit 1),   -- 121
    .jmp 123,   -- 122
    .jmp 124,   -- 123
    .br (.and (.eq (.var "role") (.lit 4)) (.ne (.var "self") (.add .cpu (.lit 1)))) 130,   -- 124
    .choose "v" (.lit 4),   -- 125
    .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 126
    .store (Ref.at "area" (.var "self")) (.var "v"),   -- 127
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 128
    .jmp 130,   -- 129
    .br (.and (.eq (.var "role") (.lit 5)) (.ne (.var "self") (.add .cpu (.lit 1)))) 150,   -- 130
    .label "cli",   -- 131
    .load "o" (Ref.at "owner" .cpu),   -- 132
    .load "f" (Ref.at "fcpu" (.var "self")),   -- 133
    .br (.and (.eq (.var "o") (.var "self")) (.eq (.var "f") (.add .cpu (.lit 1)))) 138,   -- 134
    .label "this CPU's registers are the thread's",   -- 135
    .load "a" (Ref.at "area" (.var "self")),   -- 136
    .jmp 142,   -- 137
    .store (Ref.at "owner" .cpu) (.var "self"),   -- 138
    .load "a" (Ref.at "area" (.var "self")),   -- 139
    .store (Ref.at "reg" (.var "me")) (.var "a"),   -- 140
    .store (Ref.at "fcpu" (.var "self")) (.add .cpu (.lit 1)),   -- 141
    .label "leave",   -- 142
    .choose "v" (.lit 4),   -- 143
    .store (Ref.at "reg" (.var "me")) (.var "v"),   -- 144
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 145
    .label "enter",   -- 146
    .load "r" (Ref.at "reg" (.var "me")),   -- 147
    .store (Ref.at "area" (.var "self")) (.var "r"),   -- 148
    .jmp 150,   -- 149
    .br (.and (.eq (.var "role") (.lit 6)) (.ne (.var "self") (.add .cpu (.lit 1)))) 165,   -- 150
    .prim "intr_disable",   -- 151
    .load "xt" (Ref.at "current" .cpu),   -- 152
    .store (Ref.at "dead" (.var "xt")) (.lit 1),   -- 153
    .load "xold" (Ref.scalar "zombies"),   -- 154
    .store (Ref.at "reap_next" (.var "xt")) (.var "xold"),   -- 155
    .cas "xseen" (Ref.scalar "zombies") (.var "xold") (.var "xt"),   -- 156
    .br (.ne (.var "xseen") (.var "xold")) 162,   -- 157
    .assign "xold" (.var "xseen"),   -- 158
    .store (Ref.at "reap_next" (.var "xt")) (.var "xold"),   -- 159
    .cas "xseen" (Ref.scalar "zombies") (.var "xold") (.var "xt"),   -- 160
    .jmp 157,   -- 161
    .assign "xop" (.lit 1),   -- 162
    .assign "xsq" (.lit 0),   -- 163
    .jmp 168,   -- 164
    .br (.and (.eq (.var "xop") (.lit 1)) (.ne (.var "self") (.add .cpu (.lit 1)))) 168,   -- 165
    .store (Ref.at "enr" (.var "self")) (.lit 1),   -- 166
    .jmp 168,   -- 167
    .assign "op" (.mod (.var "xop") (.lit 2)),   -- 168
    .assign "st" (.lit 1),   -- 169
    .br (.eq (.var "op") (.lit 1)) 178,   -- 170
    .load "idl" (Ref.at "idle" .cpu),   -- 171
    .br (.eq (.var "self") (.var "idl")) 174,   -- 172
    .jmp 177,   -- 173
    .assign "st" (.lit 2),   -- 174
    .assign "sq" (.mod (.var "xsq") (.lit 3)),   -- 175
    .store (Ref.at "blk" .cpu) (.var "sq"),   -- 176
    .jmp 178,   -- 177
    .assign "me" .cpu,   -- 178
    .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 179
    .load "cur" (Ref.at "current" (.var "me")),   -- 180
    .load "idl" (Ref.at "idle" (.var "me")),   -- 181
    .assign "more" (.mod (.var "hv") (.lit 2)),   -- 182
    .br (.eq (.var "more") (.lit 1)) 231,   -- 183
    .assign "t" (.mod (.sub (.var "tg") (.lit 5)) (.lit 8)),   -- 184
    .assign "t" (.add (.var "t") (.lit 5)),   -- 185
    .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 186
    .br (.eq (.var "old") (.lit 0)) 229,   -- 187
    .assign "fresh" (.lit 1),   -- 188
    .ctxinit (.var "t") 344,   -- 189
    .assign "fresh" (.lit 0),   -- 190
    .choose "kind" (.lit 2),   -- 191
    .br (.eq (.var "kind") (.lit 0)) 224,   -- 192
    .assign "et" (.var "t"),   -- 193
    .choose "ep" (.lit 4),   -- 194
    .choose "pin" (.lit 2),   -- 195
    .br (.eq (.var "pin") (.lit 1)) 199,   -- 196
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 197
    .jmp 200,   -- 198
    .assign "eq" .cpu,   -- 199
    .prim "preempt_disable",   -- 200
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 201
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 202
    .br (.ne (.var "es") (.var "ek")) 207,   -- 203
    .prim "pause",   -- 204
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 205
    .jmp 203,   -- 206
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 207
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 208
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 209
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 214,   -- 210
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 211
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 212
    .jmp 217,   -- 213
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 214
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 215
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 216
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 217
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 218
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 219
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 220
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 221
    .prim "preempt_enable",   -- 222
    .jmp 228,   -- 223
    .choose "d" (.lit 4),   -- 224
    .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 225
    .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 226
    .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 227
    .jmp 229,   -- 228
    .assign "more" (.lit 0),   -- 229
    .jmp 183,   -- 230
    .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 231
    .br (.ne (.var "wc") (.sym "THREAD_NONE" 0)) 269,   -- 232
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 233
    .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 237,   -- 234
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 235
    .jmp 234,   -- 236
    .assign "et" (.var "wc"),   -- 237
    .choose "ep" (.lit 4),   -- 238
    .choose "pin" (.lit 2),   -- 239
    .br (.eq (.var "pin") (.lit 1)) 243,   -- 240
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 241
    .jmp 244,   -- 242
    .assign "eq" .cpu,   -- 243
    .prim "preempt_disable",   -- 244
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 245
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 246
    .br (.ne (.var "es") (.var "ek")) 251,   -- 247
    .prim "pause",   -- 248
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 249
    .jmp 247,   -- 250
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 251
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 252
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 253
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 258,   -- 254
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 255
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 256
    .jmp 261,   -- 257
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 258
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 259
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 260
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 261
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 262
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 263
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 264
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 265
    .prim "preempt_enable",   -- 266
    .assign "wc" (.var "wn"),   -- 267
    .jmp 232,   -- 268
    .choose "nc" (.lit 5),   -- 269
    .assign "lim" (.lit 2),   -- 270
    .br (.eq (.var "cur") (.var "idl")) 274,   -- 271
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 272
    .jmp 274,   -- 273
    .assign "next" (.sym "THREAD_NONE" 0),   -- 274
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 275
    .assign "off" (.lit 1),   -- 276
    .assign "rnd" (.lit 0),   -- 277
    .br (.lt (.var "rnd") (.var "lim")) 319,   -- 278
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 312,   -- 279
    .prim "preempt_disable",   -- 280
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 281
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 282
    .br (.ne (.var "ps") (.var "pk")) 287,   -- 283
    .prim "pause",   -- 284
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 285
    .jmp 283,   -- 286
    .assign "pp" (.lit 0),   -- 287
    .assign "next" (.sym "THREAD_NONE" 0),   -- 288
    .br (.lt (.var "pp") (.lit 4)) 298,   -- 289
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 290
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 291
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 296,   -- 292
    .assign "lvl" (.var "pp"),   -- 293
    .assign "pp" (.lit 4),   -- 294
    .jmp 297,   -- 295
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 296
    .jmp 289,   -- 297
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 306,   -- 298
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 299
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 300
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 304,   -- 301
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 302
    .jmp 304,   -- 303
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 304
    .jmp 306,   -- 305
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 309,   -- 306
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 307
    .jmp 309,   -- 308
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 309
    .prim "preempt_enable",   -- 310
    .jmp 312,   -- 311
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 312
    .br (.eq (.var "rnd") (.lit 1)) 316,   -- 313
    .assign "q" (.var "me"),   -- 314
    .jmp 318,   -- 315
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 316
    .assign "off" (.add (.var "off") (.lit 1)),   -- 317
    .jmp 278,   -- 318
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 336,   -- 319
    .assign "keep" (.lit 0),   -- 320
    .br (.eq (.var "cur") (.var "idl")) 324,   -- 321
    .assign "keep" (.lit 1),   -- 322
    .jmp 324,   -- 323
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 327,   -- 324
    .assign "keep" (.lit 1),   -- 325
    .jmp 327,   -- 326
    .br (.eq (.var "keep") (.lit 1)) 333,   -- 327
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 328
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 329
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 330
    .assign "dosw" (.lit 0),   -- 331
    .jmp 335,   -- 332
    .assign "next" (.var "idl"),   -- 333
    .assign "dosw" (.lit 1),   -- 334
    .jmp 337,   -- 335
    .assign "dosw" (.lit 1),   -- 336
    .br (.eq (.var "dosw") (.lit 1)) 399,   -- 337
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 338
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 339
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 340
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 341
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 342
    .switch (.var "cur") (.var "next"),   -- 343
    .br (.eq (.var "fresh") (.lit 1)) 348,   -- 344
    .assign "self" (.var "t"),   -- 345
    .assign "fresh" (.lit 0),   -- 346
    .jmp 348,   -- 347
    .assign "me" .cpu,   -- 348
    .load "p" (Ref.at "prev" (.var "me")),   -- 349
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 350
    .load "n" (Ref.at "next" (.var "me")),   -- 351
    .load "idl" (Ref.at "idle" (.var "me")),   -- 352
    .br (.eq (.var "p") (.var "idl")) 356,   -- 353
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 354
    .jmp 397,   -- 355
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 389,   -- 356
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 357
    .assign "et" (.var "p"),   -- 358
    .choose "ep" (.lit 4),   -- 359
    .choose "pin" (.lit 2),   -- 360
    .br (.eq (.var "pin") (.lit 1)) 364,   -- 361
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 362
    .jmp 365,   -- 363
    .assign "eq" .cpu,   -- 364
    .prim "preempt_disable",   -- 365
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 366
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 367
    .br (.ne (.var "es") (.var "ek")) 372,   -- 368
    .prim "pause",   -- 369
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 370
    .jmp 368,   -- 371
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 372
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 373
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 374
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 379,   -- 375
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 376
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 377
    .jmp 382,   -- 378
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 379
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 380
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 381
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 382
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 383
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 384
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 385
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 386
    .prim "preempt_enable",   -- 387
    .jmp 397,   -- 388
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 389
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 390
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 391
    .load "lk" (Ref.at "blk" (.var "me")),   -- 392
    .br (.ne (.var "lk") (.lit 0)) 397,   -- 393
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 394
    .prim "sq_serve",   -- 395
    .jmp 397,   -- 396
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 397
    .jmp 399,   -- 398
    .jmp 6   -- 399
  ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 400 := by decide +kernel

set_option maxRecDepth 2000

/-! ## The map onto the loop's program -/

/-- The pc map: the work stands before the first instruction of the
loop's body; the rest is scheduler/whole2.lean's instruction, `LEN`
on. -/
def phi (p : Nat) : Nat := if p ≤ 7 then p else if p ≤ 168 then 7 else p - 161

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
theorem classes : ∀ p, p < 400 →
    (chkS p || chkM p || chkC p || p == 7 || p == 189 || p == 343) = true := by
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

theorem prog_none {p : Nat} (h : 400 ≤ p) : prog[p]? = none := by
  apply List.getElem?_eq_none; rw [prog_length]; exact h

/-- Every step of the program is a step of the loop's program at the
mapped pc, or none. -/
theorem sim {c a : Sys n} (k : Fin n) (v : Nat) (he : rm.absS c = rm.projS a)
    (hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self") :
    rm.absS (step prog c k v) = rm.projS a ∨
      ∃ v', rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole2.prog a k v') := by
  by_cases hlt : (c.cpu k).pc < 400
  · have hcl := classes _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq] at hcl
    rcases hcl with ((((hs | hm) | hch) | hp) | hp) | hp
    · exact Or.inl (sim_stutter he hs)
    · exact Or.inr ⟨v, sim_match he hm⟩
    · exact Or.inr (sim_choice he hch)
    · exact Or.inl (sim_self he hp (hcur hp))
    · right
      refine ⟨v, ctxinit_rel rm he (t := .var "t") (p0 := 344) (p0' := 183) ?_ ?_ (by decide)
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
def inWork (pc : Nat) : Prop := 7 ≤ pc ∧ pc ≤ 168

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
