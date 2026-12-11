-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import model.Sim
import scheduler.loop_tso3
import arch.x86_64.hal.fpu_lazy

/-!
# arch/x86_64/hal/fpu_loop.lean

The FPU switch composed with the loop's switch: hal/fpu.c's functions
in the scheduler's own program, scheduler/whole3.lean's loop with the
real run queue, wake list and drain, in place of the stand-in
scheduler hal/fpu_entry.lean and hal/fpu_lazy.lean ran them under
(an idle that claims any parked thread, its words written by
exchanges). PLAN.md, item 12, and row S4 of the plan board.

Since 2026-11-12 hal/fpu.c is hal/fpu_defer.lean's program, this
one with no save at the entry from ring 3 and a forced save before
the loop's switch; hal/fpu_defer.lean is built as this module is.
This module stays as proved: the scheme with the save at every
entry, in the loop. Where the text below says hal/fpu.c has these
statements, read that it had them until then.

## The program

`prog` is scheduler/whole3.lean's test with `work` at the head of the
loop's body: what a thread does to its floating-point state between
two calls of `schedule`. Every CPU and every thread's context runs
it. The statements of `work` are the ones hal/fpu_gen.lean prints as
hal/fpu.c, the same terms (pcs from `prog_eq`):

* 7: `thread_self()`, the read of the CPU's `current` (threads/
  thread_prims.h; masked in the C, one load here) into `self`, the
  local the loop keeps as a ghost and every statement below names
  the thread by. An idle thread does nothing more (8, 9).
* 12 to 15: `FpuLazy.exec`, the thread's write of its own area in the
  kernel (the body of fpu_area_init: the mark cleared, the image, and
  the ghost `val[self]`): exec's reset, the reset at a signal's
  delivery, rt_sigreturn's image (hal/fpu_image.c, copy_in_fpu), and
  a new thread's first act, user_thread_start's copy of its start
  block into its own area (scheduler/sched.c). The image is any value.
* 18 to 29: the return to ring 3: `FpuLazy.load`, the body of
  fpu_user_return (the test of the owner and the mark at 19 to 21,
  the skip at 22 to 24, the load at 25 to 28), then SYSRETQ or IRETQ
  (29).
* 30 to 33: ring 3 computes (`FpuEntry.user`: the registers at 31,
  the ghost at 32) and crosses back (33).
* 34, 35: `FpuEntry.save`, the body of fpu_user_entered.

Then the loop's body: a yield or a block through `schedule`, the
switch at 222, `sched_finish` from 223. So a thread is switched out
only in the kernel with its state saved, as the entry code has it
(the save is masked and first), and it is switched out by the real
scheduler: preempted or yielding onto a run queue, blocked and woken
through a wake list, picked or stolen by any CPU.

## What is proved

`rel_reach`: every state the program reaches projects to a state
scheduler/whole3.lean's program reaches (model/Sim.lean; `rm` drops
the five floating-point words and the work's six locals; a CPU in
the work is at the head of the loop's body). Every instruction of the
loop is that program's instruction, every instruction of the work is
no step of it. The read of `current` at 7 is no step because it
changes nothing, and that is the loop's invariant (`curRun`), read
through the simulation as it is being built. So the theorems of
scheduler/whole3_thm.lean and scheduler/loop.lean hold of this
program, and `Sched` is what the work needs of them: `me` is the
CPU, `current` is `self` (`current_is_self`: what hal/fpu_entry.lean
read and did not prove), a thread is on one CPU (`ownU`, `idleHome`),
and it is RUNNING.

`FInv` is the invariant of the five words, proved of this program
directly, not through the stand-in's: `CpuF`, what the registers, the
owner, the mark and the locals are at each pc of the work; `area`, a
thread's area is its state outside two windows; `V`, hal/
fpu_lazy.lean's clause (an owner and a mark that name each other mean
the registers are the area); and where saved contexts resume. Its
clauses name pcs of the work only, so the loop's 249 instructions keep
it by one argument (`gen_tbl`, `step_gen`: none writes one of the five
words or steps into the work's interior; the switch and the prepared
context resume after the switch); the work's instructions are argued
one by one (`step_work`), each store with `Sched.uniq` for the other
CPUs' clauses.

The theorems, with the thread named by the CPU's control block:

* `user_registers_loop`: a CPU in ring 3 has in its registers the
  state of the thread its `current` names, on whichever CPU the loop
  resumed it and whether the return loaded or skipped.
* `area_is_state_loop`, `off_cpu_saved`: a thread's area is its
  state wherever it is; in particular of every thread that is not
  RUNNING, which is what the CPU that resumes it will load.
* `skip_sound_loop`: where the return loads nothing the registers
  are the thread's state already.
* `val_step_loop`: a step changes `val[t]` only if it is the ghost of
  ring 3's write (32) or of the kernel's write of the running
  thread's own area (15), by the CPU whose `current` is `t`. No step
  of the scheduler or of another CPU changes it.

That is hal/fpu.lean's specification (`user_registers`, `val_step`)
with the real scheduler: each thread's register file is changed only
by its own ring-3 instructions and by its own write of its area in
the kernel, across preemption, a block and its wake, and migration.

Under x86-TSO the same theorems are hal/fpu_loop_tso.lean's.

hal/fpu_loop_sim.py runs the program on executions and checks
`Sched` and `FInv` after every step; three wrong programs (the
writer does not clear the mark, the entry does not save, the skip is
decided by the mark alone) each break `user_registers_loop` there.

## What is not here

* Fork's parent and a thread's end. In this program a thread's
  making is its own write of its area (as in the C: the parent writes
  a start block, the child copies it into its own area), with any
  image: that the image is the parent's state at the fork is hal/
  fpu_entry.lean's `spawn`, under the stand-in. The loop has no
  thread that ends (in scheduler/loop.lean a creation and a wake are
  one arrival); the end, and thread_free's zeroing of a dead thread's
  record, are the stand-in's `reap` and threads/thread_life.lean's
  program, not composed with this one.
* The harness is still read: that the entry and return code calls
  the four functions where `work` has them, masked where the model
  takes no switch (hal/fpu_entry.lean, "What is read"). What is no
  longer read is the scheduler and `self`.
* `sched_requeue` and the loop's other owed pieces are as
  scheduler/whole3.lean says.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.FpuLoop
open Model
open Arch.FpuEntry (regOf areaOf valOf VALS)
open Arch.FpuLazy (ownerOf fcpuOf)

/-! ## The program -/

/-- `thread_self()` (threads/thread_prims.h): the CPU's `current`,
read with interrupts masked, so one load on one CPU. -/
def threadSelf : Stmt :=
  .call "self = thread_self()" (.load "self" (Scheduler.Loop.curOf .cpu))

/-- What a thread does between two calls of `schedule`, as far as its
floating-point state goes. An idle thread does nothing. Any other, in
the kernel with its state in its area, may write an image into its
own area (`FpuLazy.exec`: fpu_area_init at exec and at a signal's
delivery, rt_sigreturn's image, and a new thread's first act,
user_thread_start's copy of its start block), and may return to ring
3 (`FpuLazy.load`, the body of fpu_user_return, then SYSRETQ or
IRETQ), compute there, cross back and save (`FpuEntry.user`, then
`FpuEntry.save`, the body of fpu_user_entered). -/
def work : Stmt :=
  .seq threadSelf
       (.ite (.eq (.var "self") (.add .cpu (.lit 1))) .skip
         (.seq (.choose "fk" (.lit 3))
         (.seq (.ite (.eq (.var "fk") (.lit 1)) FpuLazy.exec .skip)
               (.ite (.eq (.var "fk") (.lit 2))
                 (.seq (.label "cli")
                 (.seq FpuLazy.load
                 (.seq FpuEntry.user FpuEntry.save)))
                 .skip))))

/-- The number of instructions of `work`. -/
def LEN : Nat := 30

/-- ENTRY: the pc after the switch (scheduler/whole3.lean's, `LEN`
on). -/
def ENTRY : Nat := Scheduler.Whole3.ENTRY + LEN

/-- What every CPU and every thread's context runs: scheduler/
whole3.lean's test with `work` at the head of the loop's body. -/
def test : Stmt :=
  .seq Scheduler.Loop.initCpu
    (.«while» .tt
      (.seq work
        (Scheduler.Whole.Stmt.recall Scheduler.Whole3.bodies (Scheduler.Loop.body ENTRY))))
def prog : List Instr := compile test 0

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
    .br .tt 279,   -- 6
    .load "self" (Ref.at "current" .cpu),   -- 7
    .br (.eq (.var "self") (.add .cpu (.lit 1))) 10,   -- 8
    .jmp 37,   -- 9
    .choose "fk" (.lit 3),   -- 10
    .br (.eq (.var "fk") (.lit 1)) 17,   -- 11
    .choose "v" (.lit 4),   -- 12
    .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 13
    .store (Ref.at "area" (.var "self")) (.var "v"),   -- 14
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 15
    .jmp 17,   -- 16
    .br (.eq (.var "fk") (.lit 2)) 37,   -- 17
    .label "cli",   -- 18
    .load "o" (Ref.at "owner" .cpu),   -- 19
    .load "f" (Ref.at "fcpu" (.var "self")),   -- 20
    .br (.and (.eq (.var "o") (.var "self")) (.eq (.var "f") (.add .cpu (.lit 1)))) 25,   -- 21
    .label "this CPU's registers are the thread's",   -- 22
    .load "a" (Ref.at "area" (.var "self")),   -- 23
    .jmp 29,   -- 24
    .store (Ref.at "owner" .cpu) (.var "self"),   -- 25
    .load "a" (Ref.at "area" (.var "self")),   -- 26
    .store (Ref.at "reg" (.var "me")) (.var "a"),   -- 27
    .store (Ref.at "fcpu" (.var "self")) (.add .cpu (.lit 1)),   -- 28
    .label "leave",   -- 29
    .choose "v" (.lit 4),   -- 30
    .store (Ref.at "reg" (.var "me")) (.var "v"),   -- 31
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 32
    .label "enter",   -- 33
    .load "r" (Ref.at "reg" (.var "me")),   -- 34
    .store (Ref.at "area" (.var "self")) (.var "r"),   -- 35
    .jmp 37,   -- 36
    .choose "op" (.lit 2),   -- 37
    .assign "st" (.lit 1),   -- 38
    .br (.eq (.var "op") (.lit 1)) 47,   -- 39
    .load "idl" (Ref.at "idle" .cpu),   -- 40
    .br (.eq (.var "self") (.var "idl")) 43,   -- 41
    .jmp 46,   -- 42
    .assign "st" (.lit 2),   -- 43
    .choose "sq" (.lit 3),   -- 44
    .store (Ref.at "blk" .cpu) (.var "sq"),   -- 45
    .jmp 47,   -- 46
    .assign "me" .cpu,   -- 47
    .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 48
    .load "cur" (Ref.at "current" (.var "me")),   -- 49
    .load "idl" (Ref.at "idle" (.var "me")),   -- 50
    .choose "more" (.lit 2),   -- 51
    .br (.eq (.var "more") (.lit 1)) 100,   -- 52
    .choose "t" (.lit 8),   -- 53
    .assign "t" (.add (.var "t") (.lit 5)),   -- 54
    .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 55
    .br (.eq (.var "old") (.lit 0)) 98,   -- 56
    .assign "fresh" (.lit 1),   -- 57
    .ctxinit (.var "t") 223,   -- 58
    .assign "fresh" (.lit 0),   -- 59
    .choose "kind" (.lit 2),   -- 60
    .br (.eq (.var "kind") (.lit 0)) 93,   -- 61
    .assign "et" (.var "t"),   -- 62
    .choose "ep" (.lit 4),   -- 63
    .choose "pin" (.lit 2),   -- 64
    .br (.eq (.var "pin") (.lit 1)) 68,   -- 65
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 66
    .jmp 69,   -- 67
    .assign "eq" .cpu,   -- 68
    .prim "preempt_disable",   -- 69
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 70
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 71
    .br (.ne (.var "es") (.var "ek")) 76,   -- 72
    .prim "pause",   -- 73
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 74
    .jmp 72,   -- 75
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 76
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 77
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 78
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 83,   -- 79
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 80
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 81
    .jmp 86,   -- 82
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 83
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 84
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 85
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 86
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 87
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 88
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 89
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 90
    .prim "preempt_enable",   -- 91
    .jmp 97,   -- 92
    .choose "d" (.lit 4),   -- 93
    .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 94
    .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 95
    .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 96
    .jmp 98,   -- 97
    .choose "more" (.lit 2),   -- 98
    .jmp 52,   -- 99
    .xchg "wr" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.sym "THREAD_NONE" 0),   -- 100
    .br (.eq (.var "wr") (.sym "THREAD_NONE" 0)) 104,   -- 101
    .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 102
    .jmp 105,   -- 103
    .assign "wc" (.var "wr"),   -- 104
    .assign "wi" (.lit 0),   -- 105
    .br (.and (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.lt (.var "wi") (.sym "DRAIN_BATCH" 2))) 144,   -- 106
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 107
    .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 111,   -- 108
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 109
    .jmp 108,   -- 110
    .assign "et" (.var "wc"),   -- 111
    .choose "ep" (.lit 4),   -- 112
    .choose "pin" (.lit 2),   -- 113
    .br (.eq (.var "pin") (.lit 1)) 117,   -- 114
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 115
    .jmp 118,   -- 116
    .assign "eq" .cpu,   -- 117
    .prim "preempt_disable",   -- 118
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 119
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 120
    .br (.ne (.var "es") (.var "ek")) 125,   -- 121
    .prim "pause",   -- 122
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 123
    .jmp 121,   -- 124
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 125
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 126
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 127
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 132,   -- 128
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 129
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 130
    .jmp 135,   -- 131
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 132
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 133
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 134
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 135
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 136
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 137
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 138
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 139
    .prim "preempt_enable",   -- 140
    .assign "wc" (.var "wn"),   -- 141
    .assign "wi" (.add (.var "wi") (.lit 1)),   -- 142
    .jmp 106,   -- 143
    .xchg "_" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.var "wc"),   -- 144
    .br (.or (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.ne (.var "wr") (.sym "THREAD_NONE" 0))) 148,   -- 145
    .prim "wakelist_rearm",   -- 146
    .jmp 148,   -- 147
    .choose "nc" (.lit 5),   -- 148
    .assign "lim" (.lit 2),   -- 149
    .br (.eq (.var "cur") (.var "idl")) 153,   -- 150
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 151
    .jmp 153,   -- 152
    .assign "next" (.sym "THREAD_NONE" 0),   -- 153
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 154
    .assign "off" (.lit 1),   -- 155
    .assign "rnd" (.lit 0),   -- 156
    .br (.lt (.var "rnd") (.var "lim")) 198,   -- 157
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 191,   -- 158
    .prim "preempt_disable",   -- 159
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 160
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 161
    .br (.ne (.var "ps") (.var "pk")) 166,   -- 162
    .prim "pause",   -- 163
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 164
    .jmp 162,   -- 165
    .assign "pp" (.lit 0),   -- 166
    .choose "lw" (.lit 4),   -- 167
    .br (.and (.lt (.var "pp") (.lit 4)) (.lt (.var "pp") (.add (.var "lw") (.lit 1)))) 177,   -- 168
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 169
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 170
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 175,   -- 171
    .assign "lvl" (.var "pp"),   -- 172
    .assign "pp" (.lit 4),   -- 173
    .jmp 176,   -- 174
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 175
    .jmp 168,   -- 176
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 185,   -- 177
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 178
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 179
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 183,   -- 180
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 181
    .jmp 183,   -- 182
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 183
    .jmp 185,   -- 184
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 188,   -- 185
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 186
    .jmp 188,   -- 187
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 188
    .prim "preempt_enable",   -- 189
    .jmp 191,   -- 190
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 191
    .br (.eq (.var "rnd") (.lit 1)) 195,   -- 192
    .assign "q" (.var "me"),   -- 193
    .jmp 197,   -- 194
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 195
    .assign "off" (.add (.var "off") (.lit 1)),   -- 196
    .jmp 157,   -- 197
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 215,   -- 198
    .assign "keep" (.lit 0),   -- 199
    .br (.eq (.var "cur") (.var "idl")) 203,   -- 200
    .assign "keep" (.lit 1),   -- 201
    .jmp 203,   -- 202
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 206,   -- 203
    .assign "keep" (.lit 1),   -- 204
    .jmp 206,   -- 205
    .br (.eq (.var "keep") (.lit 1)) 212,   -- 206
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 207
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 208
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 209
    .assign "dosw" (.lit 0),   -- 210
    .jmp 214,   -- 211
    .assign "next" (.var "idl"),   -- 212
    .assign "dosw" (.lit 1),   -- 213
    .jmp 216,   -- 214
    .assign "dosw" (.lit 1),   -- 215
    .br (.eq (.var "dosw") (.lit 1)) 278,   -- 216
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 217
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 218
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 219
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 220
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 221
    .switch (.var "cur") (.var "next"),   -- 222
    .br (.eq (.var "fresh") (.lit 1)) 227,   -- 223
    .assign "self" (.var "t"),   -- 224
    .assign "fresh" (.lit 0),   -- 225
    .jmp 227,   -- 226
    .assign "me" .cpu,   -- 227
    .load "p" (Ref.at "prev" (.var "me")),   -- 228
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 229
    .load "n" (Ref.at "next" (.var "me")),   -- 230
    .load "idl" (Ref.at "idle" (.var "me")),   -- 231
    .br (.eq (.var "p") (.var "idl")) 235,   -- 232
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 233
    .jmp 276,   -- 234
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 268,   -- 235
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 236
    .assign "et" (.var "p"),   -- 237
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
    .jmp 276,   -- 267
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 268
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 269
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 270
    .load "lk" (Ref.at "blk" (.var "me")),   -- 271
    .br (.ne (.var "lk") (.lit 0)) 276,   -- 272
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 273
    .prim "sq_serve",   -- 274
    .jmp 276,   -- 275
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 276
    .jmp 278,   -- 277
    .jmp 6   -- 278
  ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 279 := by decide

set_option maxRecDepth 2000

/-! ## The map onto the loop's program -/

/-- The pc map: the work stands before the first instruction of the
loop's body; the rest is scheduler/whole3.lean's instruction, `LEN`
on. -/
def phi (p : Nat) : Nat := if p ≤ 7 then p else if p ≤ 37 then 7 else p - 30

/-- The words of the floating-point state. -/
def fpuW (w : String) : Bool :=
  w == "reg" || w == "area" || w == "val" || w == "owner" || w == "fcpu"

/-- What the loop's program has: every word but the floating-point
state's, every local but the work's own. -/
def rm : RMap where
  keepW := fun w => !fpuW w
  keepL := fun x => !(x == "fk" || x == "v" || x == "o" || x == "f" || x == "a" || x == "r")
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

set_option maxRecDepth 100000 in
/-- Every pc stutters or matches, but the read of `current`, the
prepared context and the switch. -/
theorem classes : ∀ p, p < 279 →
    (chkS p || chkM p || p == 7 || p == 58 || p == 222) = true := by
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

/-- The read of `current`: it is `self` already, so the step is none
of the loop's. -/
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

theorem prog_none {p : Nat} (h : 279 ≤ p) : prog[p]? = none := by
  apply List.getElem?_eq_none; rw [prog_length]; exact h

/-- Every step of the program is the loop's program's step at the
mapped pc, or none. -/
theorem sim {c a : Sys n} (k : Fin n) (v : Nat) (he : rm.absS c = rm.projS a)
    (hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self") :
    rm.absS (step prog c k v) = rm.projS a ∨
      rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole3.prog a k v) := by
  by_cases hlt : (c.cpu k).pc < 279
  · have hcl := classes _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq] at hcl
    rcases hcl with (((hs | hm) | hp) | hp) | hp
    · exact Or.inl (sim_stutter he hs)
    · exact Or.inr (sim_match he hm)
    · exact Or.inl (sim_self he hp (hcur hp))
    · right
      refine ctxinit_rel rm he (t := .var "t") (p0 := 223) (p0' := 193) ?_ ?_ (by decide)
        (by decide) ?_
      · rw [hp, prog_eq]; rfl
      · rw [rel_pc rm he k, hp]; show Scheduler.Whole3.prog[28]? = _
        rw [Scheduler.Whole3.prog_eq]; rfl
      · rw [hp]; decide
    · right
      refine switch_rel rm he (sv := .var "cur") (ld := .var "next") ?_ ?_ (by decide)
        (by decide) ?_
      · rw [hp, prog_eq]; rfl
      · rw [rel_pc rm he k, hp]; show Scheduler.Whole3.prog[192]? = _
        rw [Scheduler.Whole3.prog_eq]; rfl
      · rw [hp]; decide
  · left
    have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]; exact he

/-! ## What the loop gives the work

`Sched` is what the floating-point code needs of the scheduler, at the
pcs of the work: the CPU's index is `me`, the CPU's `current` is
`self`, and no other CPU in the work has the same `self`. Each is
scheduler/loop.lean's invariant (`me`, `curRun`, `ownU`, `idleHome`),
read through scheduler/whole3_r.lean's simulation and this module's. -/

/-- The pcs of the work, and the loop's instruction after it. -/
def inWork (pc : Nat) : Prop := 7 ≤ pc ∧ pc ≤ 37

structure Sched (c : Sys n) : Prop where
  ids : ∀ k : Fin n, (c.cpu k).id = k.val
  me : ∀ k : Fin n, inWork (c.cpu k).pc → (c.cpu k).l "me" = k.val
  /-- `ccb.current` is the running thread. -/
  cur : ∀ k : Fin n, inWork (c.cpu k).pc → c.g "current" k.val = (c.cpu k).l "self"
  /-- A thread runs on one CPU. -/
  uniq : ∀ j k : Fin n, inWork (c.cpu j).pc → inWork (c.cpu k).pc →
    (c.cpu j).l "self" = (c.cpu k).l "self" → j = k
  /-- It is the CPU's idle thread or a worker, and RUNNING. -/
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

/-- The facts, of a state related to one the loop's program reaches. -/
theorem sched_of_rel (hn : n ≤ Scheduler.Loop.NCPU) {c a : Sys n}
    (he : rm.absS c = rm.projS a) (ha : Reach Scheduler.Whole3.prog (init n) a) : Sched c := by
  obtain ⟨b, hb, hE, -, Q, L, -, -, hSt, -, -⟩ := Scheduler.Whole3.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hid : ∀ k : Fin n, (c.cpu k).id = k.val := fun k => by
    rw [← rel_id rm he k, ← hE.id k]; exact hI.ids k
  -- a CPU in the work is, in loop.lean's program, at the head of the body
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

/-- **The scheduler under the work.** Every state the program reaches
projects to a state scheduler/whole3.lean's program reaches: the same
scheduler words, contexts and locals, each CPU at the loop's
instruction its pc maps to, a CPU in the work at the head of the
loop's body. So every theorem of the loop's program holds here. -/
theorem rel_reach (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    ∃ a, Reach Scheduler.Whole3.prog (init n) a ∧ rm.absS c = rm.projS a := by
  refine sim_reach (Rel := fun c a => rm.absS c = rm.projS a) (rel_init n) ?_ h
  intro c a k v _ ha he
  have hS := sched_of_rel hn he ha
  have hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self" := fun hp => by
    rw [hS.ids k]; exact hS.cur k (by unfold inWork; omega)
  rcases sim k v he hcur with e | e
  · exact ⟨a, ha, e⟩
  · exact ⟨_, Reach.next k v ha, e⟩

/-- What the loop gives the work, of every state the program reaches. -/
theorem sched (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    Sched c := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  exact sched_of_rel hn he ha

/-! ## The invariant of the floating-point state

Of the program's own words, with no stand-in beneath: `reg[c]`, CPU
`c`'s registers; `area[t]`, thread `t`'s save area; `val[t]`, the
ghost of the registers `t` logically has; `owner[c]` and `fcpu[t]`,
hal/fpu_lazy.lean's owner and mark. Its clauses name pcs of the work
only, so every instruction of the loop keeps it by writing none of
the five words (`gen_tbl`). -/

/-- The pcs at which no clause speaks of the CPU. -/
def quiet (pc : Nat) : Prop := pc ≤ 13 ∨ (16 ≤ pc ∧ pc ≤ 19) ∨ pc = 25 ∨ 36 ≤ pc
/-- Where a thread's area is not its state: between the kernel's
write of the area and the ghost's, and from ring 3's first write of
the registers to the save. -/
def bdirty (pc : Nat) : Prop := pc = 15 ∨ (33 ≤ pc ∧ pc ≤ 35)
/-- Where a CPU's registers are not the area of the thread its owner
and that thread's mark name: inside the load, and from ring 3's write
to the save. -/
def vdirty (pc : Nat) : Prop := pc = 26 ∨ pc = 27 ∨ (32 ≤ pc ∧ pc ≤ 35)

/-- The per-CPU clauses. -/
structure CpuF (g : Store) (c : Cpu) : Prop where
  /-- Ring 3, from the return to the save: the registers are the
  thread's own. -/
  r3 : ((29 ≤ c.pc ∧ c.pc ≤ 31) ∨ (33 ≤ c.pc ∧ c.pc ≤ 35)) → g "reg" c.id = g "val" (c.l "self")
  r32 : c.pc = 32 → g "reg" c.id = c.l "v"
  r35 : c.pc = 35 → c.l "r" = g "reg" c.id
  /-- The owner and the mark name each other from the test's success
  or the load's end to the save. -/
  marked : ((22 ≤ c.pc ∧ c.pc ≤ 24) ∨ (29 ≤ c.pc ∧ c.pc ≤ 35)) →
    g "owner" c.id = c.l "self" ∧ g "fcpu" (c.l "self") = c.id + 1
  clr : (c.pc = 14 ∨ c.pc = 15) → g "fcpu" (c.l "self") = 0
  a15 : c.pc = 15 → g "area" (c.l "self") = c.l "v"
  oLoc : (c.pc = 20 ∨ c.pc = 21) → c.l "o" = g "owner" c.id
  fLoc : c.pc = 21 → c.l "f" = g "fcpu" (c.l "self")
  own : (26 ≤ c.pc ∧ c.pc ≤ 28) → g "owner" c.id = c.l "self"
  a27 : c.pc = 27 → c.l "a" = g "area" (c.l "self")
  r28 : c.pc = 28 → g "reg" c.id = g "area" (c.l "self")

structure FInv (s : Sys n) : Prop where
  cpu : ∀ k, CpuF s.g (s.cpu k)
  /-- A thread's area is its state, wherever its context is, outside
  the two windows. -/
  area : ∀ τ, s.g "area" τ = s.g "val" τ ∨
    ∃ k : Fin n, bdirty (s.cpu k).pc ∧ (s.cpu k).l "self" = τ
  /-- hal/fpu_lazy.lean's `V`: an owner and a mark that name each
  other mean the registers are the area. -/
  V : ∀ (k : Fin n) (τ : Nat), s.g "owner" k.val = τ → s.g "fcpu" τ = k.val + 1 →
    s.g "reg" k.val = s.g "area" τ ∨ (vdirty (s.cpu k).pc ∧ (s.cpu k).l "self" = τ)
  /-- A saved context resumes after the switch (or is the unused
  initial one). -/
  ctx : ∀ τ, (s.ctx τ).pc = 223 ∨ (s.ctx τ).pc = 0

theorem CpuF.congr {g g' : Store} {c : Cpu} (h : CpuF g c)
    (hr : g' "reg" c.id = g "reg" c.id) (ho : g' "owner" c.id = g "owner" c.id)
    (hs : (14 ≤ c.pc ∧ c.pc ≤ 35) → ∀ w, (w = "val" ∨ w = "area" ∨ w = "fcpu") →
      g' w (c.l "self") = g w (c.l "self")) : CpuF g' c where
  r3 := fun hp => by rw [hr, hs (by omega) "val" (Or.inl rfl)]; exact h.r3 hp
  r32 := fun hp => by rw [hr]; exact h.r32 hp
  r35 := fun hp => by rw [hr]; exact h.r35 hp
  marked := fun hp => by
    rw [ho, hs (by omega) "fcpu" (Or.inr (Or.inr rfl))]; exact h.marked hp
  clr := fun hp => by rw [hs (by omega) "fcpu" (Or.inr (Or.inr rfl))]; exact h.clr hp
  a15 := fun hp => by rw [hs (by omega) "area" (Or.inr (Or.inl rfl))]; exact h.a15 hp
  oLoc := fun hp => by rw [ho]; exact h.oLoc hp
  fLoc := fun hp => by rw [hs (by omega) "fcpu" (Or.inr (Or.inr rfl))]; exact h.fLoc hp
  own := fun hp => by rw [ho]; exact h.own hp
  a27 := fun hp => by rw [hs (by omega) "area" (Or.inr (Or.inl rfl))]; exact h.a27 hp
  r28 := fun hp => by rw [hr, hs (by omega) "area" (Or.inr (Or.inl rfl))]; exact h.r28 hp

theorem CpuF.quiet {g : Store} {c : Cpu} (hq : quiet c.pc) : CpuF g c := by
  unfold FpuLoop.quiet at hq
  constructor <;> (intro hh; omega)

/-- A step that writes none of the five words and neither starts nor
ends at a pc a clause names. -/
theorem FInv.quiet {s s' : Sys n} (hF : FInv s) (k : Fin n)
    (hg : ∀ w, fpuW w = true → ∀ i, s'.g w i = s.g w i)
    (ho : ∀ j, j ≠ k → s'.cpu j = s.cpu j)
    (hq : quiet (s.cpu k).pc) (hq' : quiet (s'.cpu k).pc)
    (hctx : ∀ τ, (s'.ctx τ).pc = 223 ∨ (s'.ctx τ).pc = 0) : FInv s' where
  cpu := fun j => by
    by_cases hjk : j = k
    · subst hjk; exact CpuF.quiet hq'
    · rw [ho j hjk]
      exact (hF.cpu j).congr (hg "reg" rfl _) (hg "owner" rfl _)
        (fun _ w hw => by rcases hw with rfl | rfl | rfl <;> exact hg _ rfl _)
  area := fun τ => by
    rw [hg "area" rfl, hg "val" rfl]
    rcases hF.area τ with h | ⟨j, hb, hs⟩
    · exact Or.inl h
    · have hjk : j ≠ k := fun e => by
        subst e; unfold bdirty at hb; unfold FpuLoop.quiet at hq; omega
      exact Or.inr ⟨j, by rw [ho j hjk]; exact ⟨hb, hs⟩⟩
  V := fun j τ h1 h2 => by
    rw [hg "owner" rfl] at h1; rw [hg "fcpu" rfl] at h2
    rw [hg "reg" rfl, hg "area" rfl]
    rcases hF.V j τ h1 h2 with h | ⟨hv, hs⟩
    · exact Or.inl h
    · have hjk : j ≠ k := fun e => by
        subst e; unfold vdirty at hv; unfold FpuLoop.quiet at hq; omega
      exact Or.inr (by rw [ho j hjk]; exact ⟨hv, hs⟩)
  ctx := hctx

/-- A step that changes CPU `k`'s pc and locals only. -/
theorem FInv.local {s : Sys n} (hF : FInv s) (k : Fin n) (c' : Cpu)
    (hk : CpuF s.g c')
    (hb : bdirty (s.cpu k).pc → bdirty c'.pc ∧ c'.l "self" = (s.cpu k).l "self")
    (hv : vdirty (s.cpu k).pc → vdirty c'.pc ∧ c'.l "self" = (s.cpu k).l "self") :
    FInv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } where
  cpu := fun j => by
    show CpuF s.g (upd s.cpu k c' j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ hjk]; exact hF.cpu j
  area := fun τ => by
    rcases hF.area τ with h | ⟨j, hbj, hs⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, ?_⟩
      show bdirty (upd s.cpu k c' j).pc ∧ (upd s.cpu k c' j).l "self" = τ
      by_cases hjk : j = k
      · subst hjk; rw [upd_same]; exact ⟨(hb hbj).1, (hb hbj).2.trans hs⟩
      · rw [upd_ne _ _ _ _ hjk]; exact ⟨hbj, hs⟩
  V := fun j τ h1 h2 => by
    rcases hF.V j τ h1 h2 with h | ⟨hvj, hs⟩
    · exact Or.inl h
    · refine Or.inr ?_
      show vdirty (upd s.cpu k c' j).pc ∧ (upd s.cpu k c' j).l "self" = τ
      by_cases hjk : j = k
      · subst hjk; rw [upd_same]; exact ⟨(hv hvj).1, (hv hvj).2.trans hs⟩
      · rw [upd_ne _ _ _ _ hjk]; exact ⟨hvj, hs⟩
  ctx := hF.ctx

/-- A store by CPU `k`, in the work, to its own registers or owner or
to its thread's area, mark or ghost: the other CPUs' clauses read
none of it (`Sched.uniq`); the two clauses over threads are the
caller's. -/
theorem FInv.store {s : Sys n} (hS : Sched s) (hF : FInv s) (k : Fin n) (c' : Cpu)
    (w : String) (i x : Nat) (hwk : inWork (s.cpu k).pc)
    (hw : ((w = "reg" ∨ w = "owner") ∧ i = k.val) ∨
          ((w = "area" ∨ w = "fcpu" ∨ w = "val") ∧ i = (s.cpu k).l "self"))
    (hk : CpuF (s.g.set w i x) c')
    (harea : ∀ τ, (s.g.set w i x) "area" τ = (s.g.set w i x) "val" τ ∨
      (bdirty c'.pc ∧ c'.l "self" = τ) ∨
      ∃ j : Fin n, j ≠ k ∧ bdirty (s.cpu j).pc ∧ (s.cpu j).l "self" = τ)
    (hV : ∀ (j : Fin n) (τ : Nat), (s.g.set w i x) "owner" j.val = τ →
      (s.g.set w i x) "fcpu" τ = j.val + 1 →
      (s.g.set w i x) "reg" j.val = (s.g.set w i x) "area" τ ∨
      (j = k ∧ vdirty c'.pc ∧ c'.l "self" = τ) ∨
      (j ≠ k ∧ vdirty (s.cpu j).pc ∧ (s.cpu j).l "self" = τ)) :
    FInv { g := s.g.set w i x, cpu := upd s.cpu k c', ctx := s.ctx } where
  cpu := fun j => by
    show CpuF (s.g.set w i x) (upd s.cpu k c' j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ hjk]
      have hid : (s.cpu j).id ≠ k.val := fun e => hjk (Fin.ext ((hS.ids j).symm.trans e))
      have hself : (14 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 35) →
          (s.cpu j).l "self" ≠ (s.cpu k).l "self" := fun hp e =>
        hjk (hS.uniq j k (by unfold inWork; omega) hwk e)
      refine (hF.cpu j).congr ?_ ?_ ?_
      · rcases hw with ⟨_, rfl⟩ | ⟨h, _⟩
        · simp [Store.set_def, hid]
        · rcases h with rfl | rfl | rfl <;> simp [Store.set_def]
      · rcases hw with ⟨_, rfl⟩ | ⟨h, _⟩
        · simp [Store.set_def, hid]
        · rcases h with rfl | rfl | rfl <;> simp [Store.set_def]
      · intro hp w' hw'
        rcases hw with ⟨h, _⟩ | ⟨_, rfl⟩
        · rcases h with rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;> simp [Store.set_def]
        · simp [Store.set_def, hself hp]
  area := fun τ => by
    rcases harea τ with h | ⟨hb, hs⟩ | ⟨j, hjk, hb, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, by
        show bdirty (upd s.cpu k c' k).pc ∧ (upd s.cpu k c' k).l "self" = τ
        rw [upd_same]; exact ⟨hb, hs⟩⟩
    · exact Or.inr ⟨j, by
        show bdirty (upd s.cpu k c' j).pc ∧ (upd s.cpu k c' j).l "self" = τ
        rw [upd_ne _ _ _ _ hjk]; exact ⟨hb, hs⟩⟩
  V := fun j τ h1 h2 => by
    rcases hV j τ h1 h2 with h | ⟨rfl, hv, hs⟩ | ⟨hjk, hv, hs⟩
    · exact Or.inl h
    · exact Or.inr (by
        show vdirty (upd s.cpu j c' j).pc ∧ (upd s.cpu j c' j).l "self" = τ
        rw [upd_same]; exact ⟨hv, hs⟩)
    · exact Or.inr (by
        show vdirty (upd s.cpu k c' j).pc ∧ (upd s.cpu k c' j).l "self" = τ
        rw [upd_ne _ _ _ _ hjk]; exact ⟨hv, hs⟩)
  ctx := hF.ctx

/-! ### What the invariant says of the running thread -/

/-- The area of a thread no other CPU can be dirtying. -/
theorem FInv.area_self {s : Sys n} (hS : Sched s) (hF : FInv s) (k : Fin n)
    (hwk : inWork (s.cpu k).pc) (hnb : ¬ bdirty (s.cpu k).pc) :
    s.g "area" ((s.cpu k).l "self") = s.g "val" ((s.cpu k).l "self") := by
  rcases hF.area ((s.cpu k).l "self") with h | ⟨j, hb, hs⟩
  · exact h
  · have : j = k := hS.uniq j k (by unfold bdirty at hb; unfold inWork; omega) hwk hs
    subst this; exact absurd hb hnb

/-- Another thread's area, with the witness of its window not `k`. -/
theorem FInv.area_other {s : Sys n} (hF : FInv s) (k : Fin n) {τ : Nat}
    (hne : τ ≠ (s.cpu k).l "self") :
    s.g "area" τ = s.g "val" τ ∨
      ∃ j : Fin n, j ≠ k ∧ bdirty (s.cpu j).pc ∧ (s.cpu j).l "self" = τ := by
  rcases hF.area τ with h | ⟨j, hb, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, fun e => hne (by subst e; exact hs.symm), hb, hs⟩

/-! ### The loop's instructions -/

/-- An instruction of the loop: it writes none of the five words, is
no context operation, and steps to no pc a clause names. -/
def genOK (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
    decide (p ≤ 13 ∨ (16 ≤ p ∧ p ≤ 19) ∨ p = 25 ∨ 36 ≤ p) &&
    (match ins.wref? with | some r => !fpuW r.name | none => true) &&
    (ins.nextPcs p).all (fun q => decide (q ≤ 13 ∨ (16 ≤ q ∧ q ≤ 19) ∨ q = 25 ∨ 36 ≤ q)) &&
    (match ins with | .switch .. => false | .ctxinit .. => false | _ => true)
  | none => false

set_option maxRecDepth 100000 in
/-- Every instruction is one of those, but the work's that a clause
names, the prepared context and the switch. -/
theorem gen_tbl : ∀ p, p < 279 →
    (genOK p || decide (p = 13 ∨ p = 14 ∨ p = 15 ∨ (19 ≤ p ∧ p ≤ 35)) || p == 58 || p == 222)
      = true := by
  decide +kernel

theorem step_gen {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (h : genOK (c.cpu k).pc = true) : FInv (step prog c k v) := by
  unfold genOK at h
  cases hins : progL[(c.cpu k).pc]? with
  | none => rw [hins] at h; cases h
  | some ins =>
    rw [hins] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hq, hw⟩, hnx⟩, hnc⟩ := h
    replace hq : quiet (c.cpu k).pc := by simpa [FpuLoop.quiet] using hq
    have hins' : prog[(c.cpu k).pc]? = some ins := by rw [prog_eq]; exact hins
    have hs : ∀ a b, ins ≠ Instr.switch a b := by
      intro a b e; subst e; simp at hnc
    have hci : ∀ t p, ins ≠ Instr.ctxinit t p := by
      intro t p e; subst e; simp at hnc
    refine hF.quiet k ?_ ?_ hq ?_ ?_
    · intro w hfw i
      refine step_g_frame prog c k v hins' (fun r hr => ?_)
      rw [hr] at hw
      rintro ⟨e, -⟩
      subst e
      simp [hfw] at hw
    · intro j hjk; exact step_cpu_ne (prog := prog) c k j v hjk
    · have h1 := step_pc_mem (prog := prog) c k v hins' hs
      have h2 := List.all_eq_true.1 hnx _ h1
      simpa [FpuLoop.quiet] using h2
    · intro τ
      rw [step_exec prog c k v hins' hs hci]; exact hF.ctx τ

/-- The switch: the saved context resumes after it, and the resumed
one does. -/
theorem step_sw {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (hp : (c.cpu k).pc = 222) : FInv (step prog c k v) := by
  have hins : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp, prog_eq]; rfl
  have hctx : ∀ τ, (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩ τ).pc = 223 ∨
      (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩ τ).pc = 0 := by
    intro τ
    by_cases e : τ = (c.cpu k).l "cur"
    · subst e; rw [upd_same]; left; show (c.cpu k).pc + 1 = 223; omega
    · rw [upd_ne _ _ _ _ e]; exact hF.ctx τ
  rw [Model.Switch.step_switch c k v hins]
  refine hF.quiet k (fun _ _ _ => rfl) (fun j hjk => upd_ne _ _ _ _ hjk)
    (by unfold FpuLoop.quiet; omega) ?_ hctx
  show FpuLoop.quiet (upd c.cpu k (Model.Switch.swTo c.ctx (c.cpu k) (.var "cur") (.var "next")) k).pc
  rw [upd_same]
  show FpuLoop.quiet (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩
    ((c.cpu k).l "next")).pc
  unfold FpuLoop.quiet
  rcases hctx ((c.cpu k).l "next") with h | h <;> omega

/-- The prepared context begins after the switch. -/
theorem step_ci {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (hp : (c.cpu k).pc = 58) : FInv (step prog c k v) := by
  have hins : prog[(c.cpu k).pc]? = some (.ctxinit (.var "t") 223) := by
    rw [hp, prog_eq]; rfl
  rw [Model.Switch.step_ctxinit c k v hins]
  refine hF.quiet k (fun _ _ _ => rfl) (fun j hjk => upd_ne _ _ _ _ hjk)
    (by unfold FpuLoop.quiet; omega) ?_ ?_
  · show FpuLoop.quiet (upd c.cpu k { c.cpu k with pc := (c.cpu k).pc + 1 } k).pc
    rw [upd_same]; unfold FpuLoop.quiet; show _ ≤ 13 ∨ _; simp only []; omega
  · intro τ
    show (upd c.ctx ((c.cpu k).l "t") ⟨223, (c.cpu k).l⟩ τ).pc = 223 ∨
      (upd c.ctx ((c.cpu k).l "t") ⟨223, (c.cpu k).l⟩ τ).pc = 0
    by_cases e : τ = (c.cpu k).l "t"
    · subst e; rw [upd_same]; exact Or.inl rfl
    · rw [upd_ne _ _ _ _ e]; exact hF.ctx τ

/-! ### The work's instructions -/

theorem FInv.area3 {s : Sys n} (hF : FInv s) (k : Fin n) (τ : Nat) :
    s.g "area" τ = s.g "val" τ ∨ (bdirty (s.cpu k).pc ∧ (s.cpu k).l "self" = τ) ∨
      ∃ j : Fin n, j ≠ k ∧ bdirty (s.cpu j).pc ∧ (s.cpu j).l "self" = τ := by
  rcases hF.area τ with h | ⟨j, hb, hs⟩
  · exact Or.inl h
  · by_cases e : j = k
    · subst e; exact Or.inr (Or.inl ⟨hb, hs⟩)
    · exact Or.inr (Or.inr ⟨j, e, hb, hs⟩)

theorem FInv.V3 {s : Sys n} (hF : FInv s) (k j : Fin n) (τ : Nat)
    (h1 : s.g "owner" j.val = τ) (h2 : s.g "fcpu" τ = j.val + 1) :
    s.g "reg" j.val = s.g "area" τ ∨ (j = k ∧ vdirty (s.cpu k).pc ∧ (s.cpu k).l "self" = τ) ∨
      (j ≠ k ∧ vdirty (s.cpu j).pc ∧ (s.cpu j).l "self" = τ) := by
  rcases hF.V j τ h1 h2 with h | ⟨hv, hs⟩
  · exact Or.inl h
  · by_cases e : j = k
    · subst e; exact Or.inr (Or.inl ⟨rfl, hv, hs⟩)
    · exact Or.inr (Or.inr ⟨e, hv, hs⟩)

/-- A write to word `w` leaves every other word alone. -/
theorem set_off (g : Store) {w w' : String} (h : w' ≠ w) (i x i' : Nat) :
    (g.set w i x) w' i' = g w' i' := by
  simp [Store.set_def, h]

/-- A write leaves the word's other indices alone. -/
theorem set_ne (g : Store) (w : String) {i i' : Nat} (h : i' ≠ i) (x : Nat) :
    (g.set w i x) w i' = g w i' := by
  simp [Store.set_def, h]

theorem set_eq (g : Store) (w : String) (i x : Nat) : (g.set w i x) w i = x := by
  simp [Store.set_def]

/-- After `constructor` on `CpuF`: the clauses whose pcs exclude the
new pc. -/
macro "cf_vac" : tactic => `(tactic| all_goals try (intro hh; dsimp only at hh; omega))

/-- The instructions of the work that a clause names. -/
theorem step_work {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : (c.cpu k).pc = 13 ∨ (c.cpu k).pc = 14 ∨ (c.cpu k).pc = 15 ∨
      (19 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 35)) : FInv (step prog c k v) := by
  have hid := hS.ids k
  have hc := hF.cpu k
  have hw : inWork (c.cpu k).pc := by unfold inWork; omega
  have hme := hS.me k hw
  pc_cases (c.cpu k).pc : 13 .. 36 with hp
  · omega
  · step_simp hp prog_eq with [progL]                        -- 13 the writer clears its mark
    refine FInv.store hS hF k _ "fcpu" _ 0 hw (Or.inr ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
      · intro _; simp [Store.set_def]
    · intro τ
      rw [set_off _ (by decide), set_off _ (by decide)]
      rcases hF.area3 k τ with h | ⟨hb, _⟩ | h
      · exact Or.inl h
      · exact absurd hb (by unfold bdirty; omega)
      · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (by decide)] at h1
      rw [set_off _ (by decide), set_off _ (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; simp [Store.set_def] at h2
      · rw [show (c.g.set "fcpu" ((c.cpu k).l "self") 0) "fcpu" τ = c.g "fcpu" τ from by
          simp [Store.set_def, e]] at h2
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv, _⟩ | h
        · exact Or.inl h
        · exact absurd hv (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have hclr := hc.clr (Or.inl hp)                           -- 14 the image into the area
    step_simp hp prog_eq with [progL]
    refine FInv.store hS hF k _ "area" _ _ hw (Or.inr ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide)]; exact hclr
      · intro _; exact set_eq _ _ _ _
    · intro τ
      by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr (Or.inl ⟨Or.inl rfl, e.symm⟩)
      · rw [set_ne _ _ e, set_off _ (w' := "val") (by decide)]
        rcases hF.area_other k e with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; omega
      · rw [set_ne _ _ e]
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv, _⟩ | h
        · exact Or.inl h
        · exact absurd hv (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have ha := hc.a15 hp                                      -- 15 the ghost follows
    step_simp hp prog_eq with [progL]
    refine FInv.store hS hF k _ "val" _ _ hw (Or.inr ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
    · intro τ
      rw [set_off _ (w' := "area") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; rw [set_eq]; exact Or.inl ha
      · rw [set_ne _ _ e]
        rcases hF.area_other k e with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "area") (by decide)]
      rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv, _⟩ | h
      · exact Or.inl h
      · exact absurd hv (by unfold vdirty; omega)
      · exact Or.inr (Or.inr h)
  · omega                                                     -- 16
  · omega                                                     -- 17
  · omega                                                     -- 18
  · step_simp hp prog_eq with [progL]                         -- 19 the owner read
    refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
      (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac
    · intro _; simp [upd_apply]
  · have ho := hc.oLoc (Or.inl hp)                            -- 20 the mark read
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
      (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using ho
    · intro _; simp [upd_apply]
  · have ho := hc.oLoc (Or.inr hp)                            -- 21 the test
    have hf := hc.fLoc hp
    by_cases hcnd : (c.cpu k).l "o" = (c.cpu k).l "self" ∧ (c.cpu k).l "f" = (c.cpu k).id + 1
    · have hcb : ((c.cpu k).l "o" == (c.cpu k).l "self" &&
          (c.cpu k).l "f" == (c.cpu k).id + 1) = true := by simpa using hcnd
      step_simp hp prog_eq with [progL]; simp only [hcb, ↓reduceIte]
      refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
        (fun h => absurd h (by unfold vdirty; omega))
      constructor
      cf_vac
      · intro _
        exact ⟨by rw [← ho]; exact hcnd.1, by rw [← hf]; exact hcnd.2⟩
    · have hcb : ((c.cpu k).l "o" == (c.cpu k).l "self" &&
          (c.cpu k).l "f" == (c.cpu k).id + 1) = false :=
        Bool.eq_false_iff.2 (fun h => hcnd (by simpa using h))
      step_simp hp prog_eq with [progL]; simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
        (fun h => absurd h (by unfold vdirty; omega))
      constructor
      cf_vac
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 22 the skip
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
      (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 23
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
      (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hm
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 24 skipped: the registers are the thread's
    have hreg : c.g "reg" (c.cpu k).id = c.g "val" ((c.cpu k).l "self") := by
      have h1 := hm.1; have h2 := hm.2
      rw [hid] at h1 h2 ⊢
      rcases hF.V k _ h1 h2 with h | ⟨hv, _⟩
      · exact h.trans (hF.area_self hS k hw (by unfold bdirty; omega))
      · exact absurd hv (by unfold vdirty; omega)
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
      (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac
  · step_simp hp prog_eq with [progL]                         -- 25 the owner set
    simp only [hid]
    refine FInv.store hS hF k _ "owner" _ _ hw (Or.inl ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
    · intro τ
      rw [set_off _ (w' := "area") (by decide), set_off _ (w' := "val") (by decide)]
      rcases hF.area3 k τ with h | ⟨hb, _⟩ | h
      · exact Or.inl h
      · exact absurd hb (by unfold bdirty; omega)
      · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "area") (by decide)]
      by_cases e : j = k
      · subst e
        rw [set_eq] at h1
        exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, h1⟩)
      · have e' : j.val ≠ k.val := fun h => e (Fin.ext h)
        rw [set_ne _ _ e'] at h1
        rcases hF.V3 k j τ h1 h2 with h | ⟨hjk, _⟩ | h
        · exact Or.inl h
        · exact absurd hjk e
        · exact Or.inr (Or.inr h)
  · have ho := hc.own ⟨by omega, by omega⟩                    -- 26 the area read
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
      (fun _ => ⟨Or.inr (Or.inl rfl), by simp [upd_apply]⟩)
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using ho
    · intro _; simp [upd_apply]
  · have ho := hc.own ⟨by omega, by omega⟩                    -- 27 the registers loaded
    have ha := hc.a27 hp
    rw [hid] at ho
    step_simp hp prog_eq with [progL]
    simp only [hid, hme]
    refine FInv.store hS hF k _ "reg" _ _ hw (Or.inl ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide)]; exact ho
      · intro _; rw [set_eq, set_off _ (by decide)]; exact ha
    · intro τ
      rw [set_off _ (w' := "area") (by decide), set_off _ (w' := "val") (by decide)]
      rcases hF.area3 k τ with h | ⟨hb, _⟩ | h
      · exact Or.inl h
      · exact absurd hb (by unfold bdirty; omega)
      · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "area") (by decide)]
      by_cases e : j = k
      · subst e
        left; rw [set_eq, ← h1, ho]; exact ha
      · have e' : j.val ≠ k.val := fun h => e (Fin.ext h)
        rw [set_ne _ _ e']
        rcases hF.V3 k j τ h1 h2 with h | ⟨hjk, _⟩ | h
        · exact Or.inl h
        · exact absurd hjk e
        · exact Or.inr (Or.inr h)
  · have ho := hc.own ⟨by omega, by omega⟩                    -- 28 the mark set
    have hr := hc.r28 hp
    have hav := hF.area_self hS k hw (by unfold bdirty; omega)
    step_simp hp prog_eq with [progL]
    refine FInv.store hS hF k _ "fcpu" _ _ hw (Or.inr ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
      · intro _
        rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "val") (by decide)]
        exact hr.trans hav
      · intro _
        exact ⟨by rw [set_off _ (by decide)]; exact ho, set_eq _ _ _ _⟩
    · intro τ
      rw [set_off _ (w' := "area") (by decide), set_off _ (w' := "val") (by decide)]
      rcases hF.area3 k τ with h | ⟨hb, _⟩ | h
      · exact Or.inl h
      · exact absurd hb (by unfold bdirty; omega)
      · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "area") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e
        rw [set_eq, hid] at h2
        have hjk : j = k := Fin.ext (by omega)
        subst hjk
        left; rw [← hid]; exact hr
      · rw [set_ne _ _ e] at h2
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv, _⟩ | h
        · exact Or.inl h
        · exact absurd hv (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 29 SYSRETQ, IRETQ
    have hr := hc.r3 (Or.inl ⟨by omega, by omega⟩)
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
      (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 30 ring 3 computes
    have hr := hc.r3 (Or.inl ⟨by omega, by omega⟩)
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun h => absurd h (by unfold bdirty; omega))
      (fun h => absurd h (by unfold vdirty; omega))
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hr
    · intro _; simpa [upd_apply] using hm
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 31 and writes its registers
    rw [hid] at hm
    step_simp hp prog_eq with [progL]
    simp only [hid, hme]
    refine FInv.store hS hF k _ "reg" _ _ hw (Or.inl ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
      · intro _
        rw [set_off _ (w' := "owner") (by decide), set_off _ (w' := "fcpu") (by decide)]
        exact hm
    · intro τ
      rw [set_off _ (w' := "area") (by decide), set_off _ (w' := "val") (by decide)]
      rcases hF.area3 k τ with h | ⟨hb, _⟩ | h
      · exact Or.inl h
      · exact absurd hb (by unfold bdirty; omega)
      · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "area") (by decide)]
      by_cases e : j = k
      · subst e
        exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨by simp, by simp⟩), hm.1.symm.trans h1⟩)
      · have e' : j.val ≠ k.val := fun h => e (Fin.ext h)
        rw [set_ne _ _ e']
        rcases hF.V3 k j τ h1 h2 with h | ⟨hjk, _⟩ | h
        · exact Or.inl h
        · exact absurd hjk e
        · exact Or.inr (Or.inr h)
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 32 the ghost follows
    have hr := hc.r32 hp
    step_simp hp prog_eq with [progL]
    refine FInv.store hS hF k _ "val" _ _ hw (Or.inr ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
      · intro _; rw [set_off _ (w' := "reg") (by decide), set_eq]; exact hr
      · intro _
        rw [set_off _ (w' := "owner") (by decide), set_off _ (w' := "fcpu") (by decide)]
        exact hm
    · intro τ
      rw [set_off _ (w' := "area") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr (Or.inl ⟨Or.inr ⟨by simp, by simp⟩, e.symm⟩)
      · rw [set_ne _ _ e]
        rcases hF.area_other k e with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "area") (by decide)]
      rcases hF.V3 k j τ h1 h2 with h | ⟨hjk, _, hs⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hjk, Or.inr (Or.inr ⟨by simp, by simp⟩), hs⟩)
      · exact Or.inr (Or.inr h)
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 33 SYSCALL, an interrupt
    have hr := hc.r3 (Or.inr ⟨by omega, by omega⟩)
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun _ => ⟨Or.inr ⟨by simp, by simp⟩, rfl⟩)
      (fun _ => ⟨Or.inr (Or.inr ⟨by simp, by simp⟩), rfl⟩)
    constructor
    cf_vac
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 34 the registers read
    have hr := hc.r3 (Or.inr ⟨by omega, by omega⟩)
    step_simp hp prog_eq with [progL]
    refine hF.local k _ ?_ (fun _ => ⟨Or.inr ⟨by simp, by simp⟩, by simp [upd_apply]⟩)
      (fun _ => ⟨Or.inr (Or.inr ⟨by simp, by simp⟩), by simp [upd_apply]⟩)
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hr
    · intro _; simp [upd_apply, hme, hid]
    · intro _; simpa [upd_apply] using hm
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 35 saved
    have hr := hc.r3 (Or.inr ⟨by omega, by omega⟩)
    have hr35 := hc.r35 hp
    rw [hid] at hm hr hr35
    step_simp hp prog_eq with [progL]
    refine FInv.store hS hF k _ "area" _ _ hw (Or.inr ⟨by simp, rfl⟩) ?_ ?_ ?_
    · constructor
      cf_vac
    · intro τ
      rw [set_off _ (w' := "val") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; rw [set_eq]; exact Or.inl (hr35.trans hr)
      · rw [set_ne _ _ e]
        rcases hF.area_other k e with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e
        have hjk : j = k := Fin.ext (by have := hm.2; omega)
        subst hjk
        left; rw [set_eq]; exact hr35.symm
      · rw [set_ne _ _ e]
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, _, hs⟩ | h
        · exact Or.inl h
        · exact absurd hs.symm e
        · exact Or.inr (Or.inr h)
  · omega

/-- The invariant is kept by every step, given what the loop gives. -/
theorem FInv_step {c : Sys n} (hS : Sched c) (hF : FInv c) (k : Fin n) (v : Nat) :
    FInv (step prog c k v) := by
  by_cases hlt : (c.cpu k).pc < 279
  · have htbl := gen_tbl _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at htbl
    rcases htbl with ((hgen | hhand) | hp) | hp
    · exact step_gen hF k v hgen
    · exact step_work hS hF k v hhand
    · exact step_ci hF k v hp
    · exact step_sw hF k v hp
  · have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]; exact hF

theorem FInv_init (n : Nat) : FInv (init n) where
  cpu := fun _ => CpuF.quiet (Or.inl (Nat.zero_le _))
  area := fun _ => Or.inl rfl
  V := fun k τ _ h2 => by
    have : (0 : Nat) = k.val + 1 := h2
    omega
  ctx := fun _ => Or.inr rfl

/-- What the loop gives, and the invariant, of every state the
program reaches. -/
theorem finv (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    Sched c ∧ FInv c := by
  induction h with
  | refl => exact ⟨sched hn Reach.refl, FInv_init n⟩
  | next k v hr ih => exact ⟨sched hn (Reach.next k v hr), FInv_step ih.1 ih.2 k v⟩

/-! ## The theorems

The specification (hal/fpu.lean; PLAN.md, item 12), of the program in
which the scheduler is scheduler/whole3.lean's loop and the thread a
CPU runs is the one its control block names. -/

section theorems
variable {c : Sys n}

/-- Ring 3: from the return (29) through the computation (30, 31) and
the crossing (33) to the save (34, 35). At 32 the registers hold what
ring 3 just wrote and the ghost has not followed. -/
def ring3 (pc : Nat) : Prop := (29 ≤ pc ∧ pc ≤ 31) ∨ (33 ≤ pc ∧ pc ≤ 35)

/-- **`ccb.current` is the running thread**, at every instruction of
the floating-point code: what hal/fpu_entry.lean and
hal/fpu_lazy.lean read of `self` and did not prove. -/
theorem current_is_self (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : inWork (c.cpu k).pc) : c.g "current" k.val = (c.cpu k).l "self" :=
  (sched hn h).cur k hp

/-- A thread is in the floating-point code on one CPU at a time. -/
theorem one_cpu (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (j k : Fin n)
    (hj : inWork (c.cpu j).pc) (hk : inWork (c.cpu k).pc)
    (he : c.g "current" j.val = c.g "current" k.val) : j = k := by
  have hS := sched hn h
  rw [hS.cur j hj, hS.cur k hk] at he
  exact hS.uniq j k hj hk he

/-- **In ring 3 a thread has its own registers**: on whichever CPU the
loop resumed it, whatever ran there since it last did, and whether the
return loaded them or skipped the load. The thread is the one the
CPU's control block names. -/
theorem user_registers_loop (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hp : ring3 (c.cpu k).pc) :
    c.g "reg" k.val = c.g "val" (c.g "current" k.val) := by
  obtain ⟨hS, hF⟩ := finv hn h
  unfold ring3 at hp
  rw [hS.cur k (by unfold inWork; omega), ← hS.ids k]
  exact (hF.cpu k).r3 hp

/-- **A thread's area is its state** wherever the thread is: on a run
queue, on a wake list, blocked, switched from and not yet published,
or running in the kernel; except of the thread a CPU names as current
inside one of the two windows (the kernel's write of its own area
before the ghost follows, and ring 3 between its first write of the
registers and the save). -/
theorem area_is_state_loop (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (τ : Nat) :
    c.g "area" τ = c.g "val" τ ∨
      ∃ k : Fin n, bdirty (c.cpu k).pc ∧ c.g "current" k.val = τ := by
  obtain ⟨hS, hF⟩ := finv hn h
  rcases hF.area τ with h | ⟨k, hb, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, hb, by
      rw [hS.cur k (by unfold bdirty at hb; unfold inWork; omega)]; exact hs⟩

/-- So the area of a thread that is not RUNNING is its state: what the
CPU that next resumes it will load. -/
theorem off_cpu_saved (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hs : c.g "state" τ ≠ Threads.RUNNING) : c.g "area" τ = c.g "val" τ := by
  obtain ⟨hS, hF⟩ := finv hn h
  rcases hF.area τ with h | ⟨k, hb, he⟩
  · exact h
  · exact absurd (he ▸ hS.running k (by unfold bdirty at hb; unfold inWork; omega)) hs

/-- The skipped load is sound: where the return finds the owner and
the mark naming each other and loads nothing, the registers are the
thread's state already. -/
theorem skip_sound_loop (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hp : 22 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 24) :
    c.g "reg" k.val = c.g "val" (c.g "current" k.val) := by
  obtain ⟨hS, hF⟩ := finv hn h
  have hw : inWork (c.cpu k).pc := by unfold inWork; omega
  have hm := (hF.cpu k).marked (Or.inl hp)
  rw [hS.ids k] at hm
  rw [hS.cur k hw]
  rcases hF.V k _ hm.1 hm.2 with h | ⟨hv, _⟩
  · exact h.trans (hF.area_self hS k hw (by unfold bdirty; omega))
  · exact absurd hv (by unfold vdirty; omega)

/-- No instruction but the two ghost stores writes `val`. -/
def valFree (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => (match ins.wref? with | some r => r.name != "val" | none => true)
  | none => true

set_option maxRecDepth 100000 in
theorem val_tbl : ∀ p, p < 279 → (valFree p || p == 15 || p == 32) = true := by
  decide +kernel

/-- **A thread's register file is its own.** A step changes `val[τ]`
only if it is the ghost of the kernel's write of the running thread's
own area (15: exec's reset, the reset at a signal's delivery,
rt_sigreturn's image, a new thread's start block) or of ring 3's
write of its registers (32), by the CPU whose control block names
`τ`. No step of the scheduler, of another thread or of another CPU
changes it: not a preemption, a block, a wake, a migration. -/
theorem val_step_loop (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (v : Nat) (τ : Nat) :
    (step prog c k v).g "val" τ = c.g "val" τ ∨
      (((c.cpu k).pc = 15 ∨ (c.cpu k).pc = 32) ∧ c.g "current" k.val = τ) := by
  have hS := sched hn h
  by_cases hlt : (c.cpu k).pc < 279
  · have ht := val_tbl _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with (hfree | hp) | hp
    · left
      unfold valFree at hfree
      cases hins : progL[(c.cpu k).pc]? with
      | none =>
        have : prog[(c.cpu k).pc]? = none := by rw [prog_eq]; exact hins
        simp only [step, this]
      | some ins =>
        rw [hins] at hfree
        have hins' : prog[(c.cpu k).pc]? = some ins := by rw [prog_eq]; exact hins
        refine step_g_frame prog c k v hins' (fun r hr => ?_)
        simp only [hr] at hfree
        rintro ⟨e, -⟩
        simp [← e] at hfree
    · by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr ⟨Or.inl hp, by rw [hS.cur k (by unfold inWork; omega)]; exact e.symm⟩
      · left
        step_simp hp prog_eq with [progL]
        exact set_ne _ _ e _
    · by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr ⟨Or.inr hp, by rw [hS.cur k (by unfold inWork; omega)]; exact e.symm⟩
      · left
        step_simp hp prog_eq with [progL]
        exact set_ne _ _ e _
  · left
    have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]

end theorems

/-! No `sorry` and no axiom of this tree beneath the theorems. -/

/-- info: 'Arch.FpuLoop.rel_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rel_reach

/-- info: 'Arch.FpuLoop.current_is_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current_is_self

/-- info: 'Arch.FpuLoop.user_registers_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms user_registers_loop

/-- info: 'Arch.FpuLoop.area_is_state_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms area_is_state_loop

/-- info: 'Arch.FpuLoop.val_step_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms val_step_loop

end Arch.FpuLoop
