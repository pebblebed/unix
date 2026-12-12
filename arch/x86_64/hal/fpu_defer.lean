-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import model.Sim
import scheduler.loop_tso3
import arch.x86_64.hal.fpu_lazy

/-!
# arch/x86_64/hal/fpu_defer.lean

The FPU save deferred to the context switch: the program, and the
scheduler beneath it. PLAN.md, item 12 and row S4, grain (8); decided
by the owner on 2026-11-12. hal/fpu_gen.lean prints hal/fpu.c from the
statements here (`sync`, `areaInit`, `areaCopy`) and from
hal/fpu_lazy.lean's `restore`; scheduler/loop_gen.lean prints the
call of `hook` before `ctx_switch` in scheduler/loop.c.

## The scheme

The same two words as the lazy restore (hal/fpu_lazy.lean), no third:
`owner[c]`, the thread CPU `c`'s registers were last loaded from, and
`fcpu[t]`, the mark, the CPU `t`'s area was last loaded on plus one,
or 0. A thread whose owner word and mark name each other is *held* by
that CPU: its state is in the CPU's registers, and its area may be
stale. Entry from ring 3 saves nothing. Instead:

* `sync x` (fpu_sync): FXSAVE64 into `x`'s area if this CPU holds
  `x`. The forced save. Masked in the C (the test and the save are of
  one CPU).
* `hook`: `sync cur` before the switch in `schedule`, on the path
  that switches, so before `sched_finish` on this CPU publishes the
  outgoing thread. A thread that is not running has its state in its
  area.
* `areaHead`, the head of fpu_area_init and fpu_area_copy: `sync
  self`, then the mark's clear, in that order (after the clear a save
  finds no pair and saves nothing). So every kernel read of the
  calling thread's area reads its state (the signal frame's copy,
  clone's copy into the start block), and a whole write (exec's and a
  handler's reset, rt_sigreturn's image, a new thread's first act)
  lets the live registers go.
* the return to ring 3 is hal/fpu_lazy.lean's `restore`, unchanged:
  the load is skipped when this CPU holds the thread.

## The program, and why no proved pc moves

`prog` is scheduler/whole3.lean's test with `work` at the head of the
loop's body, as hal/fpu_loop.lean has it, and with `hook` before the
loop's one switch (`withHook`, a function of the statement: the loop's
own text is not edited). The pcs of scheduler/loop.lean and
scheduler/whole3.lean are those programs' own and none moves: this is
a third program, and `rel_reach` is its simulation onto
scheduler/whole3.lean's (model/Sim.lean). The work's instructions are
no step of that program, at the head of the loop's body; the hook's
six are no step of it either, at the switch (`phi` sends 249 to 255 to
whole3's 192): they write one word of the floating-point state and
six locals the loop does not have. So every theorem of the loop, and
of the families proved over its pcs, holds of the program that has the
save before the switch, and the emitted scheduler/loop.c is the
loop's statement with the hook's call printed as part of the switch
(`hookCall`, scheduler/loop_gen.lean's `switchC`).

pcs (from `progL`): the work is 7 to 63. 13 to 18, 25 to 30, 36 to 41
are `sync self` (the owner read, the mark read, the test, FXSAVE64's
two halves); 19, 31, 42 the mark's clear; 20, 21 and 32, 33 a whole
write of the thread's own area with its ghost (fpu_area_init's and
fpu_area_copy's); 43, 44 a read of the area into an image that is no
thread's area (`img`: a signal frame, a start block); 47 to 58 the
return (`FpuLazy.load`); 59 to 62 ring 3 (`FpuEntry.user`), which ends
with the crossing and no save. The loop is 64 to 311 (whole3's pc p at
p + 57 below the hook and p + 63 from the switch), the hook 249 to
254, the switch 255, ENTRY 256.

## What is proved here

`rel_reach`, and `Sched`, what the floating-point code needs of the
scheduler: in the work `me` is the CPU and `current` is `self`; at the
hook the thread switched from, `cur`, is the thread the CPU runs; a
thread's context is on one CPU (`uniq`, at every pc, since a thread's
registers now stay live across the whole of `schedule`); and it is
RUNNING. Each is scheduler/loop.lean's invariant read through two
simulations. The invariant of the floating-point words and the
theorems are hal/fpu_defer_inv.lean's; x86-TSO is
hal/fpu_defer_tso.lean's.

## What is read, not proved

hal/fpu_loop.lean's list ("What is not here"), and: that the C's
fpu_sync is masked from its test to its save (intr_disable in its
text; the model takes no switch inside the work); that every kernel
read of a thread's area is the calling thread's own, through
fpu_area_copy (PLAN.md, grain (7), lists them with file and line: no
core dump, no ptrace); that a thread's last switch is `schedule`'s
(thread_exit calls it), so the hook runs for a thread that ends.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.FpuDefer
open Model
open Arch.FpuEntry (regOf areaOf valOf VALS)
open Arch.FpuLazy (ownerOf fcpuOf)

/-! ## The statements -/

/-- `thread_self()` (threads/thread_prims.h): the CPU's `current`,
read with interrupts masked, so one load on one CPU. -/
def threadSelf : Stmt :=
  .call "self = thread_self()" (.load "self" (Scheduler.Loop.curOf .cpu))

/-- fpu_sync's body, of the thread the local `x` names: FXSAVE64 into
its area if this CPU's owner word names it and its mark names this
CPU. Masked from the test to the save. `fpu_mark_peek` is the mark's
read, 0 for a thread with no area (hal/fpu_prims.h). -/
def sync (x : String) : Stmt :=
  .seq (.call "was = intr_disable()" .skip)
  (.seq (.load "so" (ownerOf .cpu))
  (.seq (.call s!"sf = fpu_mark_peek({x})" (.load "sf" (fcpuOf (.var x))))
  (.seq (.ite (.and (.eq (.var "so") (.var x)) (.eq (.var "sf") (.add .cpu (.lit 1))))
          (.call s!"fpu_fxsave(fpu_area_of({x}))"
            (.seq (.load "sr" (regOf .cpu)) (.store (areaOf (.var x)) (.var "sr"))))
          .skip)
        (.call "intr_set(was)" .skip))))

/-- The text of the hook's call, as scheduler/loop_gen.lean prints it
before `ctx_switch`. -/
def hookCall (cur : String) : String := s!"fpu_sync({cur})"

/-- The switch's hook: the outgoing thread's registers go to its area
if this CPU holds them. -/
def hook : Stmt := .call (hookCall "cur") (sync "cur")

/-- The head of fpu_area_init and of fpu_area_copy: the calling
thread's registers are saved if live, then its mark is cleared. -/
def areaHead : Stmt :=
  .seq (.call "self = thread_self()" .skip)
  (.seq (.call "fpu_sync(self)" (sync "self"))
        (.call "fpu_mark_clear(self)" (.store (fcpuOf (.var "self")) (.lit 0))))

/-- A whole write of the calling thread's own area, with its ghost. -/
def imageIn : Stmt :=
  .seq (.store (areaOf (.var "self")) (.var "v")) (.ghost (.store (valOf (.var "self")) (.var "v")))

/-- A read of the calling thread's area into an image that is no
thread's area: a signal frame on the user stack, a start block. -/
def imageOut : Stmt :=
  .seq (.load "cp" (areaOf (.var "self"))) (.store (Ref.at "img" (.var "self")) (.var "cp"))

/-- fpu_area_init's body. -/
def areaInit : Stmt := .seq areaHead (.call "fpu_image_reset(area)" imageIn)

/-- fpu_area_copy's body; `image` is what the bytes' copy does to the
model's words, by its two kinds of caller. -/
def areaCopy (image : Stmt) : Stmt := .seq areaHead (.call "fpu_image_copy(dst, src)" image)

/-- What a thread does between two calls of `schedule`, as far as its
floating-point state goes. An idle thread does nothing. Any other may
reset its area (1: fpu_area_init at exec and at a signal's delivery),
copy an image into it (2: rt_sigreturn's, and a new thread's first
act), copy it out (3: the signal frame's build, clone's start block),
or return to ring 3, compute there and cross back, saving nothing
(4). -/
def work : Stmt :=
  .seq threadSelf
       (.ite (.eq (.var "self") (.add .cpu (.lit 1))) .skip
         (.seq (.choose "fk" (.lit 5))
         (.seq (.ite (.eq (.var "fk") (.lit 1)) (.seq (.choose "v" (.lit VALS)) areaInit) .skip)
         (.seq (.ite (.eq (.var "fk") (.lit 2))
                 (.seq (.choose "v" (.lit VALS)) (areaCopy imageIn)) .skip)
         (.seq (.ite (.eq (.var "fk") (.lit 3)) (areaCopy imageOut) .skip)
               (.ite (.eq (.var "fk") (.lit 4))
                 (.seq (.label "cli") (.seq FpuLazy.load FpuEntry.user))
                 .skip))))))

/-- A statement with the hook before each switch. -/
def withHook : Stmt → Stmt
  | .seq a b => .seq (withHook a) (withHook b)
  | .ite c t e => .ite c (withHook t) (withHook e)
  | .«while» c b => .«while» c (withHook b)
  | .call txt b => .call txt (withHook b)
  | .ghost b => .ghost (withHook b)
  | .block b => .block (withHook b)
  | .switch a b => .seq hook (.switch a b)
  | s => s

/-- The number of instructions of `work`, and of `hook`. -/
def LEN : Nat := 57
def HLEN : Nat := 6

/-- ENTRY: the pc after the switch (scheduler/whole3.lean's, `LEN`
and `HLEN` on). -/
def ENTRY : Nat := Scheduler.Whole3.ENTRY + LEN + HLEN

/-- What every CPU and every thread's context runs: scheduler/
whole3.lean's test with `work` at the head of the loop's body and the
hook before its switch. -/
def test : Stmt :=
  .seq Scheduler.Loop.initCpu
    (.«while» .tt
      (.seq work
        (withHook
          (Scheduler.Whole.Stmt.recall Scheduler.Whole3.bodies (Scheduler.Loop.body ENTRY)))))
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
    .br .tt 312,   -- 6
    .load "self" (Ref.at "current" .cpu),   -- 7
    .br (.eq (.var "self") (.add .cpu (.lit 1))) 10,   -- 8
    .jmp 64,   -- 9
    .choose "fk" (.lit 5),   -- 10
    .br (.eq (.var "fk") (.lit 1)) 23,   -- 11
    .choose "v" (.lit 4),   -- 12
    .load "so" (Ref.at "owner" .cpu),   -- 13
    .load "sf" (Ref.at "fcpu" (.var "self")),   -- 14
    .br (.and (.eq (.var "so") (.var "self")) (.eq (.var "sf") (.add .cpu (.lit 1)))) 19,   -- 15
    .load "sr" (Ref.at "reg" .cpu),   -- 16
    .store (Ref.at "area" (.var "self")) (.var "sr"),   -- 17
    .jmp 19,   -- 18
    .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 19
    .store (Ref.at "area" (.var "self")) (.var "v"),   -- 20
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 21
    .jmp 23,   -- 22
    .br (.eq (.var "fk") (.lit 2)) 35,   -- 23
    .choose "v" (.lit 4),   -- 24
    .load "so" (Ref.at "owner" .cpu),   -- 25
    .load "sf" (Ref.at "fcpu" (.var "self")),   -- 26
    .br (.and (.eq (.var "so") (.var "self")) (.eq (.var "sf") (.add .cpu (.lit 1)))) 31,   -- 27
    .load "sr" (Ref.at "reg" .cpu),   -- 28
    .store (Ref.at "area" (.var "self")) (.var "sr"),   -- 29
    .jmp 31,   -- 30
    .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 31
    .store (Ref.at "area" (.var "self")) (.var "v"),   -- 32
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 33
    .jmp 35,   -- 34
    .br (.eq (.var "fk") (.lit 3)) 46,   -- 35
    .load "so" (Ref.at "owner" .cpu),   -- 36
    .load "sf" (Ref.at "fcpu" (.var "self")),   -- 37
    .br (.and (.eq (.var "so") (.var "self")) (.eq (.var "sf") (.add .cpu (.lit 1)))) 42,   -- 38
    .load "sr" (Ref.at "reg" .cpu),   -- 39
    .store (Ref.at "area" (.var "self")) (.var "sr"),   -- 40
    .jmp 42,   -- 41
    .store (Ref.at "fcpu" (.var "self")) (.lit 0),   -- 42
    .load "cp" (Ref.at "area" (.var "self")),   -- 43
    .store (Ref.at "img" (.var "self")) (.var "cp"),   -- 44
    .jmp 46,   -- 45
    .br (.eq (.var "fk") (.lit 4)) 64,   -- 46
    .label "cli",   -- 47
    .load "o" (Ref.at "owner" .cpu),   -- 48
    .load "f" (Ref.at "fcpu" (.var "self")),   -- 49
    .br (.and (.eq (.var "o") (.var "self")) (.eq (.var "f") (.add .cpu (.lit 1)))) 54,   -- 50
    .label "this CPU's registers are the thread's",   -- 51
    .load "a" (Ref.at "area" (.var "self")),   -- 52
    .jmp 58,   -- 53
    .store (Ref.at "owner" .cpu) (.var "self"),   -- 54
    .load "a" (Ref.at "area" (.var "self")),   -- 55
    .store (Ref.at "reg" (.var "me")) (.var "a"),   -- 56
    .store (Ref.at "fcpu" (.var "self")) (.add .cpu (.lit 1)),   -- 57
    .label "leave",   -- 58
    .choose "v" (.lit 4),   -- 59
    .store (Ref.at "reg" (.var "me")) (.var "v"),   -- 60
    .store (Ref.at "val" (.var "self")) (.var "v"),   -- 61
    .label "enter",   -- 62
    .jmp 64,   -- 63
    .choose "op" (.lit 2),   -- 64
    .assign "st" (.lit 1),   -- 65
    .br (.eq (.var "op") (.lit 1)) 74,   -- 66
    .load "idl" (Ref.at "idle" .cpu),   -- 67
    .br (.eq (.var "self") (.var "idl")) 70,   -- 68
    .jmp 73,   -- 69
    .assign "st" (.lit 2),   -- 70
    .choose "sq" (.lit 3),   -- 71
    .store (Ref.at "blk" .cpu) (.var "sq"),   -- 72
    .jmp 74,   -- 73
    .assign "me" .cpu,   -- 74
    .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 75
    .load "cur" (Ref.at "current" (.var "me")),   -- 76
    .load "idl" (Ref.at "idle" (.var "me")),   -- 77
    .choose "more" (.lit 2),   -- 78
    .br (.eq (.var "more") (.lit 1)) 127,   -- 79
    .choose "t" (.lit 8),   -- 80
    .assign "t" (.add (.var "t") (.lit 5)),   -- 81
    .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 82
    .br (.eq (.var "old") (.lit 0)) 125,   -- 83
    .assign "fresh" (.lit 1),   -- 84
    .ctxinit (.var "t") 256,   -- 85
    .assign "fresh" (.lit 0),   -- 86
    .choose "kind" (.lit 2),   -- 87
    .br (.eq (.var "kind") (.lit 0)) 120,   -- 88
    .assign "et" (.var "t"),   -- 89
    .choose "ep" (.lit 4),   -- 90
    .choose "pin" (.lit 2),   -- 91
    .br (.eq (.var "pin") (.lit 1)) 95,   -- 92
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 93
    .jmp 96,   -- 94
    .assign "eq" .cpu,   -- 95
    .prim "preempt_disable",   -- 96
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 97
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 98
    .br (.ne (.var "es") (.var "ek")) 103,   -- 99
    .prim "pause",   -- 100
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 101
    .jmp 99,   -- 102
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 103
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 104
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 105
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 110,   -- 106
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 107
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 108
    .jmp 113,   -- 109
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 110
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 111
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 112
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 113
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 114
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 115
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 116
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 117
    .prim "preempt_enable",   -- 118
    .jmp 124,   -- 119
    .choose "d" (.lit 4),   -- 120
    .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 121
    .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 122
    .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 123
    .jmp 125,   -- 124
    .choose "more" (.lit 2),   -- 125
    .jmp 79,   -- 126
    .xchg "wr" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.sym "THREAD_NONE" 0),   -- 127
    .br (.eq (.var "wr") (.sym "THREAD_NONE" 0)) 131,   -- 128
    .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 129
    .jmp 132,   -- 130
    .assign "wc" (.var "wr"),   -- 131
    .assign "wi" (.lit 0),   -- 132
    .br (.and (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.lt (.var "wi") (.sym "DRAIN_BATCH" 2))) 171,   -- 133
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 134
    .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 138,   -- 135
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 136
    .jmp 135,   -- 137
    .assign "et" (.var "wc"),   -- 138
    .choose "ep" (.lit 4),   -- 139
    .choose "pin" (.lit 2),   -- 140
    .br (.eq (.var "pin") (.lit 1)) 144,   -- 141
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 142
    .jmp 145,   -- 143
    .assign "eq" .cpu,   -- 144
    .prim "preempt_disable",   -- 145
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 146
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 147
    .br (.ne (.var "es") (.var "ek")) 152,   -- 148
    .prim "pause",   -- 149
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 150
    .jmp 148,   -- 151
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 152
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 153
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 154
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 159,   -- 155
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 156
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 157
    .jmp 162,   -- 158
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 159
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 160
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 161
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 162
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 163
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 164
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 165
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 166
    .prim "preempt_enable",   -- 167
    .assign "wc" (.var "wn"),   -- 168
    .assign "wi" (.add (.var "wi") (.lit 1)),   -- 169
    .jmp 133,   -- 170
    .xchg "_" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.var "wc"),   -- 171
    .br (.or (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.ne (.var "wr") (.sym "THREAD_NONE" 0))) 175,   -- 172
    .prim "wakelist_rearm",   -- 173
    .jmp 175,   -- 174
    .choose "nc" (.lit 5),   -- 175
    .assign "lim" (.lit 2),   -- 176
    .br (.eq (.var "cur") (.var "idl")) 180,   -- 177
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 178
    .jmp 180,   -- 179
    .assign "next" (.sym "THREAD_NONE" 0),   -- 180
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 181
    .assign "off" (.lit 1),   -- 182
    .assign "rnd" (.lit 0),   -- 183
    .br (.lt (.var "rnd") (.var "lim")) 225,   -- 184
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 218,   -- 185
    .prim "preempt_disable",   -- 186
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 187
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 188
    .br (.ne (.var "ps") (.var "pk")) 193,   -- 189
    .prim "pause",   -- 190
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 191
    .jmp 189,   -- 192
    .assign "pp" (.lit 0),   -- 193
    .choose "lw" (.lit 4),   -- 194
    .br (.and (.lt (.var "pp") (.lit 4)) (.lt (.var "pp") (.add (.var "lw") (.lit 1)))) 204,   -- 195
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 196
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 197
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 202,   -- 198
    .assign "lvl" (.var "pp"),   -- 199
    .assign "pp" (.lit 4),   -- 200
    .jmp 203,   -- 201
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 202
    .jmp 195,   -- 203
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 212,   -- 204
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 205
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 206
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 210,   -- 207
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 208
    .jmp 210,   -- 209
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 210
    .jmp 212,   -- 211
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 215,   -- 212
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 213
    .jmp 215,   -- 214
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 215
    .prim "preempt_enable",   -- 216
    .jmp 218,   -- 217
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 218
    .br (.eq (.var "rnd") (.lit 1)) 222,   -- 219
    .assign "q" (.var "me"),   -- 220
    .jmp 224,   -- 221
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 222
    .assign "off" (.add (.var "off") (.lit 1)),   -- 223
    .jmp 184,   -- 224
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 242,   -- 225
    .assign "keep" (.lit 0),   -- 226
    .br (.eq (.var "cur") (.var "idl")) 230,   -- 227
    .assign "keep" (.lit 1),   -- 228
    .jmp 230,   -- 229
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 233,   -- 230
    .assign "keep" (.lit 1),   -- 231
    .jmp 233,   -- 232
    .br (.eq (.var "keep") (.lit 1)) 239,   -- 233
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 234
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 235
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 236
    .assign "dosw" (.lit 0),   -- 237
    .jmp 241,   -- 238
    .assign "next" (.var "idl"),   -- 239
    .assign "dosw" (.lit 1),   -- 240
    .jmp 243,   -- 241
    .assign "dosw" (.lit 1),   -- 242
    .br (.eq (.var "dosw") (.lit 1)) 311,   -- 243
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 244
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 245
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 246
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 247
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 248
    .load "so" (Ref.at "owner" .cpu),   -- 249
    .load "sf" (Ref.at "fcpu" (.var "cur")),   -- 250
    .br (.and (.eq (.var "so") (.var "cur")) (.eq (.var "sf") (.add .cpu (.lit 1)))) 255,   -- 251
    .load "sr" (Ref.at "reg" .cpu),   -- 252
    .store (Ref.at "area" (.var "cur")) (.var "sr"),   -- 253
    .jmp 255,   -- 254
    .switch (.var "cur") (.var "next"),   -- 255
    .br (.eq (.var "fresh") (.lit 1)) 260,   -- 256
    .assign "self" (.var "t"),   -- 257
    .assign "fresh" (.lit 0),   -- 258
    .jmp 260,   -- 259
    .assign "me" .cpu,   -- 260
    .load "p" (Ref.at "prev" (.var "me")),   -- 261
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 262
    .load "n" (Ref.at "next" (.var "me")),   -- 263
    .load "idl" (Ref.at "idle" (.var "me")),   -- 264
    .br (.eq (.var "p") (.var "idl")) 268,   -- 265
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 266
    .jmp 309,   -- 267
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 301,   -- 268
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 269
    .assign "et" (.var "p"),   -- 270
    .choose "ep" (.lit 4),   -- 271
    .choose "pin" (.lit 2),   -- 272
    .br (.eq (.var "pin") (.lit 1)) 276,   -- 273
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 274
    .jmp 277,   -- 275
    .assign "eq" .cpu,   -- 276
    .prim "preempt_disable",   -- 277
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 278
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 279
    .br (.ne (.var "es") (.var "ek")) 284,   -- 280
    .prim "pause",   -- 281
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 282
    .jmp 280,   -- 283
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 284
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 285
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 286
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 291,   -- 287
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 288
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 289
    .jmp 294,   -- 290
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 291
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 292
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 293
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 294
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 295
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 296
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 297
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 298
    .prim "preempt_enable",   -- 299
    .jmp 309,   -- 300
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 301
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 302
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 303
    .load "lk" (Ref.at "blk" (.var "me")),   -- 304
    .br (.ne (.var "lk") (.lit 0)) 309,   -- 305
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 306
    .prim "sq_serve",   -- 307
    .jmp 309,   -- 308
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 309
    .jmp 311,   -- 310
    .jmp 6   -- 311
  ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 312 := by decide

set_option maxRecDepth 2000

/-! ## The map onto the loop's program -/

/-- The pc map: the work stands before the first instruction of the
loop's body, the hook at the switch; the rest is scheduler/
whole3.lean's instruction, `LEN` on, and `HLEN` more from the
switch. -/
def phi (p : Nat) : Nat :=
  if p ≤ 7 then p else if p ≤ 64 then 7 else if p ≤ 248 then p - 57
  else if p ≤ 255 then 192 else p - 63

/-- The five words of the floating-point state. -/
def fiveW (w : String) : Bool :=
  w == "reg" || w == "area" || w == "val" || w == "owner" || w == "fcpu"

/-- Those, and the image a copy out is made into. -/
def fpuW (w : String) : Bool := fiveW w || w == "img"

/-- What the loop's program has: every word but the floating-point
state's, every local but the work's and the hook's own. -/
def rm : RMap where
  keepW := fun w => !fpuW w
  keepL := fun x => !(x == "fk" || x == "v" || x == "o" || x == "f" || x == "a" ||
    x == "so" || x == "sf" || x == "sr" || x == "cp")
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
prepared context and the switch. The hook's six stutter. -/
theorem classes : ∀ p, p < 312 →
    (chkS p || chkM p || p == 7 || p == 85 || p == 255) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The hook is no step of the loop's program. -/
theorem hook_stutters : ∀ p, p < 255 → 249 ≤ p → chkS p = true := by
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

theorem prog_none {p : Nat} (h : 312 ≤ p) : prog[p]? = none := by
  apply List.getElem?_eq_none; rw [prog_length]; exact h

/-- Every step of the program is the loop's program's step at the
mapped pc, or none. -/
theorem sim {c a : Sys n} (k : Fin n) (v : Nat) (he : rm.absS c = rm.projS a)
    (hcur : (c.cpu k).pc = 7 → c.g "current" (c.cpu k).id = (c.cpu k).l "self") :
    rm.absS (step prog c k v) = rm.projS a ∨
      rm.absS (step prog c k v) = rm.projS (step Scheduler.Whole3.prog a k v) := by
  by_cases hlt : (c.cpu k).pc < 312
  · have hcl := classes _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq] at hcl
    rcases hcl with (((hs | hm) | hp) | hp) | hp
    · exact Or.inl (sim_stutter he hs)
    · exact Or.inr (sim_match he hm)
    · exact Or.inl (sim_self he hp (hcur hp))
    · right
      refine ctxinit_rel rm he (t := .var "t") (p0 := 256) (p0' := 193) ?_ ?_ (by decide)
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

/-! ## What the loop gives the floating-point code

`Sched` is what the work and the hook need of the scheduler. In the
work the CPU's index is `me` and its `current` is `self`. At the hook
the thread switched from is the thread the CPU runs. And, at every
pc, since a thread's registers stay live across `schedule`: a
thread's context is on one CPU, and the thread is RUNNING. Each is
scheduler/loop.lean's invariant (`me`, `curRun`, `curLocal`, `ownU`,
`idleHome`, `runState`), read through scheduler/whole3_r.lean's
simulation and this module's. -/

/-- The pcs of the work, and the loop's instruction after it. -/
def inWork (pc : Nat) : Prop := 7 ≤ pc ∧ pc ≤ 64
/-- The hook, and the switch. -/
def inHook (pc : Nat) : Prop := 249 ≤ pc ∧ pc ≤ 255

/-- The thread whose context a CPU runs (scheduler/whole3_thm.lean's
`runQ`, at this program's pcs): a fresh context knows its thread as
the creator's `t` until it names itself. -/
def runC (c : Cpu) : Nat :=
  if (c.pc = 256 ∨ c.pc = 257) ∧ c.l "fresh" = 1 then c.l "t" else c.l "self"

theorem runC_self {c : Cpu} (h : c.pc ≠ 256 ∧ c.pc ≠ 257) : runC c = c.l "self" := by
  unfold runC; split
  · rename_i hh; exact absurd hh.1 (by omega)
  · rfl

structure Sched (c : Sys n) : Prop where
  ids : ∀ k : Fin n, (c.cpu k).id = k.val
  me : ∀ k : Fin n, inWork (c.cpu k).pc → (c.cpu k).l "me" = k.val
  /-- `ccb.current` is the running thread. -/
  cur : ∀ k : Fin n, inWork (c.cpu k).pc → c.g "current" k.val = (c.cpu k).l "self"
  /-- A thread's context is on one CPU. -/
  uniq : ∀ j k : Fin n, 4 ≤ (c.cpu j).pc → runC (c.cpu j) = runC (c.cpu k) → j = k
  /-- It is the CPU's idle thread or a worker, -/
  kind : ∀ k : Fin n, inWork (c.cpu k).pc →
    (c.cpu k).l "self" = k.val + 1 ∨ Scheduler.Loop.isWorker ((c.cpu k).l "self")
  /-- and RUNNING. -/
  running : ∀ k : Fin n, 4 ≤ (c.cpu k).pc → c.g "state" (runC (c.cpu k)) = Threads.RUNNING
  /-- The thread the switch saves is the one the CPU runs. -/
  hook : ∀ k : Fin n, inHook (c.cpu k).pc → (c.cpu k).l "cur" = (c.cpu k).l "self"

theorem phi_work {p : Nat} (h : inWork p) : phi p = 7 := by
  unfold inWork at h; unfold phi
  split
  · omega
  · split
    · rfl
    · omega

theorem phi_hook {p : Nat} (h : inHook p) : phi p = 192 := by
  unfold inHook at h; unfold phi
  repeat (first | omega | rfl | split)

theorem phi_ge4 {p : Nat} (h : 4 ≤ p) : 4 ≤ phi p := by
  unfold phi
  repeat (first | omega | split)

/-- Where the loop's own program, scheduler/loop.lean's, is when
whole3's is past the boot context's first instructions. -/
theorem w2phi_ge {q : Nat} (h : 4 ≤ q) : 4 ≤ Scheduler.Whole3.phi q := by
  by_cases hlt : q < 249
  · exact (Scheduler.Whole3.phi_roles _ hlt).2.2.2.2.2.1 h
  · rw [Scheduler.Whole3.phi_big (by omega)]; omega

/-- `runC` is scheduler/whole3_thm.lean's `runQ` of the state beneath. -/
theorem runC_abs {c a : Sys n} (he : rm.absS c = rm.projS a) (k : Fin n) :
    Scheduler.Whole3.runQ (a.cpu k) = runC (c.cpu k) := by
  have hpc : ((a.cpu k).pc = 193 ∨ (a.cpu k).pc = 194) ↔
      ((c.cpu k).pc = 256 ∨ (c.cpu k).pc = 257) := by
    rw [rel_pc rm he k]; show (phi _ = 193 ∨ phi _ = 194) ↔ _
    unfold phi
    repeat (first | omega | split)
  unfold Scheduler.Whole3.runQ runC
  simp only [hpc, rel_local rm he k (x := "fresh") (by decide),
    rel_local rm he k (x := "t") (by decide), rel_local rm he k (x := "self") (by decide)]

/-- The facts, of a state related to one the loop's program reaches. -/
theorem sched_of_rel (hn : n ≤ Scheduler.Loop.NCPU) {c a : Sys n}
    (he : rm.absS c = rm.projS a) (ha : Reach Scheduler.Whole3.prog (init n) a) : Sched c := by
  obtain ⟨b, hb, hE, -, Q, L, -, -, hSt, -, -⟩ := Scheduler.Whole3.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hid : ∀ k : Fin n, (c.cpu k).id = k.val := fun k => by
    rw [← rel_id rm he k, ← hE.id k]; exact hI.ids k
  have hrun : ∀ k : Fin n, Scheduler.Loop.run (b.cpu k) = runC (c.cpu k) := fun k =>
    (Scheduler.Whole3.run_eq hE k).trans (runC_abs he k)
  have hge : ∀ k : Fin n, 4 ≤ (c.cpu k).pc → 4 ≤ (b.cpu k).pc := fun k hk => by
    rw [hE.pc k, rel_pc rm he k]
    exact w2phi_ge (phi_ge4 hk)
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
    rw [hrun k]; exact runC_self (by unfold inWork at hw; omega)
  refine ⟨hid, fun k hw => ?_, fun k hw => ?_, fun j k hj hjk => ?_, fun k hw => ?_,
    fun k hk => ?_, fun k hh => ?_⟩
  · have h7 := hpc k hw
    have := (hI.cpu k).me (Or.inl ⟨by omega, by omega⟩)
    rw [hE.locOut k (hns k hw) (by decide), rel_local rm he k (by decide), hI.ids k] at this
    exact this
  · have h7 := hpc k hw
    have := (hI.cpu k).curRun (Or.inl ⟨by omega, by omega⟩)
    rw [hself k hw, hI.ids k, hE.word (by decide), rel_word rm he (by decide)] at this
    exact this
  · have hr : Scheduler.Loop.run (b.cpu j) = Scheduler.Loop.run (b.cpu k) := by
      rw [hrun j, hrun k]; exact hjk
    rcases (hI.cpu j).runKind (by have := hge j hj; omega) with hi | hw
    · rw [hr, hI.ids j] at hi
      exact (hI.idleHome k j hi).symm
    · exact hI.ownU j k _ hw (Or.inl rfl) (Or.inl hr.symm)
  · have h7 := hpc k hw
    have := (hI.cpu k).runKind (by omega)
    rwa [hself k hw, hI.ids k] at this
  · have := Scheduler.Whole3.state_of_abs hSt ((hI.cpu k).runState (hge k hk)) (by decide)
    rwa [hrun k, rel_word rm he (by decide)] at this
  · have hpa : (a.cpu k).pc = 192 := by rw [rel_pc rm he k]; exact phi_hook hh
    have hpb : (b.cpu k).pc = 90 := by rw [hE.pc k, hpa]; rfl
    have hnsk : ¬ Scheduler.Whole3.inScan (a.cpu k).pc := by
      unfold Scheduler.Whole3.inScan; omega
    have := (hI.cpu k).curLocal (by omega)
    rw [hE.locOut k hnsk (by decide), rel_local rm he k (by decide), hrun k,
      runC_self (by unfold inHook at hh; omega)] at this
    exact this

theorem rel_init (n : Nat) : rm.absS (init n) = rm.projS (init n) := by
  refine Sys.ext' rfl ?_ ?_
  · funext i; rfl
  · funext t; rfl

/-- **The scheduler under the deferred save.** Every state the
program reaches projects to a state scheduler/whole3.lean's program
reaches: the same scheduler words, contexts and locals, each CPU at
the loop's instruction its pc maps to, a CPU in the work at the head
of the loop's body and a CPU in the hook at the switch. So every
theorem of the loop's program holds of the program with the save
before its switch, and no pc of the loop's moved to put it there. -/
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

/-- What the loop gives, of every state the program reaches. -/
theorem sched (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    Sched c := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  exact sched_of_rel hn he ha

/-- `ccb.current` is the running thread, at every instruction of the
floating-point code. -/
theorem current_is_self (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c)
    (k : Fin n) (hp : inWork (c.cpu k).pc) : c.g "current" k.val = (c.cpu k).l "self" :=
  (sched hn h).cur k hp

/-- info: 'Arch.FpuDefer.rel_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rel_reach

/-- info: 'Arch.FpuDefer.sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sched

end Arch.FpuDefer
