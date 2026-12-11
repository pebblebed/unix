-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop
import scheduler.whole_defs
import scheduler.wakebatch
import scheduler.runqueue2

/-!
# scheduler/whole3.lean

The scheduler loop with the real bodies in its calls and the wake
list's drain in batches (PLAN.md, X12b): the third family, beside
scheduler/whole2.lean's, whose program this is with one body changed.
Expand, port, contract, as the second family was made beside the
first: the modules built on whole2.lean get their twins here one by
one (scheduler/whole3_renum.py is the map), and the kernel's
wakelist.c is emitted from the batched drain when every module that
states a guarantee of the loop has its twin; until then the kernel's
drain is whole2.lean's and this family's theorems are of a program
the kernel does not yet run. This module is the program and the table
of pcs.

The program is whole2.lean's with one body changed:

* `wakelist_drain()` is scheduler/wakebatch.lean's drain in batches:
  a pass takes the remainder the pass before it left at
  `whead[cpu + MAX_CPUS]` (into `wr`), or its list at `whead[cpu]`
  when there is none, makes at most DRAIN_BATCH threads of it
  runnable (the count `wi`), stores what is left as the remainder
  and, when that is not empty or the pass began with a remainder and
  so did not look at its list, asks for another pass
  (`wakelist_rearm`). The remainder's word is modelled as a second
  word of the heads' array, at the CPU's index plus MAX_CPUS, as the
  pinned run queue's index is; the C spells it `wake_rest`.

`sched_pick(q)` and `sched_enqueue_home(t)` are scheduler/
runqueue2.lean's `pick` and `enqueue`, as in whole2.lean, and what
that module says of `sched_requeue` holds here unchanged.

## The table of pcs, whole.lean's to this program's

A record, kept from whole2.lean: whole.lean, the first family's
program, is gone. Every instruction of its program is in this one,
in order, its jump targets moved with it. Twenty-six instructions
are new against it (`fresh`, `fresh_is`): whole2.lean's sixteen of
the lists' second links, and ten of the drain's batches (70, 71, 73
to 75, 112, 114 to 117), by which scheduler/whole3_renum.py's map
moves whole2.lean's pcs. `old2new` is the map from whole.lean's. In
words:

    whole.lean          here        what
    0 .. 49             same        to the first insert's branch
    50 .. 52            + 1         after `qprev[et] = NONE`      (50)
    53 .. 54            + 2         after `qprev[et] = el`        (54)
    55 .. 65            + 4         after `qlv`, `qof`        (57, 58)
    66                  + 6         the remainder's exchange and
                                    its test                  (70, 71)
    67 .. 89            + 9         the arms' ends, the count's
                                    zero                  (73 .. 75)
    90 .. 92            + 10        the drain's insert            (99)
    93 .. 94            + 11                                     (103)
    95 .. 98            + 13                                (106, 107)
    99                  + 14        the count's increment        (112)
    100 .. 131          + 18        the remainder left, its test,
                                    the call for another pass, the
                                    jump                  (114 .. 117)
    132 .. 202          + 22        after the pick's new head's
                                    `qprev` and `qof[next] = 0`
                                                        (150 .. 153)
    203 .. 205          + 23        the finish's insert          (225)
    206 .. 207          + 24                                     (229)
    208 .. 223          + 26                                (232, 233)

The pcs the modules on whole.lean name, here: the two `choose "more"`
21 and 68 (were 21, 64); its branch 22; the arrival's enqueue 32 to
62, its lock section 40 to 60; the push 63 to 66, its exchange 65;
the drain 70 to 117, its exchanges 70 (the remainder's) and 72 (the
list's), its loop 76 to 113, its lock section 89 to 109, the
remainder's store 114, the call for another pass 116;
`choose "nc"` 118; the pick's loop 127 to 167, its lock section 130
to 158, the scan 136 to 147, the pop 149, the claim 156; the slice's
stores 178 and 191; the switch 192 and ENTRY 193; the finish 193 to
248, its lock section 215 to 235; the loop's back edge 248.
-/

set_option warningAsError true

namespace Scheduler.Whole3
open Model
open Scheduler.Whole (Stmt.ren Stmt.recall renE renP pushR wheadOf wnextOf)

/-! ## The bodies -/

def enqueueR : Stmt := Stmt.ren renE id Scheduler.RunQueue2.enqueue

/-- The pop of this loop: scheduler/runqueue2.lean's `take` made
able to stop at a limit, as the kernel's does since Linear PEB-726
(scheduler/runqueue3.lean, `take`: levels 0 to `lw`). This loop has
no levels of its own to compute a limit from (an enqueue's level is
chosen), so the limit is chosen too, any of the four, in the place
of the second family's `t = THREAD_NONE` before the scan: no pc of
this program moved. That store is dead here: the scan always looks
at level 0 and loads `t`. With every choice the last level this is
the second family's pop; with any other it is what a pass of the
loop the kernel runs does when the thread it would take the CPU
from stays runnable, and that loop refines this one
(scheduler/whole4_r.lean). -/
def takeL : Stmt := Scheduler.RunQueue2.seqs [
  .assign "p" (.lit 0),
  .choose "lw" (.lit Scheduler.RunQueue2.NPRIO),
  .«while» (.and (.lt (.var "p") (.lit Scheduler.RunQueue2.NPRIO))
                 (.lt (.var "p") (.add (.var "lw") (.lit 1))))
    (Scheduler.RunQueue2.seqs [
      .assign "i" (Scheduler.RunQueue2.idx (.var "q") (.var "p")),
      .load "t" (Scheduler.RunQueue2.qheadAt (.var "i")),
      .ite (.ne (.var "t") Scheduler.RunQueue2.cNONE)
        (.seq (.assign "lvl" (.var "p")) (.assign "p" (.lit Scheduler.RunQueue2.NPRIO)))
        (.assign "p" (.add (.var "p") (.lit 1)))]),
  .ite (.ne (.var "t") Scheduler.RunQueue2.cNONE)
    (Scheduler.RunQueue2.seqs [
      .load "nx" (Scheduler.RunQueue2.qnextOf (.var "t")),
      .store (Scheduler.RunQueue2.qheadAt (.var "i")) (.var "nx"),
      .ite (.ne (.var "nx") Scheduler.RunQueue2.cNONE)
        (.store (Scheduler.RunQueue2.qprevOf (.var "nx")) Scheduler.RunQueue2.cNONE) .skip,
      .store (Scheduler.RunQueue2.qofOf (.var "t")) (.lit 0)])
    .skip]

/-- The pick with that pop: the second family's, word for word,
around it. -/
def pickL : Stmt := Scheduler.RunQueue2.seqs [
  .call "corelock_acquire(RQ_LOCK(q))" Scheduler.RunQueue2.acquire,
  .call "t = runqueue_take(q, lw)" takeL,
  .ite (.ne (.var "t") Scheduler.RunQueue2.cNONE)
    (.cas "old" (Scheduler.RunQueue2.stateOf (.var "t"))
      (.lit Scheduler.RunQueue2.RUNNABLE) (.lit Scheduler.RunQueue2.RUNNING))
    .skip,
  .call "corelock_release(RQ_LOCK(q))" Scheduler.RunQueue2.release]

def pickR : Stmt := Stmt.ren renP id pickL

/-- `sched_enqueue_home(x)`: the trusted glue's choice of queue and
level (scheduler/sched.c), then the real enqueue. -/
def enqueueHome (x : String) : Stmt :=
  .seq (.assign "et" (.var x))
  (.seq (.choose "ep" (.lit Scheduler.RunQueue2.NPRIO))
  (.seq (.choose "pin" (.lit 2))
  (.seq (.ite (.eq (.var "pin") (.lit 1))
          (.assign "eq" (.add .cpu Scheduler.Loop.cMAXCPUS))
          (.assign "eq" .cpu))
        enqueueR)))

/-- The remainder's word: the heads' array at the CPU's index plus
MAX_CPUS. -/
def wrestOf : Ref := Ref.at "whead" (.add .cpu Scheduler.Loop.cMAXCPUS)

/-- scheduler/wakebatch.lean's drain with the enqueue a parameter: the
remainder found is `wr`, the chain's cursor `wc`, the link read `wn`
and the count `wi` here. -/
def drainWith (enq : Stmt) : Stmt :=
  .seq (.xchg "wr" wrestOf Scheduler.WakeList.cNONE)
  (.seq (.ite (.eq (.var "wr") Scheduler.WakeList.cNONE)
          (.xchg "wc" (wheadOf .cpu) Scheduler.WakeList.cNONE) (.assign "wc" (.var "wr")))
  (.seq (.assign "wi" (.lit 0))
  (.seq (.«while» (.and (.ne (.var "wc") Scheduler.WakeList.cNONE)
                        (.lt (.var "wi") Scheduler.WakeBatch.cBATCH))
         (.seq (.load "wn" (wnextOf (.var "wc")))
         (.seq (.«while» (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" Scheduler.WakeList.PENDING))
                 (.load "wn" (wnextOf (.var "wc"))))
         (.seq (.call "sched_enqueue_home(cur)" enq)
         (.seq (.assign "wc" (.var "wn"))
               (.assign "wi" (.add (.var "wi") (.lit 1))))))))
  (.seq (.xchg "_" wrestOf (.var "wc"))
        (.ite (.or (.ne (.var "wc") Scheduler.WakeList.cNONE)
                   (.ne (.var "wr") Scheduler.WakeList.cNONE))
          (.prim "wakelist_rearm") .skip)))))

def renD : String → String
  | "cur" => "wc" | "nxt" => "wn" | "rst" => "wr" | "cnt" => "wi" | x => x

/-- The drain is wakebatch.lean's, its state store the abstract
enqueue. -/
theorem drain_is :
    drainWith (.store (Scheduler.WakeList.stateOf (.var "wc")) (.lit Scheduler.WakeList.RUNNABLE)) =
      Stmt.ren renD Scheduler.Whole.renWW Scheduler.WakeBatch.drain := rfl

def drainR : Stmt := drainWith (enqueueHome "wc")

/-- How an arrival ends (scheduler/whole.lean, `arrive`): enqueued
here, or pushed onto CPU `d`'s wake list. -/
def arrive : Stmt :=
  .seq (.choose "kind" (.lit 2))
       (.ite (.eq (.var "kind") (.lit 0)) (enqueueHome "t")
         (.seq (.choose "d" (.lit Scheduler.Loop.NCPU)) (.call "wakelist_push(t, d)" pushR)))

/-- The real bodies, by the call's text (scheduler/whole.lean,
`bodies`). -/
def bodies (txt : String) (b : Stmt) : Stmt :=
  if txt = "next = sched_pick(q, lw)" then pickR
  else if txt = "sched_enqueue_home(t)" then arrive
  else if txt = "sched_enqueue_home(p)" then enqueueHome "p"
  else if txt = "wakelist_drain()" then .seq b drainR
  else b

/-- ENTRY: the pc of the instruction after the switch, where a new
context begins; `entry_is` below fixes it against the listing. -/
def ENTRY : Nat := 193

/-- What every CPU in the proof runs: loop.lean's test, the real
bodies in its calls. -/
def test : Stmt :=
  .seq Scheduler.Loop.initCpu
    (.«while» .tt (Stmt.recall bodies (Scheduler.Loop.body ENTRY)))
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
    .br .tt 249,   -- 6
    .choose "op" (.lit 2),   -- 7
    .assign "st" (.lit 1),   -- 8
    .br (.eq (.var "op") (.lit 1)) 17,   -- 9
    .load "idl" (Ref.at "idle" .cpu),   -- 10
    .br (.eq (.var "self") (.var "idl")) 13,   -- 11
    .jmp 16,   -- 12
    .assign "st" (.lit 2),   -- 13
    .choose "sq" (.lit 3),   -- 14
    .store (Ref.at "blk" .cpu) (.var "sq"),   -- 15
    .jmp 17,   -- 16
    .assign "me" .cpu,   -- 17
    .store (Ref.at "pcount" (.var "me")) (.lit 1),   -- 18
    .load "cur" (Ref.at "current" (.var "me")),   -- 19
    .load "idl" (Ref.at "idle" (.var "me")),   -- 20
    .choose "more" (.lit 2),   -- 21
    .br (.eq (.var "more") (.lit 1)) 70,   -- 22
    .choose "t" (.lit 8),   -- 23
    .assign "t" (.add (.var "t") (.lit 5)),   -- 24
    .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 25
    .br (.eq (.var "old") (.lit 0)) 68,   -- 26
    .assign "fresh" (.lit 1),   -- 27
    .ctxinit (.var "t") 193,   -- 28
    .assign "fresh" (.lit 0),   -- 29
    .choose "kind" (.lit 2),   -- 30
    .br (.eq (.var "kind") (.lit 0)) 63,   -- 31
    .assign "et" (.var "t"),   -- 32
    .choose "ep" (.lit 4),   -- 33
    .choose "pin" (.lit 2),   -- 34
    .br (.eq (.var "pin") (.lit 1)) 38,   -- 35
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 36
    .jmp 39,   -- 37
    .assign "eq" .cpu,   -- 38
    .prim "preempt_disable",   -- 39
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 40
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 41
    .br (.ne (.var "es") (.var "ek")) 46,   -- 42
    .prim "pause",   -- 43
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 44
    .jmp 42,   -- 45
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 46
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 47
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 48
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 53,   -- 49
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 50
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 51
    .jmp 56,   -- 52
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 53
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 54
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 55
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 56
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 57
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 58
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 59
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 60
    .prim "preempt_enable",   -- 61
    .jmp 67,   -- 62
    .choose "d" (.lit 4),   -- 63
    .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 64
    .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 65
    .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 66
    .jmp 68,   -- 67
    .choose "more" (.lit 2),   -- 68
    .jmp 22,   -- 69
    .xchg "wr" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.sym "THREAD_NONE" 0),   -- 70
    .br (.eq (.var "wr") (.sym "THREAD_NONE" 0)) 74,   -- 71
    .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 72
    .jmp 75,   -- 73
    .assign "wc" (.var "wr"),   -- 74
    .assign "wi" (.lit 0),   -- 75
    .br (.and (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.lt (.var "wi") (.sym "DRAIN_BATCH" 2))) 114,   -- 76
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 77
    .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 81,   -- 78
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 79
    .jmp 78,   -- 80
    .assign "et" (.var "wc"),   -- 81
    .choose "ep" (.lit 4),   -- 82
    .choose "pin" (.lit 2),   -- 83
    .br (.eq (.var "pin") (.lit 1)) 87,   -- 84
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 85
    .jmp 88,   -- 86
    .assign "eq" .cpu,   -- 87
    .prim "preempt_disable",   -- 88
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 89
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 90
    .br (.ne (.var "es") (.var "ek")) 95,   -- 91
    .prim "pause",   -- 92
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 93
    .jmp 91,   -- 94
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 95
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 96
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 97
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 102,   -- 98
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 99
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 100
    .jmp 105,   -- 101
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 102
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 103
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 104
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 105
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 106
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 107
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 108
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 109
    .prim "preempt_enable",   -- 110
    .assign "wc" (.var "wn"),   -- 111
    .assign "wi" (.add (.var "wi") (.lit 1)),   -- 112
    .jmp 76,   -- 113
    .xchg "_" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.var "wc"),   -- 114
    .br (.or (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.ne (.var "wr") (.sym "THREAD_NONE" 0))) 118,   -- 115
    .prim "wakelist_rearm",   -- 116
    .jmp 118,   -- 117
    .choose "nc" (.lit 5),   -- 118
    .assign "lim" (.lit 2),   -- 119
    .br (.eq (.var "cur") (.var "idl")) 123,   -- 120
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 121
    .jmp 123,   -- 122
    .assign "next" (.sym "THREAD_NONE" 0),   -- 123
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 124
    .assign "off" (.lit 1),   -- 125
    .assign "rnd" (.lit 0),   -- 126
    .br (.lt (.var "rnd") (.var "lim")) 168,   -- 127
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 161,   -- 128
    .prim "preempt_disable",   -- 129
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 130
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 131
    .br (.ne (.var "ps") (.var "pk")) 136,   -- 132
    .prim "pause",   -- 133
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 134
    .jmp 132,   -- 135
    .assign "pp" (.lit 0),   -- 136
    .choose "lw" (.lit 4),   -- 137
    .br (.and (.lt (.var "pp") (.lit 4)) (.lt (.var "pp") (.add (.var "lw") (.lit 1)))) 147,   -- 138
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 139
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 140
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 145,   -- 141
    .assign "lvl" (.var "pp"),   -- 142
    .assign "pp" (.lit 4),   -- 143
    .jmp 146,   -- 144
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 145
    .jmp 138,   -- 146
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 155,   -- 147
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 148
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 149
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 153,   -- 150
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 151
    .jmp 153,   -- 152
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 153
    .jmp 155,   -- 154
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 158,   -- 155
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 156
    .jmp 158,   -- 157
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 158
    .prim "preempt_enable",   -- 159
    .jmp 161,   -- 160
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 161
    .br (.eq (.var "rnd") (.lit 1)) 165,   -- 162
    .assign "q" (.var "me"),   -- 163
    .jmp 167,   -- 164
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 165
    .assign "off" (.add (.var "off") (.lit 1)),   -- 166
    .jmp 127,   -- 167
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 185,   -- 168
    .assign "keep" (.lit 0),   -- 169
    .br (.eq (.var "cur") (.var "idl")) 173,   -- 170
    .assign "keep" (.lit 1),   -- 171
    .jmp 173,   -- 172
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 176,   -- 173
    .assign "keep" (.lit 1),   -- 174
    .jmp 176,   -- 175
    .br (.eq (.var "keep") (.lit 1)) 182,   -- 176
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 177
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 178
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 179
    .assign "dosw" (.lit 0),   -- 180
    .jmp 184,   -- 181
    .assign "next" (.var "idl"),   -- 182
    .assign "dosw" (.lit 1),   -- 183
    .jmp 186,   -- 184
    .assign "dosw" (.lit 1),   -- 185
    .br (.eq (.var "dosw") (.lit 1)) 248,   -- 186
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 187
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 188
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 189
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 190
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 191
    .switch (.var "cur") (.var "next"),   -- 192
    .br (.eq (.var "fresh") (.lit 1)) 197,   -- 193
    .assign "self" (.var "t"),   -- 194
    .assign "fresh" (.lit 0),   -- 195
    .jmp 197,   -- 196
    .assign "me" .cpu,   -- 197
    .load "p" (Ref.at "prev" (.var "me")),   -- 198
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 199
    .load "n" (Ref.at "next" (.var "me")),   -- 200
    .load "idl" (Ref.at "idle" (.var "me")),   -- 201
    .br (.eq (.var "p") (.var "idl")) 205,   -- 202
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 203
    .jmp 246,   -- 204
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 238,   -- 205
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 206
    .assign "et" (.var "p"),   -- 207
    .choose "ep" (.lit 4),   -- 208
    .choose "pin" (.lit 2),   -- 209
    .br (.eq (.var "pin") (.lit 1)) 213,   -- 210
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 211
    .jmp 214,   -- 212
    .assign "eq" .cpu,   -- 213
    .prim "preempt_disable",   -- 214
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 215
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 216
    .br (.ne (.var "es") (.var "ek")) 221,   -- 217
    .prim "pause",   -- 218
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 219
    .jmp 217,   -- 220
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 221
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 222
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 223
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 228,   -- 224
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 225
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 226
    .jmp 231,   -- 227
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 228
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 229
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 230
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 231
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 232
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 233
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 234
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 235
    .prim "preempt_enable",   -- 236
    .jmp 246,   -- 237
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 238
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 239
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 240
    .load "lk" (Ref.at "blk" (.var "me")),   -- 241
    .br (.ne (.var "lk") (.lit 0)) 246,   -- 242
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 243
    .prim "sq_serve",   -- 244
    .jmp 246,   -- 245
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 246
    .jmp 248,   -- 247
    .jmp 6   -- 248
  ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 249 := by decide

set_option maxRecDepth 100000 in
/-- The switch is the instruction before ENTRY. -/
theorem entry_is : prog[ENTRY - 1]? = some (.switch (.var "cur") (.var "next")) := by decide

/-! ## The table of pcs -/

/-- The pcs of whole.lean's program before which this program has one
instruction more, each as often as it has. -/
def grown : List Nat :=
  [50, 53, 55, 55, 66, 66, 67, 67, 67, 90, 93, 95, 95, 99, 100, 100, 100, 100, 132, 132, 132, 132,
   203, 206, 208, 208]

/-- Where whole.lean's pc `p` is in this program. -/
def old2new (p : Nat) : Nat := p + (grown.filter (· ≤ p)).length

/-- The instructions this program has and whole.lean's has not: the
stores of `qprev`, `qlv` and `qof`, the branch and jump around the
pick's store of the new head's `qprev`, and the drain's batches (the
remainder's exchange and test, the two arms' ends, the count's zero
and increment, the remainder left, its test, the call for another
pass and its jump). -/
def fresh : List Nat :=
  [50, 54, 57, 58, 70, 71, 73, 74, 75, 99, 103, 106, 107, 112, 114, 115, 116, 117, 150, 151, 152,
   153, 225, 229, 232, 233]

/-- The rest of this program is `fresh`: a pc is `old2new` of one of
whole.lean's, or new, and not both. -/
theorem fresh_is : ∀ p, p < 249 → (p ∈ fresh ↔ ∀ o, o < 223 → old2new o ≠ p) := by decide +kernel

/-- The map keeps order, so a range of whole.lean's pcs is a range
here. -/
theorem old2new_mono : ∀ p, p < 223 → old2new p < old2new (p + 1) := by decide +kernel

end Scheduler.Whole3
