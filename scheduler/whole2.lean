-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole
import scheduler.runqueue2

/-!
# scheduler/whole2.lean

The scheduler loop with the real bodies in its calls, over the run
queue with doubly linked lists (scheduler/runqueue2.lean). The second
family beside scheduler/whole.lean, which stays until the modules
built on it have moved here (PLAN.md, "In flight": expand, port,
contract). The program and the table of pcs only; the invariants, the
simulation, the theorems and the bounds are owed, in modules beside
this one, as runqueue2's invariant is stated.

The program is whole.lean's with two bodies changed and nothing else:

* `sched_pick(q)` is scheduler/runqueue2.lean's `pick`: after the pop
  it clears the new head's `qprev` and the taken thread's `qof`.
* `sched_enqueue_home(t)` is scheduler/runqueue2.lean's `enqueue`: the
  insert stores `qprev` beside each link, and `qlv` and `qof` after
  the tail.

The renamings, the drain, the push, the arrival's two ends and the
replacement of the loop's calls are whole.lean's own definitions, used
here, not restated. `sched_requeue` is not in this program: the loop
does not call it; its caller is the turnstile's (PLAN.md, "Lending",
(d)). So what this family proves is of the loop with no requeue
beside it. A requeue writes a queue's list words under that queue's
lock, as an enqueue and a pick do, and scheduler/runqueue2.lean's own
test runs the three together; that the loop's theorems stand with a
requeue beside the loop is argued from that and proved by no module
(PLAN.md).

## The table of pcs, whole.lean's to this program's

Every instruction of whole.lean's program is in this one, in order,
its jump targets moved with it (`table`); sixteen instructions are
new (`fresh`, `fresh_is`). `old2new` is the map. In words:

    whole.lean          here        what
    0 .. 49             same        to the first insert's branch
    50 .. 52            + 1         after `qprev[et] = NONE`      (50)
    53 .. 54            + 2         after `qprev[et] = el`        (54)
    55 .. 89            + 4         after `qlv`, `qof`        (57, 58)
    90 .. 92            + 5         the drain's insert            (94)
    93 .. 94            + 6                                       (98)
    95 .. 131           + 8                                 (101, 102)
    132 .. 202          + 12        after the pick's new head's
                                    `qprev` and `qof[next] = 0`
                                                        (140 .. 143)
    203 .. 205          + 13        the finish's insert          (215)
    206 .. 207          + 14                                     (219)
    208 .. 223          + 16                                (222, 223)

The pcs the modules on whole.lean name, here: the two `choose "more"`
21 and 68 (were 21, 64); its branch 22; the arrival's enqueue 32 to
62, its lock section 40 to 60; the push 63 to 66, its exchange 65;
the drain 70 to 107, its exchange 70, its lock section 84 to 104;
`choose "nc"` 108; the pick's loop 117 to 157, its lock section 120
to 148, the scan 126 to 137, the pop 139, the claim 146; the slice's
stores 168 and 181; the switch 182 and ENTRY 183; the finish 183 to
238, its lock section 205 to 225; the loop's back edge 238.
-/

set_option warningAsError true

namespace Scheduler.Whole2
open Model
open Scheduler.Whole (Stmt.ren Stmt.recall renE renP drainWith pushR)

/-! ## The bodies -/

def enqueueR : Stmt := Stmt.ren renE id Scheduler.RunQueue2.enqueue
def pickR : Stmt := Stmt.ren renP id Scheduler.RunQueue2.pick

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
  if txt = "next = sched_pick(q)" then pickR
  else if txt = "sched_enqueue_home(t)" then arrive
  else if txt = "sched_enqueue_home(p)" then enqueueHome "p"
  else if txt = "wakelist_drain()" then .seq b drainR
  else b

/-- ENTRY: the pc of the instruction after the switch, where a new
context begins; `entry_is` below fixes it against the listing. -/
def ENTRY : Nat := 183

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
    .br .tt 239,   -- 6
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
    .ctxinit (.var "t") 183,   -- 28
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
    .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 70
    .br (.ne (.var "wc") (.sym "THREAD_NONE" 0)) 108,   -- 71
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 72
    .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 76,   -- 73
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 74
    .jmp 73,   -- 75
    .assign "et" (.var "wc"),   -- 76
    .choose "ep" (.lit 4),   -- 77
    .choose "pin" (.lit 2),   -- 78
    .br (.eq (.var "pin") (.lit 1)) 82,   -- 79
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 80
    .jmp 83,   -- 81
    .assign "eq" .cpu,   -- 82
    .prim "preempt_disable",   -- 83
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 84
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 85
    .br (.ne (.var "es") (.var "ek")) 90,   -- 86
    .prim "pause",   -- 87
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 88
    .jmp 86,   -- 89
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 90
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 91
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 92
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 97,   -- 93
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 94
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 95
    .jmp 100,   -- 96
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 97
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 98
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 99
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 100
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 101
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 102
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 103
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 104
    .prim "preempt_enable",   -- 105
    .assign "wc" (.var "wn"),   -- 106
    .jmp 71,   -- 107
    .choose "nc" (.lit 5),   -- 108
    .assign "lim" (.lit 2),   -- 109
    .br (.eq (.var "cur") (.var "idl")) 113,   -- 110
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 111
    .jmp 113,   -- 112
    .assign "next" (.sym "THREAD_NONE" 0),   -- 113
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 114
    .assign "off" (.lit 1),   -- 115
    .assign "rnd" (.lit 0),   -- 116
    .br (.lt (.var "rnd") (.var "lim")) 158,   -- 117
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 151,   -- 118
    .prim "preempt_disable",   -- 119
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 120
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 121
    .br (.ne (.var "ps") (.var "pk")) 126,   -- 122
    .prim "pause",   -- 123
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 124
    .jmp 122,   -- 125
    .assign "pp" (.lit 0),   -- 126
    .assign "next" (.sym "THREAD_NONE" 0),   -- 127
    .br (.lt (.var "pp") (.lit 4)) 137,   -- 128
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 129
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 130
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 135,   -- 131
    .assign "lvl" (.var "pp"),   -- 132
    .assign "pp" (.lit 4),   -- 133
    .jmp 136,   -- 134
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 135
    .jmp 128,   -- 136
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 145,   -- 137
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 138
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 139
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 143,   -- 140
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 141
    .jmp 143,   -- 142
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 143
    .jmp 145,   -- 144
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 148,   -- 145
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 146
    .jmp 148,   -- 147
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 148
    .prim "preempt_enable",   -- 149
    .jmp 151,   -- 150
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 151
    .br (.eq (.var "rnd") (.lit 1)) 155,   -- 152
    .assign "q" (.var "me"),   -- 153
    .jmp 157,   -- 154
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 155
    .assign "off" (.add (.var "off") (.lit 1)),   -- 156
    .jmp 117,   -- 157
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 175,   -- 158
    .assign "keep" (.lit 0),   -- 159
    .br (.eq (.var "cur") (.var "idl")) 163,   -- 160
    .assign "keep" (.lit 1),   -- 161
    .jmp 163,   -- 162
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 166,   -- 163
    .assign "keep" (.lit 1),   -- 164
    .jmp 166,   -- 165
    .br (.eq (.var "keep") (.lit 1)) 172,   -- 166
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 167
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 168
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 169
    .assign "dosw" (.lit 0),   -- 170
    .jmp 174,   -- 171
    .assign "next" (.var "idl"),   -- 172
    .assign "dosw" (.lit 1),   -- 173
    .jmp 176,   -- 174
    .assign "dosw" (.lit 1),   -- 175
    .br (.eq (.var "dosw") (.lit 1)) 238,   -- 176
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 177
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 178
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 179
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 180
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 181
    .switch (.var "cur") (.var "next"),   -- 182
    .br (.eq (.var "fresh") (.lit 1)) 187,   -- 183
    .assign "self" (.var "t"),   -- 184
    .assign "fresh" (.lit 0),   -- 185
    .jmp 187,   -- 186
    .assign "me" .cpu,   -- 187
    .load "p" (Ref.at "prev" (.var "me")),   -- 188
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 189
    .load "n" (Ref.at "next" (.var "me")),   -- 190
    .load "idl" (Ref.at "idle" (.var "me")),   -- 191
    .br (.eq (.var "p") (.var "idl")) 195,   -- 192
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 193
    .jmp 236,   -- 194
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 228,   -- 195
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 196
    .assign "et" (.var "p"),   -- 197
    .choose "ep" (.lit 4),   -- 198
    .choose "pin" (.lit 2),   -- 199
    .br (.eq (.var "pin") (.lit 1)) 203,   -- 200
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 201
    .jmp 204,   -- 202
    .assign "eq" .cpu,   -- 203
    .prim "preempt_disable",   -- 204
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 205
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 206
    .br (.ne (.var "es") (.var "ek")) 211,   -- 207
    .prim "pause",   -- 208
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 209
    .jmp 207,   -- 210
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 211
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 212
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 213
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 218,   -- 214
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 215
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 216
    .jmp 221,   -- 217
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 218
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 219
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 220
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 221
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 222
    .store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 223
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 224
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 225
    .prim "preempt_enable",   -- 226
    .jmp 236,   -- 227
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 228
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 229
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 230
    .load "lk" (Ref.at "blk" (.var "me")),   -- 231
    .br (.ne (.var "lk") (.lit 0)) 236,   -- 232
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 233
    .prim "sq_serve",   -- 234
    .jmp 236,   -- 235
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 236
    .jmp 238,   -- 237
    .jmp 6   -- 238
  ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 100000 in
theorem prog_length : prog.length = 239 := by decide

set_option maxRecDepth 100000 in
/-- The switch is the instruction before ENTRY. -/
theorem entry_is : prog[ENTRY - 1]? = some (.switch (.var "cur") (.var "next")) := by decide

/-! ## The table of pcs -/

/-- The pcs of whole.lean's program before which this program has one
instruction more, each as often as it has. -/
def grown : List Nat := [50, 53, 55, 55, 90, 93, 95, 95, 132, 132, 132, 132, 203, 206, 208, 208]

/-- Where whole.lean's pc `p` is in this program. -/
def old2new (p : Nat) : Nat := p + (grown.filter (· ≤ p)).length

/-- The instructions this program has and whole.lean's has not: the
stores of `qprev`, `qlv` and `qof`, and the branch and jump around
the pick's store of the new head's `qprev`. -/
def fresh : List Nat := [50, 54, 57, 58, 94, 98, 101, 102, 140, 141, 142, 143, 215, 219, 222, 223]

/-- An instruction with its targets moved. -/
def retarget (f : Nat → Nat) : Instr → Instr
  | .br c t => .br c (f t)
  | .jmp t => .jmp (f t)
  | .ctxinit t pc => .ctxinit t (f pc)
  | i => i

set_option maxRecDepth 100000 in
/-- Every instruction of whole.lean's program is in this one at
`old2new` of its pc, its targets moved by `old2new`. -/
theorem table : ∀ p, p < 223 →
    progL[old2new p]? = (Scheduler.Whole.progL[p]?).map (retarget old2new) := by decide +kernel

/-- The rest of this program is `fresh`: a pc is `old2new` of one of
whole.lean's, or new, and not both. -/
theorem fresh_is : ∀ p, p < 239 → (p ∈ fresh ↔ ∀ o, o < 223 → old2new o ≠ p) := by decide +kernel

/-- The map keeps order, so a range of whole.lean's pcs is a range
here. -/
theorem old2new_mono : ∀ p, p < 223 → old2new p < old2new (p + 1) := by decide +kernel

theorem entry_old : old2new Scheduler.Whole.ENTRY = ENTRY := by decide

end Scheduler.Whole2
