-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3
import scheduler.runqueue3

/-!
# Scheduler loop with the under-lock priority scan (G8p)

The enqueue of a local arrival, a wake-list trip and a yielding thread
in finish all inline the emitted RunQueue3.enqueue. The scan's cursor
is private to the callee: the caller already uses `sq` for a sleep queue.
A successful arrival may initialize the thread at any valid base level,
as in RunQueue3's test. Finish and the batched drain read that same base.

# The pick limited by level (Linear PEB-726)

Between the drain and the selection the pass computes `lw`, the worst
level it may pick at (RunQueue3.limit, pcs 142 to 156): the level NOW,
by its base and its lending counts, of the thread it would take the
CPU from, when that thread stays runnable (the pass was entered with
SCHED_YIELD) and is not the idle thread; else the last level, no
limit. Every pick of the pass scans the levels 0 to `lw` only
(RunQueue3.take). So a pass never hands the CPU of a thread that
stays runnable to a thread of a worse level; a thread of its own
level queued there is still picked, as if the outgoing thread had
been queued behind it first. The 15 instructions moved every pc from
142 up by 15 (299 instructions; ENTRY 232, was 217);
scheduler/whole4_shift.py is the map this family was ported by.
-/

set_option warningAsError true

namespace Scheduler.Whole4
open Model
open Scheduler.Whole (Stmt.ren Stmt.recall renE pushR)

def enqueueLocal : String → String
  | "sq" => "esq" | "bs" => "ebs" | "bk" => "ebk" | "ln" => "eln"
  | x => renE x

def enqueueHome (x : String) : Stmt :=
  RunQueue3.seqs [
    .assign "et" (.var x),
    .choose "pin" (.lit 2),
    .ite (.eq (.var "pin") (.lit 1))
      (.assign "eq" (.add .cpu Loop.cMAXCPUS)) (.assign "eq" .cpu),
    Stmt.ren enqueueLocal id RunQueue3.enqueue]

def arrive : Stmt :=
  RunQueue3.seqs [
    .choose "bp" (.lit RunQueue3.NPRIO),
    .store (RunQueue3.prioOf (.var "t")) (.var "bp"),
    .choose "kind" (.lit 2),
    .ite (.eq (.var "kind") (.lit 0)) (enqueueHome "t")
      (.seq (.choose "d" (.lit Loop.NCPU)) (.call "wakelist_push(t, d)" pushR))]

/-- The pick the kernel runs: scheduler/runqueue3.lean's, which takes
no worse a level than `lw`, in the loop's names. -/
def pickR : Stmt := Stmt.ren Scheduler.Whole.renP id RunQueue3.pick

def bodies (txt : String) (b : Stmt) : Stmt :=
  if txt = "next = sched_pick(q, lw)" then pickR
  else if txt = "lw = sched_pick_limit(cur, idl, st)" then RunQueue3.limit
  else if txt = "sched_enqueue_home(t)" then arrive
  else if txt = "sched_enqueue_home(p)" then enqueueHome "p"
  else if txt = "wakelist_drain()" then .seq b (Whole3.drainWith (enqueueHome "wc"))
  else b

def test (entry : Nat) : Stmt :=
  .seq Loop.initCpu (.«while» .tt (Stmt.recall bodies (Loop.body entry)))

def ENTRY : Nat := 232
def prog : List Instr := compile (test ENTRY) 0

set_option maxRecDepth 16000

/-- The compiled program, for instruction checks and the simulator. -/
def progL : List Instr :=
  [
    .assign "me" .cpu,   -- 0
    .assign "self" (.add .cpu (.lit 1)),   -- 1
    .assign "fresh" (.lit 0),   -- 2
    .store (Ref.at "state" (.var "self")) (.lit 1),   -- 3
    .store (Ref.at "current" (.var "me")) (.var "self"),   -- 4
    .store (Ref.at "idle" (.var "me")) (.var "self"),   -- 5
    .br .tt 299,   -- 6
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
    .br (.eq (.var "more") (.lit 1)) 83,   -- 22
    .choose "t" (.lit 8),   -- 23
    .assign "t" (.add (.var "t") (.lit 5)),   -- 24
    .cas "old" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 25
    .br (.eq (.var "old") (.lit 0)) 81,   -- 26
    .assign "fresh" (.lit 1),   -- 27
    .ctxinit (.var "t") 232,   -- 28
    .assign "fresh" (.lit 0),   -- 29
    .choose "bp" (.lit 4),   -- 30
    .store (Ref.at "prio" (.var "t")) (.var "bp"),   -- 31
    .choose "kind" (.lit 2),   -- 32
    .br (.eq (.var "kind") (.lit 0)) 76,   -- 33
    .assign "et" (.var "t"),   -- 34
    .choose "pin" (.lit 2),   -- 35
    .br (.eq (.var "pin") (.lit 1)) 39,   -- 36
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 37
    .jmp 40,   -- 38
    .assign "eq" .cpu,   -- 39
    .prim "preempt_disable",   -- 40
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 41
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 42
    .br (.ne (.var "es") (.var "ek")) 47,   -- 43
    .prim "pause",   -- 44
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 45
    .jmp 43,   -- 46
    .xchg "_" (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 47
    .load "ebs" (Ref.at "prio" (.var "et")),   -- 48
    .assign "esq" (.lit 0),   -- 49
    .br (.lt (.var "esq") (.var "ebs")) 59,   -- 50
    .load "ebk" (Ref.at "back" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),   -- 51
    .load "eln" (Ref.at "lent" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),   -- 52
    .br (.ne (.var "ebk") (.var "eln")) 57,   -- 53
    .assign "ep" (.var "esq"),   -- 54
    .jmp 60,   -- 55
    .jmp 57,   -- 56
    .assign "esq" (.add (.var "esq") (.lit 1)),   -- 57
    .jmp 50,   -- 58
    .assign "ep" (.var "ebs"),   -- 59
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 60
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 61
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 62
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 67,   -- 63
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 64
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 65
    .jmp 70,   -- 66
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 67
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 68
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 69
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 70
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 71
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 72
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 73
    .prim "preempt_enable",   -- 74
    .jmp 80,   -- 75
    .choose "d" (.lit 4),   -- 76
    .store (Ref.at "wnext" (.var "t")) (.sym "WAKE_LINK_PENDING" 65),   -- 77
    .xchg "wp" (Ref.at "whead" (.var "d")) (.var "t"),   -- 78
    .store (Ref.at "wnext" (.var "t")) (.var "wp"),   -- 79
    .jmp 81,   -- 80
    .choose "more" (.lit 2),   -- 81
    .jmp 22,   -- 82
    .xchg "wr" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.sym "THREAD_NONE" 0),   -- 83
    .br (.eq (.var "wr") (.sym "THREAD_NONE" 0)) 87,   -- 84
    .xchg "wc" (Ref.at "whead" .cpu) (.sym "THREAD_NONE" 0),   -- 85
    .jmp 88,   -- 86
    .assign "wc" (.var "wr"),   -- 87
    .assign "wi" (.lit 0),   -- 88
    .br (.and (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.lt (.var "wi") (.sym "DRAIN_BATCH" 2))) 138,   -- 89
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 90
    .br (.eq (.var "wn") (.sym "WAKE_LINK_PENDING" 65)) 94,   -- 91
    .load "wn" (Ref.at "wnext" (.var "wc")),   -- 92
    .jmp 91,   -- 93
    .assign "et" (.var "wc"),   -- 94
    .choose "pin" (.lit 2),   -- 95
    .br (.eq (.var "pin") (.lit 1)) 99,   -- 96
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 97
    .jmp 100,   -- 98
    .assign "eq" .cpu,   -- 99
    .prim "preempt_disable",   -- 100
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 101
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 102
    .br (.ne (.var "es") (.var "ek")) 107,   -- 103
    .prim "pause",   -- 104
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 105
    .jmp 103,   -- 106
    .xchg "_" (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 107
    .load "ebs" (Ref.at "prio" (.var "et")),   -- 108
    .assign "esq" (.lit 0),   -- 109
    .br (.lt (.var "esq") (.var "ebs")) 119,   -- 110
    .load "ebk" (Ref.at "back" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),   -- 111
    .load "eln" (Ref.at "lent" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),   -- 112
    .br (.ne (.var "ebk") (.var "eln")) 117,   -- 113
    .assign "ep" (.var "esq"),   -- 114
    .jmp 120,   -- 115
    .jmp 117,   -- 116
    .assign "esq" (.add (.var "esq") (.lit 1)),   -- 117
    .jmp 110,   -- 118
    .assign "ep" (.var "ebs"),   -- 119
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 120
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 121
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 122
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 127,   -- 123
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 124
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 125
    .jmp 130,   -- 126
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 127
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 128
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 129
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 130
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 131
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 132
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 133
    .prim "preempt_enable",   -- 134
    .assign "wc" (.var "wn"),   -- 135
    .assign "wi" (.add (.var "wi") (.lit 1)),   -- 136
    .jmp 89,   -- 137
    .xchg "_" (Ref.at "whead" (.add .cpu (.sym "MAX_CPUS" 8))) (.var "wc"),   -- 138
    .br (.or (.ne (.var "wc") (.sym "THREAD_NONE" 0)) (.ne (.var "wr") (.sym "THREAD_NONE" 0))) 142,   -- 139
    .prim "wakelist_rearm",   -- 140
    .jmp 142,   -- 141
    .assign "lw" (.sub (.sym "NPRIO" 4) (.lit 1)),   -- 142
    .br (.and (.ne (.var "cur") (.var "idl")) (.eq (.var "st") (.sym "SCHED_YIELD" 1))) 157,   -- 143
    .load "lbs" (Ref.at "prio" (.var "cur")),   -- 144
    .assign "lsq" (.lit 0),   -- 145
    .br (.lt (.var "lsq") (.var "lbs")) 155,   -- 146
    .load "lbk" (Ref.at "back" (.add (.mul (.var "cur") (.lit 4)) (.var "lsq"))),   -- 147
    .load "lln" (Ref.at "lent" (.add (.mul (.var "cur") (.lit 4)) (.var "lsq"))),   -- 148
    .br (.ne (.var "lbk") (.var "lln")) 153,   -- 149
    .assign "lw" (.var "lsq"),   -- 150
    .jmp 156,   -- 151
    .jmp 153,   -- 152
    .assign "lsq" (.add (.var "lsq") (.lit 1)),   -- 153
    .jmp 146,   -- 154
    .assign "lw" (.var "lbs"),   -- 155
    .jmp 157,   -- 156
    .choose "nc" (.lit 5),   -- 157
    .assign "lim" (.lit 2),   -- 158
    .br (.eq (.var "cur") (.var "idl")) 162,   -- 159
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 160
    .jmp 162,   -- 161
    .assign "next" (.sym "THREAD_NONE" 0),   -- 162
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 163
    .assign "off" (.lit 1),   -- 164
    .assign "rnd" (.lit 0),   -- 165
    .br (.lt (.var "rnd") (.var "lim")) 207,   -- 166
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 200,   -- 167
    .prim "preempt_disable",   -- 168
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 169
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 170
    .br (.ne (.var "ps") (.var "pk")) 175,   -- 171
    .prim "pause",   -- 172
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 173
    .jmp 171,   -- 174
    .assign "pp" (.lit 0),   -- 175
    .assign "next" (.sym "THREAD_NONE" 0),   -- 176
    .br (.and (.lt (.var "pp") (.lit 4)) (.lt (.var "pp") (.add (.var "lw") (.lit 1)))) 186,   -- 177
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 178
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 179
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 184,   -- 180
    .assign "lvl" (.var "pp"),   -- 181
    .assign "pp" (.lit 4),   -- 182
    .jmp 185,   -- 183
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 184
    .jmp 177,   -- 185
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 194,   -- 186
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 187
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 188
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 192,   -- 189
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 190
    .jmp 192,   -- 191
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 192
    .jmp 194,   -- 193
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 197,   -- 194
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 195
    .jmp 197,   -- 196
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 197
    .prim "preempt_enable",   -- 198
    .jmp 200,   -- 199
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 200
    .br (.eq (.var "rnd") (.lit 1)) 204,   -- 201
    .assign "q" (.var "me"),   -- 202
    .jmp 206,   -- 203
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 204
    .assign "off" (.add (.var "off") (.lit 1)),   -- 205
    .jmp 166,   -- 206
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 224,   -- 207
    .assign "keep" (.lit 0),   -- 208
    .br (.eq (.var "cur") (.var "idl")) 212,   -- 209
    .assign "keep" (.lit 1),   -- 210
    .jmp 212,   -- 211
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 215,   -- 212
    .assign "keep" (.lit 1),   -- 213
    .jmp 215,   -- 214
    .br (.eq (.var "keep") (.lit 1)) 221,   -- 215
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 216
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 217
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 218
    .assign "dosw" (.lit 0),   -- 219
    .jmp 223,   -- 220
    .assign "next" (.var "idl"),   -- 221
    .assign "dosw" (.lit 1),   -- 222
    .jmp 225,   -- 223
    .assign "dosw" (.lit 1),   -- 224
    .br (.eq (.var "dosw") (.lit 1)) 298,   -- 225
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 226
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 227
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 228
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 229
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 230
    .switch (.var "cur") (.var "next"),   -- 231
    .br (.eq (.var "fresh") (.lit 1)) 236,   -- 232
    .assign "self" (.var "t"),   -- 233
    .assign "fresh" (.lit 0),   -- 234
    .jmp 236,   -- 235
    .assign "me" .cpu,   -- 236
    .load "p" (Ref.at "prev" (.var "me")),   -- 237
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 238
    .load "n" (Ref.at "next" (.var "me")),   -- 239
    .load "idl" (Ref.at "idle" (.var "me")),   -- 240
    .br (.eq (.var "p") (.var "idl")) 244,   -- 241
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 242
    .jmp 296,   -- 243
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 288,   -- 244
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 245
    .assign "et" (.var "p"),   -- 246
    .choose "pin" (.lit 2),   -- 247
    .br (.eq (.var "pin") (.lit 1)) 251,   -- 248
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 249
    .jmp 252,   -- 250
    .assign "eq" .cpu,   -- 251
    .prim "preempt_disable",   -- 252
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 253
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 254
    .br (.ne (.var "es") (.var "ek")) 259,   -- 255
    .prim "pause",   -- 256
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 257
    .jmp 255,   -- 258
    .xchg "_" (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 259
    .load "ebs" (Ref.at "prio" (.var "et")),   -- 260
    .assign "esq" (.lit 0),   -- 261
    .br (.lt (.var "esq") (.var "ebs")) 271,   -- 262
    .load "ebk" (Ref.at "back" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),   -- 263
    .load "eln" (Ref.at "lent" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),   -- 264
    .br (.ne (.var "ebk") (.var "eln")) 269,   -- 265
    .assign "ep" (.var "esq"),   -- 266
    .jmp 272,   -- 267
    .jmp 269,   -- 268
    .assign "esq" (.add (.var "esq") (.lit 1)),   -- 269
    .jmp 262,   -- 270
    .assign "ep" (.var "ebs"),   -- 271
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 272
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 273
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 274
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 279,   -- 275
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 276
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 277
    .jmp 282,   -- 278
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 279
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 280
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 281
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 282
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 283
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 284
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 285
    .prim "preempt_enable",   -- 286
    .jmp 296,   -- 287
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 288
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 289
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 290
    .load "lk" (Ref.at "blk" (.var "me")),   -- 291
    .br (.ne (.var "lk") (.lit 0)) 296,   -- 292
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 293
    .prim "sq_serve",   -- 294
    .jmp 296,   -- 295
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 296
    .jmp 298,   -- 297
    .jmp 6   -- 298
  ]

theorem prog_eq : prog = progL := by decide

theorem entry_is : prog[ENTRY - 1]? = some (.switch (.var "cur") (.var "next")) ∧
    prog[28]? = some (.ctxinit (.var "t") ENTRY) := by decide

end Scheduler.Whole4
