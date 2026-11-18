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

def bodies (txt : String) (b : Stmt) : Stmt :=
  if txt = "next = sched_pick(q)" then Whole3.pickR
  else if txt = "sched_enqueue_home(t)" then arrive
  else if txt = "sched_enqueue_home(p)" then enqueueHome "p"
  else if txt = "wakelist_drain()" then .seq b (Whole3.drainWith (enqueueHome "wc"))
  else b

def test (entry : Nat) : Stmt :=
  .seq Loop.initCpu (.«while» .tt (Stmt.recall bodies (Loop.body entry)))

def ENTRY : Nat := 217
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
    .br .tt 284,   -- 6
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
    .ctxinit (.var "t") 217,   -- 28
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
    .choose "nc" (.lit 5),   -- 142
    .assign "lim" (.lit 2),   -- 143
    .br (.eq (.var "cur") (.var "idl")) 147,   -- 144
    .assign "lim" (.add (.var "nc") (.lit 1)),   -- 145
    .jmp 147,   -- 146
    .assign "next" (.sym "THREAD_NONE" 0),   -- 147
    .assign "q" (.add (.var "me") (.sym "MAX_CPUS" 8)),   -- 148
    .assign "off" (.lit 1),   -- 149
    .assign "rnd" (.lit 0),   -- 150
    .br (.lt (.var "rnd") (.var "lim")) 192,   -- 151
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 185,   -- 152
    .prim "preempt_disable",   -- 153
    .fetchAdd "pk" (Ref.at "lk_next" (.var "q")) (.lit 1),   -- 154
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 155
    .br (.ne (.var "ps") (.var "pk")) 160,   -- 156
    .prim "pause",   -- 157
    .load "ps" (Ref.at "lk_owner" (.var "q")),   -- 158
    .jmp 156,   -- 159
    .assign "pp" (.lit 0),   -- 160
    .assign "next" (.sym "THREAD_NONE" 0),   -- 161
    .br (.lt (.var "pp") (.lit 4)) 171,   -- 162
    .assign "pi" (.add (.mul (.var "q") (.lit 4)) (.var "pp")),   -- 163
    .load "next" (Ref.at "qhead" (.var "pi")),   -- 164
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 169,   -- 165
    .assign "lvl" (.var "pp"),   -- 166
    .assign "pp" (.lit 4),   -- 167
    .jmp 170,   -- 168
    .assign "pp" (.add (.var "pp") (.lit 1)),   -- 169
    .jmp 162,   -- 170
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 179,   -- 171
    .load "nx" (Ref.at "qnext" (.var "next")),   -- 172
    .store (Ref.at "qhead" (.var "pi")) (.var "nx"),   -- 173
    .br (.ne (.var "nx") (.sym "THREAD_NONE" 0)) 177,   -- 174
    .store (Ref.at "qprev" (.var "nx")) (.sym "THREAD_NONE" 0),   -- 175
    .jmp 177,   -- 176
    .store (Ref.at "qof" (.var "next")) (.lit 0),   -- 177
    .jmp 179,   -- 178
    .br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 182,   -- 179
    .cas "old" (Ref.at "state" (.var "next")) (.lit 2) (.lit 1),   -- 180
    .jmp 182,   -- 181
    .fetchAdd "_" (Ref.at "lk_owner" (.var "q")) (.lit 1),   -- 182
    .prim "preempt_enable",   -- 183
    .jmp 185,   -- 184
    .assign "rnd" (.add (.var "rnd") (.lit 1)),   -- 185
    .br (.eq (.var "rnd") (.lit 1)) 189,   -- 186
    .assign "q" (.var "me"),   -- 187
    .jmp 191,   -- 188
    .assign "q" (.mod (.add (.var "me") (.var "off")) (.var "nc")),   -- 189
    .assign "off" (.add (.var "off") (.lit 1)),   -- 190
    .jmp 151,   -- 191
    .br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 209,   -- 192
    .assign "keep" (.lit 0),   -- 193
    .br (.eq (.var "cur") (.var "idl")) 197,   -- 194
    .assign "keep" (.lit 1),   -- 195
    .jmp 197,   -- 196
    .br (.eq (.var "st") (.sym "SCHED_YIELD" 1)) 200,   -- 197
    .assign "keep" (.lit 1),   -- 198
    .jmp 200,   -- 199
    .br (.eq (.var "keep") (.lit 1)) 206,   -- 200
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 201
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 202
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 203
    .assign "dosw" (.lit 0),   -- 204
    .jmp 208,   -- 205
    .assign "next" (.var "idl"),   -- 206
    .assign "dosw" (.lit 1),   -- 207
    .jmp 210,   -- 208
    .assign "dosw" (.lit 1),   -- 209
    .br (.eq (.var "dosw") (.lit 1)) 283,   -- 210
    .store (Ref.at "prev" (.var "me")) (.var "cur"),   -- 211
    .store (Ref.at "prevst" (.var "me")) (.var "st"),   -- 212
    .store (Ref.at "next" (.var "me")) (.var "next"),   -- 213
    .store (Ref.at "need_resched" (.var "me")) (.lit 0),   -- 214
    .store (Ref.at "slice" (.var "me")) (.sym "SLICE_TICKS" 5),   -- 215
    .switch (.var "cur") (.var "next"),   -- 216
    .br (.eq (.var "fresh") (.lit 1)) 221,   -- 217
    .assign "self" (.var "t"),   -- 218
    .assign "fresh" (.lit 0),   -- 219
    .jmp 221,   -- 220
    .assign "me" .cpu,   -- 221
    .load "p" (Ref.at "prev" (.var "me")),   -- 222
    .load "pst" (Ref.at "prevst" (.var "me")),   -- 223
    .load "n" (Ref.at "next" (.var "me")),   -- 224
    .load "idl" (Ref.at "idle" (.var "me")),   -- 225
    .br (.eq (.var "p") (.var "idl")) 229,   -- 226
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 227
    .jmp 281,   -- 228
    .br (.eq (.var "pst") (.sym "SCHED_YIELD" 1)) 273,   -- 229
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 230
    .assign "et" (.var "p"),   -- 231
    .choose "pin" (.lit 2),   -- 232
    .br (.eq (.var "pin") (.lit 1)) 236,   -- 233
    .assign "eq" (.add .cpu (.sym "MAX_CPUS" 8)),   -- 234
    .jmp 237,   -- 235
    .assign "eq" .cpu,   -- 236
    .prim "preempt_disable",   -- 237
    .fetchAdd "ek" (Ref.at "lk_next" (.var "eq")) (.lit 1),   -- 238
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 239
    .br (.ne (.var "es") (.var "ek")) 244,   -- 240
    .prim "pause",   -- 241
    .load "es" (Ref.at "lk_owner" (.var "eq")),   -- 242
    .jmp 240,   -- 243
    .xchg "_" (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),   -- 244
    .load "ebs" (Ref.at "prio" (.var "et")),   -- 245
    .assign "esq" (.lit 0),   -- 246
    .br (.lt (.var "esq") (.var "ebs")) 256,   -- 247
    .load "ebk" (Ref.at "back" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),   -- 248
    .load "eln" (Ref.at "lent" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),   -- 249
    .br (.ne (.var "ebk") (.var "eln")) 254,   -- 250
    .assign "ep" (.var "esq"),   -- 251
    .jmp 257,   -- 252
    .jmp 254,   -- 253
    .assign "esq" (.add (.var "esq") (.lit 1)),   -- 254
    .jmp 247,   -- 255
    .assign "ep" (.var "ebs"),   -- 256
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),   -- 257
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),   -- 258
    .load "eh" (Ref.at "qhead" (.var "ei")),   -- 259
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) 264,   -- 260
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),   -- 261
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),   -- 262
    .jmp 267,   -- 263
    .load "el" (Ref.at "qtail" (.var "ei")),   -- 264
    .store (Ref.at "qprev" (.var "et")) (.var "el"),   -- 265
    .store (Ref.at "qnext" (.var "el")) (.var "et"),   -- 266
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),   -- 267
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),   -- 268
    .store (Ref.at "state" (.var "et")) (.lit 2),   -- 269
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1),   -- 270
    .prim "preempt_enable",   -- 271
    .jmp 281,   -- 272
    .store (Ref.at "current" (.var "me")) (.sym "THREAD_NONE" 0),   -- 273
    .store (Ref.at "state" (.var "p")) (.sym "THREAD_BLOCKED" 0),   -- 274
    .store (Ref.at "current" (.var "me")) (.var "n"),   -- 275
    .load "lk" (Ref.at "blk" (.var "me")),   -- 276
    .br (.ne (.var "lk") (.lit 0)) 281,   -- 277
    .store (Ref.at "blk" (.var "me")) (.lit 0),   -- 278
    .prim "sq_serve",   -- 279
    .jmp 281,   -- 280
    .store (Ref.at "pcount" (.var "me")) (.lit 0),   -- 281
    .jmp 283,   -- 282
    .jmp 6   -- 283
  ]

theorem prog_eq : prog = progL := by decide

theorem entry_is : prog[ENTRY - 1]? = some (.switch (.var "cur") (.var "next")) ∧
    prog[28]? = some (.ctxinit (.var "t") ENTRY) := by decide

end Scheduler.Whole4
