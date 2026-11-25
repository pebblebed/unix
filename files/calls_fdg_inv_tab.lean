-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg_tab

/-!
# files/calls_fdg_inv_tab.lean

The joined program of files/calls_fdg.lean with the adaptive lock's real
bodies (PLAN.md, c26b; over the growing table), and its refinement to
the same program over the lock's specification, by files/fdg_cinv.lean's
method.

`progR` is files/calls_fdg.lean's `test` over `acquire` and
`release`, the bodies concurrency/adaptive.lean proves and the C
calls; files/calls_fdg.lean's `prog` is the same test over
`absAcquire` and `absRelease`. The two statements have one shape, so
the pc map is files/fdg_cinv.lean's `phiOf` walking them, each lock
body mapped by concurrency/adaptive_spec.lean's tables and every
other instruction one to one; it is printed here as a literal
(`phiTable`, the `#guard` keeps the two together) and read by the
kernel from a trie (`rcT`, `rc_eq`). The projection `rc` keeps every
word and every local but the lock's private ones, none of which the
joined program's own text names.

Both programs are literals (`progR_eq` here,
files/calls_fdg_tab.lean's `prog_eq`), and `simOK` is checked a
hundred pcs at a time down the listing (model/Trie.lean), each chunk
its own kernel evaluation. Written by files/calls_fdg_regen.py, which
was retired with the fixed table's family (PLAN.md,
x-delete-fd-lean); edit this file.
-/

set_option warningAsError true

namespace Files.CallsFdgC
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The joined program with the lock's real bodies, as the C has it. -/
def progR : List Instr := compile (CallsFdg.test acquire release) 0

set_option maxRecDepth 100000 in
/-- The same, as a literal. -/
def progRL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 5200,   -- 2
      .choose "again" (.lit 2),   -- 3
      .br (.ne (.var "again") (.lit 0)) 1683,   -- 4
      .choose "kind" (.lit 5),   -- 5
      .br (.eq (.var "kind") (.lit 0)) 688,   -- 6
      .assign "op" (.lit 6),   -- 7
      .br (.ne (.var "tab") (.lit 0)) 687,   -- 8
      .assign "fdt" (.var "tab"),   -- 9
      .choose "fd" (.lit 1025),   -- 10
      .choose "which" (.lit 6),   -- 11
      .br (.eq (.var "which") (.lit 0)) 130,   -- 12
      .assign "f" (.sym "NULL" 0),   -- 13
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 95,   -- 14
      .assign "l" (.var "fdt"),   -- 15
      .assign "me" .cpu,   -- 16
      .load "self" (Ref.at "current" (.var "me")),   -- 17
      .br .tt 54,   -- 18
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 19
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 23,   -- 20
      .jmp 54,   -- 21
      .jmp 23,   -- 22
      .load "st" (Ref.at "state" (.var "old")),   -- 23
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 27,   -- 24
      .prim "pause",   -- 25
      .jmp 53,   -- 26
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 27
      .prim "preempt_disable",   -- 28
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 29
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 30
      .br (.ne (.var "sv") (.var "tk")) 35,   -- 31
      .prim "pause",   -- 32
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 33
      .jmp 31,   -- 34
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 35
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 36
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 42,   -- 37
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 38
      .prim "preempt_enable",   -- 39
      .jmp 54,   -- 40
      .jmp 53,   -- 41
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 42
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 43
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 44
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 45
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 46
      .load "st2" (Ref.at "state" (.var "self")),   -- 47
      .br (.eq (.var "st2") (.lit 0)) 52,   -- 48
      .prim "pause",   -- 49
      .load "st2" (Ref.at "state" (.var "self")),   -- 50
      .jmp 48,   -- 51
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 52
      .jmp 18,   -- 53
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 54
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 55
      .br (.lt (.var "fd") (.var "n")) 62,   -- 56
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 57
      .br (.ne (.var "f") (.sym "NULL" 0)) 61,   -- 58
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 59
      .jmp 61,   -- 60
      .jmp 62,   -- 61
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 62
      .load "w" (Ref.at "waiters" (.var "l")),   -- 63
      .br (.eq (.var "w") (.lit 0)) 67,   -- 64
      .jmp 94,   -- 65
      .jmp 67,   -- 66
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 67
      .prim "preempt_disable",   -- 68
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 69
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 70
      .br (.ne (.var "sv") (.var "tk")) 75,   -- 71
      .prim "pause",   -- 72
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 73
      .jmp 71,   -- 74
      .choose "more" (.lit 2),   -- 75
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 76
      .br (.eq (.var "cnt") (.lit 0)) 79,   -- 77
      .jmp 89,   -- 78
      .choose "t" (.lit 9),   -- 79
      .load "m" (Ref.at "onts" (.var "t")),   -- 80
      .br (.ne (.var "m") (.var "l")) 85,   -- 81
      .choose "t" (.lit 9),   -- 82
      .load "m" (Ref.at "onts" (.var "t")),   -- 83
      .jmp 81,   -- 84
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 85
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 86
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 87
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 88
      .br (.eq (.var "more") (.lit 0)) 92,   -- 89
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 90
      .jmp 92,   -- 91
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 92
      .prim "preempt_enable",   -- 93
      .jmp 95,   -- 94
      .assign "pf" (.var "f"),   -- 95
      .br (.eq (.var "f") (.sym "NULL" 0)) 99,   -- 96
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 97
      .jmp 129,   -- 98
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 99
      .br (.ne (.var "pa") (.lit 0)) 103,   -- 100
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 101
      .jmp 119,   -- 102
      .load "cok" (Ref.at "achk" (.var "f")),   -- 103
      .br (.eq (.var "cok") (.lit 0)) 107,   -- 104
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 105
      .jmp 119,   -- 106
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 107
      .br (.ne (.var "ps") (.lit 0)) 111,   -- 108
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 109
      .jmp 111,   -- 110
      .assign "acqU" (.var "acq"),   -- 111
      .assign "relU" (.var "rel"),   -- 112
      .assign "used" (.add (.var "used") (.lit 1)),   -- 113
      .load "cr" (Ref.at "ause" (.var "f")),   -- 114
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 115
      .br (.ne (.var "ps") (.lit 0)) 119,   -- 116
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 117
      .jmp 119,   -- 118
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 119
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 120
      .br (.ne (.var "sn") (.var "ov")) 125,   -- 121
      .assign "ov" (.var "sn"),   -- 122
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 123
      .jmp 121,   -- 124
      .assign "pf" (.lit 0),   -- 125
      .assign "g_" (.lit 0),   -- 126
      .assign "g_" (.lit 0),   -- 127
      .assign "g_" (.lit 0),   -- 128
      .jmp 686,   -- 129
      .br (.eq (.var "which") (.lit 1)) 248,   -- 130
      .assign "f" (.sym "NULL" 0),   -- 131
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 213,   -- 132
      .assign "l" (.var "fdt"),   -- 133
      .assign "me" .cpu,   -- 134
      .load "self" (Ref.at "current" (.var "me")),   -- 135
      .br .tt 172,   -- 136
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 137
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 141,   -- 138
      .jmp 172,   -- 139
      .jmp 141,   -- 140
      .load "st" (Ref.at "state" (.var "old")),   -- 141
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 145,   -- 142
      .prim "pause",   -- 143
      .jmp 171,   -- 144
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 145
      .prim "preempt_disable",   -- 146
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 147
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 148
      .br (.ne (.var "sv") (.var "tk")) 153,   -- 149
      .prim "pause",   -- 150
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 151
      .jmp 149,   -- 152
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 153
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 154
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 160,   -- 155
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 156
      .prim "preempt_enable",   -- 157
      .jmp 172,   -- 158
      .jmp 171,   -- 159
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 160
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 161
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 162
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 163
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 164
      .load "st2" (Ref.at "state" (.var "self")),   -- 165
      .br (.eq (.var "st2") (.lit 0)) 170,   -- 166
      .prim "pause",   -- 167
      .load "st2" (Ref.at "state" (.var "self")),   -- 168
      .jmp 166,   -- 169
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 170
      .jmp 136,   -- 171
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 172
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 173
      .br (.lt (.var "fd") (.var "n")) 180,   -- 174
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 175
      .br (.ne (.var "f") (.sym "NULL" 0)) 179,   -- 176
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 177
      .jmp 179,   -- 178
      .jmp 180,   -- 179
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 180
      .load "w" (Ref.at "waiters" (.var "l")),   -- 181
      .br (.eq (.var "w") (.lit 0)) 185,   -- 182
      .jmp 212,   -- 183
      .jmp 185,   -- 184
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 185
      .prim "preempt_disable",   -- 186
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 187
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 188
      .br (.ne (.var "sv") (.var "tk")) 193,   -- 189
      .prim "pause",   -- 190
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 191
      .jmp 189,   -- 192
      .choose "more" (.lit 2),   -- 193
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 194
      .br (.eq (.var "cnt") (.lit 0)) 197,   -- 195
      .jmp 207,   -- 196
      .choose "t" (.lit 9),   -- 197
      .load "m" (Ref.at "onts" (.var "t")),   -- 198
      .br (.ne (.var "m") (.var "l")) 203,   -- 199
      .choose "t" (.lit 9),   -- 200
      .load "m" (Ref.at "onts" (.var "t")),   -- 201
      .jmp 199,   -- 202
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 203
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 204
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 205
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 206
      .br (.eq (.var "more") (.lit 0)) 210,   -- 207
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 208
      .jmp 210,   -- 209
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 210
      .prim "preempt_enable",   -- 211
      .jmp 213,   -- 212
      .assign "pf" (.var "f"),   -- 213
      .br (.eq (.var "f") (.sym "NULL" 0)) 217,   -- 214
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 215
      .jmp 247,   -- 216
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 217
      .br (.ne (.var "pa") (.lit 0)) 221,   -- 218
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 219
      .jmp 237,   -- 220
      .load "cok" (Ref.at "achk" (.var "f")),   -- 221
      .br (.eq (.var "cok") (.lit 0)) 225,   -- 222
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 223
      .jmp 237,   -- 224
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 225
      .br (.ne (.var "ps") (.lit 0)) 229,   -- 226
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 227
      .jmp 229,   -- 228
      .assign "acqU" (.var "acq"),   -- 229
      .assign "relU" (.var "rel"),   -- 230
      .assign "used" (.add (.var "used") (.lit 1)),   -- 231
      .load "cr" (Ref.at "ause" (.var "f")),   -- 232
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 233
      .br (.ne (.var "ps") (.lit 0)) 237,   -- 234
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 235
      .jmp 237,   -- 236
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 237
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 238
      .br (.ne (.var "sn") (.var "ov")) 243,   -- 239
      .assign "ov" (.var "sn"),   -- 240
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 241
      .jmp 239,   -- 242
      .assign "pf" (.lit 0),   -- 243
      .assign "g_" (.lit 0),   -- 244
      .assign "g_" (.lit 0),   -- 245
      .assign "g_" (.lit 0),   -- 246
      .jmp 686,   -- 247
      .br (.eq (.var "which") (.lit 2)) 366,   -- 248
      .assign "f" (.sym "NULL" 0),   -- 249
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 331,   -- 250
      .assign "l" (.var "fdt"),   -- 251
      .assign "me" .cpu,   -- 252
      .load "self" (Ref.at "current" (.var "me")),   -- 253
      .br .tt 290,   -- 254
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 255
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 259,   -- 256
      .jmp 290,   -- 257
      .jmp 259,   -- 258
      .load "st" (Ref.at "state" (.var "old")),   -- 259
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 263,   -- 260
      .prim "pause",   -- 261
      .jmp 289,   -- 262
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 263
      .prim "preempt_disable",   -- 264
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 265
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 266
      .br (.ne (.var "sv") (.var "tk")) 271,   -- 267
      .prim "pause",   -- 268
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 269
      .jmp 267,   -- 270
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 271
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 272
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 278,   -- 273
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 274
      .prim "preempt_enable",   -- 275
      .jmp 290,   -- 276
      .jmp 289,   -- 277
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 278
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 279
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 280
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 281
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 282
      .load "st2" (Ref.at "state" (.var "self")),   -- 283
      .br (.eq (.var "st2") (.lit 0)) 288,   -- 284
      .prim "pause",   -- 285
      .load "st2" (Ref.at "state" (.var "self")),   -- 286
      .jmp 284,   -- 287
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 288
      .jmp 254,   -- 289
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 290
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 291
      .br (.lt (.var "fd") (.var "n")) 298,   -- 292
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 293
      .br (.ne (.var "f") (.sym "NULL" 0)) 297,   -- 294
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 295
      .jmp 297,   -- 296
      .jmp 298,   -- 297
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 298
      .load "w" (Ref.at "waiters" (.var "l")),   -- 299
      .br (.eq (.var "w") (.lit 0)) 303,   -- 300
      .jmp 330,   -- 301
      .jmp 303,   -- 302
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 303
      .prim "preempt_disable",   -- 304
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 305
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 306
      .br (.ne (.var "sv") (.var "tk")) 311,   -- 307
      .prim "pause",   -- 308
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 309
      .jmp 307,   -- 310
      .choose "more" (.lit 2),   -- 311
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 312
      .br (.eq (.var "cnt") (.lit 0)) 315,   -- 313
      .jmp 325,   -- 314
      .choose "t" (.lit 9),   -- 315
      .load "m" (Ref.at "onts" (.var "t")),   -- 316
      .br (.ne (.var "m") (.var "l")) 321,   -- 317
      .choose "t" (.lit 9),   -- 318
      .load "m" (Ref.at "onts" (.var "t")),   -- 319
      .jmp 317,   -- 320
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 321
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 322
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 323
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 324
      .br (.eq (.var "more") (.lit 0)) 328,   -- 325
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 326
      .jmp 328,   -- 327
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 328
      .prim "preempt_enable",   -- 329
      .jmp 331,   -- 330
      .assign "pf" (.var "f"),   -- 331
      .br (.eq (.var "f") (.sym "NULL" 0)) 335,   -- 332
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 333
      .jmp 365,   -- 334
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 335
      .br (.ne (.var "pa") (.lit 0)) 339,   -- 336
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 337
      .jmp 355,   -- 338
      .load "cok" (Ref.at "achk" (.var "f")),   -- 339
      .br (.eq (.var "cok") (.lit 0)) 343,   -- 340
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 341
      .jmp 355,   -- 342
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 343
      .br (.ne (.var "ps") (.lit 0)) 347,   -- 344
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 345
      .jmp 347,   -- 346
      .assign "acqU" (.var "acq"),   -- 347
      .assign "relU" (.var "rel"),   -- 348
      .assign "used" (.add (.var "used") (.lit 1)),   -- 349
      .load "cr" (Ref.at "ause" (.var "f")),   -- 350
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 351
      .br (.ne (.var "ps") (.lit 0)) 355,   -- 352
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 353
      .jmp 355,   -- 354
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 355
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 356
      .br (.ne (.var "sn") (.var "ov")) 361,   -- 357
      .assign "ov" (.var "sn"),   -- 358
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 359
      .jmp 357,   -- 360
      .assign "pf" (.lit 0),   -- 361
      .assign "g_" (.lit 0),   -- 362
      .assign "g_" (.lit 0),   -- 363
      .assign "g_" (.lit 0),   -- 364
      .jmp 686,   -- 365
      .br (.eq (.var "which") (.lit 3)) 484,   -- 366
      .assign "f" (.sym "NULL" 0),   -- 367
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 449,   -- 368
      .assign "l" (.var "fdt"),   -- 369
      .assign "me" .cpu,   -- 370
      .load "self" (Ref.at "current" (.var "me")),   -- 371
      .br .tt 408,   -- 372
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 373
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 377,   -- 374
      .jmp 408,   -- 375
      .jmp 377,   -- 376
      .load "st" (Ref.at "state" (.var "old")),   -- 377
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 381,   -- 378
      .prim "pause",   -- 379
      .jmp 407,   -- 380
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 381
      .prim "preempt_disable",   -- 382
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 383
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 384
      .br (.ne (.var "sv") (.var "tk")) 389,   -- 385
      .prim "pause",   -- 386
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 387
      .jmp 385,   -- 388
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 389
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 390
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 396,   -- 391
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 392
      .prim "preempt_enable",   -- 393
      .jmp 408,   -- 394
      .jmp 407,   -- 395
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 396
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 397
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 398
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 399
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 400
      .load "st2" (Ref.at "state" (.var "self")),   -- 401
      .br (.eq (.var "st2") (.lit 0)) 406,   -- 402
      .prim "pause",   -- 403
      .load "st2" (Ref.at "state" (.var "self")),   -- 404
      .jmp 402,   -- 405
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 406
      .jmp 372,   -- 407
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 408
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 409
      .br (.lt (.var "fd") (.var "n")) 416,   -- 410
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 411
      .br (.ne (.var "f") (.sym "NULL" 0)) 415,   -- 412
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 413
      .jmp 415,   -- 414
      .jmp 416,   -- 415
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 416
      .load "w" (Ref.at "waiters" (.var "l")),   -- 417
      .br (.eq (.var "w") (.lit 0)) 421,   -- 418
      .jmp 448,   -- 419
      .jmp 421,   -- 420
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 421
      .prim "preempt_disable",   -- 422
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 423
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 424
      .br (.ne (.var "sv") (.var "tk")) 429,   -- 425
      .prim "pause",   -- 426
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 427
      .jmp 425,   -- 428
      .choose "more" (.lit 2),   -- 429
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 430
      .br (.eq (.var "cnt") (.lit 0)) 433,   -- 431
      .jmp 443,   -- 432
      .choose "t" (.lit 9),   -- 433
      .load "m" (Ref.at "onts" (.var "t")),   -- 434
      .br (.ne (.var "m") (.var "l")) 439,   -- 435
      .choose "t" (.lit 9),   -- 436
      .load "m" (Ref.at "onts" (.var "t")),   -- 437
      .jmp 435,   -- 438
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 439
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 440
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 441
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 442
      .br (.eq (.var "more") (.lit 0)) 446,   -- 443
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 444
      .jmp 446,   -- 445
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 446
      .prim "preempt_enable",   -- 447
      .jmp 449,   -- 448
      .assign "pf" (.var "f"),   -- 449
      .br (.eq (.var "f") (.sym "NULL" 0)) 453,   -- 450
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 451
      .jmp 483,   -- 452
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 453
      .br (.ne (.var "pa") (.lit 0)) 457,   -- 454
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 455
      .jmp 473,   -- 456
      .load "cok" (Ref.at "achk" (.var "f")),   -- 457
      .br (.eq (.var "cok") (.lit 0)) 461,   -- 458
      .assign "cr" (.sym "ERR(ESPIPE)" 18446744073709551587),   -- 459
      .jmp 473,   -- 460
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 461
      .br (.ne (.var "ps") (.lit 0)) 465,   -- 462
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 463
      .jmp 465,   -- 464
      .assign "acqU" (.var "acq"),   -- 465
      .assign "relU" (.var "rel"),   -- 466
      .assign "used" (.add (.var "used") (.lit 1)),   -- 467
      .load "cr" (Ref.at "ause" (.var "f")),   -- 468
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 469
      .br (.ne (.var "ps") (.lit 0)) 473,   -- 470
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 471
      .jmp 473,   -- 472
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 473
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 474
      .br (.ne (.var "sn") (.var "ov")) 479,   -- 475
      .assign "ov" (.var "sn"),   -- 476
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 477
      .jmp 475,   -- 478
      .assign "pf" (.lit 0),   -- 479
      .assign "g_" (.lit 0),   -- 480
      .assign "g_" (.lit 0),   -- 481
      .assign "g_" (.lit 0),   -- 482
      .jmp 686,   -- 483
      .br (.eq (.var "which") (.lit 4)) 584,   -- 484
      .assign "f" (.sym "NULL" 0),   -- 485
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 567,   -- 486
      .assign "l" (.var "fdt"),   -- 487
      .assign "me" .cpu,   -- 488
      .load "self" (Ref.at "current" (.var "me")),   -- 489
      .br .tt 526,   -- 490
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 491
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 495,   -- 492
      .jmp 526,   -- 493
      .jmp 495,   -- 494
      .load "st" (Ref.at "state" (.var "old")),   -- 495
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 499,   -- 496
      .prim "pause",   -- 497
      .jmp 525,   -- 498
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 499
      .prim "preempt_disable",   -- 500
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 501
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 502
      .br (.ne (.var "sv") (.var "tk")) 507,   -- 503
      .prim "pause",   -- 504
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 505
      .jmp 503,   -- 506
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 507
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 508
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 514,   -- 509
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 510
      .prim "preempt_enable",   -- 511
      .jmp 526,   -- 512
      .jmp 525,   -- 513
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 514
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 515
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 516
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 517
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 518
      .load "st2" (Ref.at "state" (.var "self")),   -- 519
      .br (.eq (.var "st2") (.lit 0)) 524,   -- 520
      .prim "pause",   -- 521
      .load "st2" (Ref.at "state" (.var "self")),   -- 522
      .jmp 520,   -- 523
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 524
      .jmp 490,   -- 525
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 526
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 527
      .br (.lt (.var "fd") (.var "n")) 534,   -- 528
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 529
      .br (.ne (.var "f") (.sym "NULL" 0)) 533,   -- 530
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 531
      .jmp 533,   -- 532
      .jmp 534,   -- 533
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 534
      .load "w" (Ref.at "waiters" (.var "l")),   -- 535
      .br (.eq (.var "w") (.lit 0)) 539,   -- 536
      .jmp 566,   -- 537
      .jmp 539,   -- 538
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 539
      .prim "preempt_disable",   -- 540
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 541
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 542
      .br (.ne (.var "sv") (.var "tk")) 547,   -- 543
      .prim "pause",   -- 544
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 545
      .jmp 543,   -- 546
      .choose "more" (.lit 2),   -- 547
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 548
      .br (.eq (.var "cnt") (.lit 0)) 551,   -- 549
      .jmp 561,   -- 550
      .choose "t" (.lit 9),   -- 551
      .load "m" (Ref.at "onts" (.var "t")),   -- 552
      .br (.ne (.var "m") (.var "l")) 557,   -- 553
      .choose "t" (.lit 9),   -- 554
      .load "m" (Ref.at "onts" (.var "t")),   -- 555
      .jmp 553,   -- 556
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 557
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 558
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 559
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 560
      .br (.eq (.var "more") (.lit 0)) 564,   -- 561
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 562
      .jmp 564,   -- 563
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 564
      .prim "preempt_enable",   -- 565
      .jmp 567,   -- 566
      .assign "pf" (.var "f"),   -- 567
      .br (.eq (.var "f") (.sym "NULL" 0)) 571,   -- 568
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 569
      .jmp 583,   -- 570
      .assign "used" (.add (.var "used") (.lit 1)),   -- 571
      .load "cr" (Ref.at "ause" (.var "f")),   -- 572
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 573
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 574
      .br (.ne (.var "sn") (.var "ov")) 579,   -- 575
      .assign "ov" (.var "sn"),   -- 576
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 577
      .jmp 575,   -- 578
      .assign "pf" (.lit 0),   -- 579
      .assign "g_" (.lit 0),   -- 580
      .assign "g_" (.lit 0),   -- 581
      .assign "g_" (.lit 0),   -- 582
      .jmp 686,   -- 583
      .assign "f" (.sym "NULL" 0),   -- 584
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 666,   -- 585
      .assign "l" (.var "fdt"),   -- 586
      .assign "me" .cpu,   -- 587
      .load "self" (Ref.at "current" (.var "me")),   -- 588
      .br .tt 625,   -- 589
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 590
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 594,   -- 591
      .jmp 625,   -- 592
      .jmp 594,   -- 593
      .load "st" (Ref.at "state" (.var "old")),   -- 594
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 598,   -- 595
      .prim "pause",   -- 596
      .jmp 624,   -- 597
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 598
      .prim "preempt_disable",   -- 599
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 600
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 601
      .br (.ne (.var "sv") (.var "tk")) 606,   -- 602
      .prim "pause",   -- 603
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 604
      .jmp 602,   -- 605
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 606
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 607
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 613,   -- 608
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 609
      .prim "preempt_enable",   -- 610
      .jmp 625,   -- 611
      .jmp 624,   -- 612
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 613
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 614
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 615
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 616
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 617
      .load "st2" (Ref.at "state" (.var "self")),   -- 618
      .br (.eq (.var "st2") (.lit 0)) 623,   -- 619
      .prim "pause",   -- 620
      .load "st2" (Ref.at "state" (.var "self")),   -- 621
      .jmp 619,   -- 622
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 623
      .jmp 589,   -- 624
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 625
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 626
      .br (.lt (.var "fd") (.var "n")) 633,   -- 627
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 628
      .br (.ne (.var "f") (.sym "NULL" 0)) 632,   -- 629
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 630
      .jmp 632,   -- 631
      .jmp 633,   -- 632
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 633
      .load "w" (Ref.at "waiters" (.var "l")),   -- 634
      .br (.eq (.var "w") (.lit 0)) 638,   -- 635
      .jmp 665,   -- 636
      .jmp 638,   -- 637
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 638
      .prim "preempt_disable",   -- 639
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 640
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 641
      .br (.ne (.var "sv") (.var "tk")) 646,   -- 642
      .prim "pause",   -- 643
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 644
      .jmp 642,   -- 645
      .choose "more" (.lit 2),   -- 646
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 647
      .br (.eq (.var "cnt") (.lit 0)) 650,   -- 648
      .jmp 660,   -- 649
      .choose "t" (.lit 9),   -- 650
      .load "m" (Ref.at "onts" (.var "t")),   -- 651
      .br (.ne (.var "m") (.var "l")) 656,   -- 652
      .choose "t" (.lit 9),   -- 653
      .load "m" (Ref.at "onts" (.var "t")),   -- 654
      .jmp 652,   -- 655
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 656
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 657
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 658
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 659
      .br (.eq (.var "more") (.lit 0)) 663,   -- 660
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 661
      .jmp 663,   -- 662
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 663
      .prim "preempt_enable",   -- 664
      .jmp 666,   -- 665
      .assign "pf" (.var "f"),   -- 666
      .br (.eq (.var "f") (.sym "NULL" 0)) 670,   -- 667
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 668
      .jmp 686,   -- 669
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 670
      .br (.ne (.var "pa") (.lit 0)) 674,   -- 671
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 672
      .jmp 676,   -- 673
      .assign "used" (.add (.var "used") (.lit 1)),   -- 674
      .load "cr" (Ref.at "ause" (.var "f")),   -- 675
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 676
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 677
      .br (.ne (.var "sn") (.var "ov")) 682,   -- 678
      .assign "ov" (.var "sn"),   -- 679
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 680
      .jmp 678,   -- 681
      .assign "pf" (.lit 0),   -- 682
      .assign "g_" (.lit 0),   -- 683
      .assign "g_" (.lit 0),   -- 684
      .assign "g_" (.lit 0),   -- 685
      .jmp 687,   -- 686
      .jmp 1681,   -- 687
      .br (.eq (.var "kind") (.lit 1)) 792,   -- 688
      .assign "op" (.lit 7),   -- 689
      .br (.ne (.var "tab") (.lit 0)) 791,   -- 690
      .assign "fdt" (.var "tab"),   -- 691
      .choose "fd" (.lit 1025),   -- 692
      .assign "fdt" (.var "tab"),   -- 693
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 697,   -- 694
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 695
      .jmp 790,   -- 696
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 697
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 788,   -- 698
      .assign "l" (.var "fdt"),   -- 699
      .assign "me" .cpu,   -- 700
      .load "self" (Ref.at "current" (.var "me")),   -- 701
      .br .tt 738,   -- 702
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 703
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 707,   -- 704
      .jmp 738,   -- 705
      .jmp 707,   -- 706
      .load "st" (Ref.at "state" (.var "old")),   -- 707
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 711,   -- 708
      .prim "pause",   -- 709
      .jmp 737,   -- 710
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 711
      .prim "preempt_disable",   -- 712
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 713
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 714
      .br (.ne (.var "sv") (.var "tk")) 719,   -- 715
      .prim "pause",   -- 716
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 717
      .jmp 715,   -- 718
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 719
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 720
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 726,   -- 721
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 722
      .prim "preempt_enable",   -- 723
      .jmp 738,   -- 724
      .jmp 737,   -- 725
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 726
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 727
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 728
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 729
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 730
      .load "st2" (Ref.at "state" (.var "self")),   -- 731
      .br (.eq (.var "st2") (.lit 0)) 736,   -- 732
      .prim "pause",   -- 733
      .load "st2" (Ref.at "state" (.var "self")),   -- 734
      .jmp 732,   -- 735
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 736
      .jmp 702,   -- 737
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 738
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 739
      .br (.lt (.var "fd") (.var "n")) 745,   -- 740
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 741
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 742
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 743
      .jmp 746,   -- 744
      .assign "f" (.sym "NULL" 0),   -- 745
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 746
      .load "w" (Ref.at "waiters" (.var "l")),   -- 747
      .br (.eq (.var "w") (.lit 0)) 751,   -- 748
      .jmp 778,   -- 749
      .jmp 751,   -- 750
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 751
      .prim "preempt_disable",   -- 752
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 753
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 754
      .br (.ne (.var "sv") (.var "tk")) 759,   -- 755
      .prim "pause",   -- 756
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 757
      .jmp 755,   -- 758
      .choose "more" (.lit 2),   -- 759
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 760
      .br (.eq (.var "cnt") (.lit 0)) 763,   -- 761
      .jmp 773,   -- 762
      .choose "t" (.lit 9),   -- 763
      .load "m" (Ref.at "onts" (.var "t")),   -- 764
      .br (.ne (.var "m") (.var "l")) 769,   -- 765
      .choose "t" (.lit 9),   -- 766
      .load "m" (Ref.at "onts" (.var "t")),   -- 767
      .jmp 765,   -- 768
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 769
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 770
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 771
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 772
      .br (.eq (.var "more") (.lit 0)) 776,   -- 773
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 774
      .jmp 776,   -- 775
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 776
      .prim "preempt_enable",   -- 777
      .br (.ne (.var "f") (.sym "NULL" 0)) 787,   -- 778
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 779
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 780
      .br (.ne (.var "sn") (.var "ov")) 785,   -- 781
      .assign "ov" (.var "sn"),   -- 782
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 783
      .jmp 781,   -- 784
      .assign "r" (.lit 0),   -- 785
      .jmp 787,   -- 786
      .jmp 788,   -- 787
      .assign "cr" (.var "r"),   -- 788
      .assign "g_" (.lit 0),   -- 789
      .jmp 791,   -- 790
      .jmp 1681,   -- 791
      .br (.eq (.var "kind") (.lit 2)) 1151,   -- 792
      .choose "xo" (.lit 1025),   -- 793
      .choose "xn" (.lit 1025),   -- 794
      .br (.ne (.var "tab") (.lit 0)) 1150,   -- 795
      .assign "dt" (.var "tab"),   -- 796
      .br (.eq (.var "dt") (.sym "NULL" 0)) 800,   -- 797
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 798
      .jmp 1149,   -- 799
      .br (.eq (.var "xo") (.var "xn")) 902,   -- 800
      .assign "op" (.lit 6),   -- 801
      .assign "fdt" (.var "tab"),   -- 802
      .assign "fd" (.var "xo"),   -- 803
      .assign "f" (.sym "NULL" 0),   -- 804
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 886,   -- 805
      .assign "l" (.var "fdt"),   -- 806
      .assign "me" .cpu,   -- 807
      .load "self" (Ref.at "current" (.var "me")),   -- 808
      .br .tt 845,   -- 809
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 810
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 814,   -- 811
      .jmp 845,   -- 812
      .jmp 814,   -- 813
      .load "st" (Ref.at "state" (.var "old")),   -- 814
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 818,   -- 815
      .prim "pause",   -- 816
      .jmp 844,   -- 817
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 818
      .prim "preempt_disable",   -- 819
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 820
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 821
      .br (.ne (.var "sv") (.var "tk")) 826,   -- 822
      .prim "pause",   -- 823
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 824
      .jmp 822,   -- 825
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 826
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 827
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 833,   -- 828
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 829
      .prim "preempt_enable",   -- 830
      .jmp 845,   -- 831
      .jmp 844,   -- 832
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 833
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 834
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 835
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 836
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 837
      .load "st2" (Ref.at "state" (.var "self")),   -- 838
      .br (.eq (.var "st2") (.lit 0)) 843,   -- 839
      .prim "pause",   -- 840
      .load "st2" (Ref.at "state" (.var "self")),   -- 841
      .jmp 839,   -- 842
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 843
      .jmp 809,   -- 844
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 845
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 846
      .br (.lt (.var "fd") (.var "n")) 853,   -- 847
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 848
      .br (.ne (.var "f") (.sym "NULL" 0)) 852,   -- 849
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 850
      .jmp 852,   -- 851
      .jmp 853,   -- 852
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 853
      .load "w" (Ref.at "waiters" (.var "l")),   -- 854
      .br (.eq (.var "w") (.lit 0)) 858,   -- 855
      .jmp 885,   -- 856
      .jmp 858,   -- 857
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 858
      .prim "preempt_disable",   -- 859
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 860
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 861
      .br (.ne (.var "sv") (.var "tk")) 866,   -- 862
      .prim "pause",   -- 863
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 864
      .jmp 862,   -- 865
      .choose "more" (.lit 2),   -- 866
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 867
      .br (.eq (.var "cnt") (.lit 0)) 870,   -- 868
      .jmp 880,   -- 869
      .choose "t" (.lit 9),   -- 870
      .load "m" (Ref.at "onts" (.var "t")),   -- 871
      .br (.ne (.var "m") (.var "l")) 876,   -- 872
      .choose "t" (.lit 9),   -- 873
      .load "m" (Ref.at "onts" (.var "t")),   -- 874
      .jmp 872,   -- 875
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 876
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 877
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 878
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 879
      .br (.eq (.var "more") (.lit 0)) 883,   -- 880
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 881
      .jmp 883,   -- 882
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 883
      .prim "preempt_enable",   -- 884
      .jmp 886,   -- 885
      .assign "pf" (.var "f"),   -- 886
      .br (.eq (.var "f") (.sym "NULL" 0)) 890,   -- 887
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 888
      .jmp 901,   -- 889
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 890
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 891
      .br (.ne (.var "sn") (.var "ov")) 896,   -- 892
      .assign "ov" (.var "sn"),   -- 893
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 894
      .jmp 892,   -- 895
      .assign "pf" (.lit 0),   -- 896
      .assign "g_" (.lit 0),   -- 897
      .assign "g_" (.lit 0),   -- 898
      .assign "g_" (.lit 0),   -- 899
      .assign "cr" (.var "xn"),   -- 900
      .jmp 1149,   -- 901
      .assign "op" (.lit 8),   -- 902
      .assign "fdt" (.var "tab"),   -- 903
      .assign "oldfd" (.var "xo"),   -- 904
      .assign "newfd" (.var "xn"),   -- 905
      .choose "cloexec" (.lit 2),   -- 906
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 907
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 1147,   -- 908
      .assign "l" (.var "fdt"),   -- 909
      .assign "me" .cpu,   -- 910
      .load "self" (Ref.at "current" (.var "me")),   -- 911
      .br .tt 948,   -- 912
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 913
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 917,   -- 914
      .jmp 948,   -- 915
      .jmp 917,   -- 916
      .load "st" (Ref.at "state" (.var "old")),   -- 917
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 921,   -- 918
      .prim "pause",   -- 919
      .jmp 947,   -- 920
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 921
      .prim "preempt_disable",   -- 922
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 923
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 924
      .br (.ne (.var "sv") (.var "tk")) 929,   -- 925
      .prim "pause",   -- 926
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 927
      .jmp 925,   -- 928
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 929
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 930
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 936,   -- 931
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 932
      .prim "preempt_enable",   -- 933
      .jmp 948,   -- 934
      .jmp 947,   -- 935
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 936
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 937
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 938
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 939
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 940
      .load "st2" (Ref.at "state" (.var "self")),   -- 941
      .br (.eq (.var "st2") (.lit 0)) 946,   -- 942
      .prim "pause",   -- 943
      .load "st2" (Ref.at "state" (.var "self")),   -- 944
      .jmp 942,   -- 945
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 946
      .jmp 912,   -- 947
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 948
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 949
      .br (.lt (.var "oldfd") (.var "n")) 953,   -- 950
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 951
      .jmp 954,   -- 952
      .assign "f" (.sym "NULL" 0),   -- 953
      .br (.eq (.var "f") (.sym "NULL" 0)) 989,   -- 954
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 955
      .load "w" (Ref.at "waiters" (.var "l")),   -- 956
      .br (.eq (.var "w") (.lit 0)) 960,   -- 957
      .jmp 987,   -- 958
      .jmp 960,   -- 959
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 960
      .prim "preempt_disable",   -- 961
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 962
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 963
      .br (.ne (.var "sv") (.var "tk")) 968,   -- 964
      .prim "pause",   -- 965
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 966
      .jmp 964,   -- 967
      .choose "more" (.lit 2),   -- 968
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 969
      .br (.eq (.var "cnt") (.lit 0)) 972,   -- 970
      .jmp 982,   -- 971
      .choose "t" (.lit 9),   -- 972
      .load "m" (Ref.at "onts" (.var "t")),   -- 973
      .br (.ne (.var "m") (.var "l")) 978,   -- 974
      .choose "t" (.lit 9),   -- 975
      .load "m" (Ref.at "onts" (.var "t")),   -- 976
      .jmp 974,   -- 977
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 978
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 979
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 980
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 981
      .br (.eq (.var "more") (.lit 0)) 985,   -- 982
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 983
      .jmp 985,   -- 984
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 985
      .prim "preempt_enable",   -- 986
      .jmp 1147,   -- 987
      .jmp 989,   -- 988
      .br (.lt (.var "newfd") (.var "n")) 991,   -- 989
      .jmp 1061,   -- 990
      .assign "gr" (.lit 0),   -- 991
      .choose "ns" (.lit 5),   -- 992
      .br (.ne (.var "ns") (.lit 0)) 1006,   -- 993
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 994
      .br (.eq (.var "sk") (.lit 0)) 1004,   -- 995
      .assign "j" (.lit 0),   -- 996
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1003,   -- 997
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 998
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 999
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1000
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1001
      .jmp 997,   -- 1002
      .jmp 1005,   -- 1003
      .assign "ns" (.lit 0),   -- 1004
      .jmp 1006,   -- 1005
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1023,   -- 1006
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1007
      .assign "j" (.lit 0),   -- 1008
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1018,   -- 1009
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1010
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1011
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1012
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1013
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1014
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1015
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1016
      .jmp 1009,   -- 1017
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1018
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1019
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1020
      .assign "gr" (.lit 1),   -- 1021
      .jmp 1023,   -- 1022
      .br (.eq (.var "gr") (.lit 0)) 1059,   -- 1023
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1024
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1025
      .br (.eq (.var "w") (.lit 0)) 1029,   -- 1026
      .jmp 1056,   -- 1027
      .jmp 1029,   -- 1028
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1029
      .prim "preempt_disable",   -- 1030
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1031
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1032
      .br (.ne (.var "sv") (.var "tk")) 1037,   -- 1033
      .prim "pause",   -- 1034
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1035
      .jmp 1033,   -- 1036
      .choose "more" (.lit 2),   -- 1037
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1038
      .br (.eq (.var "cnt") (.lit 0)) 1041,   -- 1039
      .jmp 1051,   -- 1040
      .choose "t" (.lit 9),   -- 1041
      .load "m" (Ref.at "onts" (.var "t")),   -- 1042
      .br (.ne (.var "m") (.var "l")) 1047,   -- 1043
      .choose "t" (.lit 9),   -- 1044
      .load "m" (Ref.at "onts" (.var "t")),   -- 1045
      .jmp 1043,   -- 1046
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1047
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1048
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1049
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1050
      .br (.eq (.var "more") (.lit 0)) 1054,   -- 1051
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1052
      .jmp 1054,   -- 1053
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1054
      .prim "preempt_enable",   -- 1055
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1056
      .jmp 1147,   -- 1057
      .jmp 1059,   -- 1058
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1059
      .assign "n" (.sym "FD_MAX" 1024),   -- 1060
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1061
      .br (.ne (.var "rv") (.lit 0)) 1098,   -- 1062
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1063
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1064
      .br (.eq (.var "w") (.lit 0)) 1068,   -- 1065
      .jmp 1095,   -- 1066
      .jmp 1068,   -- 1067
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1068
      .prim "preempt_disable",   -- 1069
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1070
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1071
      .br (.ne (.var "sv") (.var "tk")) 1076,   -- 1072
      .prim "pause",   -- 1073
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1074
      .jmp 1072,   -- 1075
      .choose "more" (.lit 2),   -- 1076
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1077
      .br (.eq (.var "cnt") (.lit 0)) 1080,   -- 1078
      .jmp 1090,   -- 1079
      .choose "t" (.lit 9),   -- 1080
      .load "m" (Ref.at "onts" (.var "t")),   -- 1081
      .br (.ne (.var "m") (.var "l")) 1086,   -- 1082
      .choose "t" (.lit 9),   -- 1083
      .load "m" (Ref.at "onts" (.var "t")),   -- 1084
      .jmp 1082,   -- 1085
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1086
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1087
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1088
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1089
      .br (.eq (.var "more") (.lit 0)) 1093,   -- 1090
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1091
      .jmp 1093,   -- 1092
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1093
      .prim "preempt_enable",   -- 1094
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 1095
      .jmp 1147,   -- 1096
      .jmp 1098,   -- 1097
      .load "of" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1098
      .br (.ne (.var "of") (.var "f")) 1103,   -- 1099
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1100
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 1101
      .jmp 1104,   -- 1102
      .assign "of" (.sym "NULL" 0),   -- 1103
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 1104
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1105
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1106
      .br (.eq (.var "w") (.lit 0)) 1110,   -- 1107
      .jmp 1137,   -- 1108
      .jmp 1110,   -- 1109
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1110
      .prim "preempt_disable",   -- 1111
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1112
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1113
      .br (.ne (.var "sv") (.var "tk")) 1118,   -- 1114
      .prim "pause",   -- 1115
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1116
      .jmp 1114,   -- 1117
      .choose "more" (.lit 2),   -- 1118
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1119
      .br (.eq (.var "cnt") (.lit 0)) 1122,   -- 1120
      .jmp 1132,   -- 1121
      .choose "t" (.lit 9),   -- 1122
      .load "m" (Ref.at "onts" (.var "t")),   -- 1123
      .br (.ne (.var "m") (.var "l")) 1128,   -- 1124
      .choose "t" (.lit 9),   -- 1125
      .load "m" (Ref.at "onts" (.var "t")),   -- 1126
      .jmp 1124,   -- 1127
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1128
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1129
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1130
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1131
      .br (.eq (.var "more") (.lit 0)) 1135,   -- 1132
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1133
      .jmp 1135,   -- 1134
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1135
      .prim "preempt_enable",   -- 1136
      .br (.ne (.var "of") (.sym "NULL" 0)) 1145,   -- 1137
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 1138
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1139
      .br (.ne (.var "sn") (.var "ov")) 1144,   -- 1140
      .assign "ov" (.var "sn"),   -- 1141
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1142
      .jmp 1140,   -- 1143
      .jmp 1145,   -- 1144
      .assign "r" (.var "newfd"),   -- 1145
      .jmp 1147,   -- 1146
      .assign "cr" (.var "r"),   -- 1147
      .assign "g_" (.lit 0),   -- 1148
      .jmp 1150,   -- 1149
      .jmp 1681,   -- 1150
      .br (.eq (.var "kind") (.lit 3)) 1415,   -- 1151
      .choose "xo" (.lit 1025),   -- 1152
      .choose "xn" (.lit 1025),   -- 1153
      .choose "flags" (.lit 524289),   -- 1154
      .br (.ne (.var "tab") (.lit 0)) 1414,   -- 1155
      .assign "dt" (.var "tab"),   -- 1156
      .br (.eq (.var "dt") (.sym "NULL" 0)) 1160,   -- 1157
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1158
      .jmp 1413,   -- 1159
      .br (.eq (.var "xo") (.var "xn")) 1163,   -- 1160
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1161
      .jmp 1413,   -- 1162
      .br (.and (.ne (.var "flags") (.lit 0)) (.ne (.var "flags") (.sym "O_CLOEXEC" 524288))) 1166,   -- 1163
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1164
      .jmp 1413,   -- 1165
      .assign "op" (.lit 8),   -- 1166
      .assign "fdt" (.var "tab"),   -- 1167
      .assign "oldfd" (.var "xo"),   -- 1168
      .assign "newfd" (.var "xn"),   -- 1169
      .choose "cloexec" (.lit 2),   -- 1170
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1171
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 1411,   -- 1172
      .assign "l" (.var "fdt"),   -- 1173
      .assign "me" .cpu,   -- 1174
      .load "self" (Ref.at "current" (.var "me")),   -- 1175
      .br .tt 1212,   -- 1176
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1177
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1181,   -- 1178
      .jmp 1212,   -- 1179
      .jmp 1181,   -- 1180
      .load "st" (Ref.at "state" (.var "old")),   -- 1181
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1185,   -- 1182
      .prim "pause",   -- 1183
      .jmp 1211,   -- 1184
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1185
      .prim "preempt_disable",   -- 1186
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1187
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1188
      .br (.ne (.var "sv") (.var "tk")) 1193,   -- 1189
      .prim "pause",   -- 1190
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1191
      .jmp 1189,   -- 1192
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1193
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1194
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1200,   -- 1195
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1196
      .prim "preempt_enable",   -- 1197
      .jmp 1212,   -- 1198
      .jmp 1211,   -- 1199
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1200
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1201
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1202
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1203
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1204
      .load "st2" (Ref.at "state" (.var "self")),   -- 1205
      .br (.eq (.var "st2") (.lit 0)) 1210,   -- 1206
      .prim "pause",   -- 1207
      .load "st2" (Ref.at "state" (.var "self")),   -- 1208
      .jmp 1206,   -- 1209
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1210
      .jmp 1176,   -- 1211
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1212
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1213
      .br (.lt (.var "oldfd") (.var "n")) 1217,   -- 1214
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 1215
      .jmp 1218,   -- 1216
      .assign "f" (.sym "NULL" 0),   -- 1217
      .br (.eq (.var "f") (.sym "NULL" 0)) 1253,   -- 1218
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1219
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1220
      .br (.eq (.var "w") (.lit 0)) 1224,   -- 1221
      .jmp 1251,   -- 1222
      .jmp 1224,   -- 1223
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1224
      .prim "preempt_disable",   -- 1225
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1226
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1227
      .br (.ne (.var "sv") (.var "tk")) 1232,   -- 1228
      .prim "pause",   -- 1229
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1230
      .jmp 1228,   -- 1231
      .choose "more" (.lit 2),   -- 1232
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1233
      .br (.eq (.var "cnt") (.lit 0)) 1236,   -- 1234
      .jmp 1246,   -- 1235
      .choose "t" (.lit 9),   -- 1236
      .load "m" (Ref.at "onts" (.var "t")),   -- 1237
      .br (.ne (.var "m") (.var "l")) 1242,   -- 1238
      .choose "t" (.lit 9),   -- 1239
      .load "m" (Ref.at "onts" (.var "t")),   -- 1240
      .jmp 1238,   -- 1241
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1242
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1243
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1244
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1245
      .br (.eq (.var "more") (.lit 0)) 1249,   -- 1246
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1247
      .jmp 1249,   -- 1248
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1249
      .prim "preempt_enable",   -- 1250
      .jmp 1411,   -- 1251
      .jmp 1253,   -- 1252
      .br (.lt (.var "newfd") (.var "n")) 1255,   -- 1253
      .jmp 1325,   -- 1254
      .assign "gr" (.lit 0),   -- 1255
      .choose "ns" (.lit 5),   -- 1256
      .br (.ne (.var "ns") (.lit 0)) 1270,   -- 1257
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1258
      .br (.eq (.var "sk") (.lit 0)) 1268,   -- 1259
      .assign "j" (.lit 0),   -- 1260
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1267,   -- 1261
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1262
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1263
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1264
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1265
      .jmp 1261,   -- 1266
      .jmp 1269,   -- 1267
      .assign "ns" (.lit 0),   -- 1268
      .jmp 1270,   -- 1269
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1287,   -- 1270
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1271
      .assign "j" (.lit 0),   -- 1272
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1282,   -- 1273
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1274
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1275
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1276
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1277
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1278
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1279
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1280
      .jmp 1273,   -- 1281
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1282
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1283
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1284
      .assign "gr" (.lit 1),   -- 1285
      .jmp 1287,   -- 1286
      .br (.eq (.var "gr") (.lit 0)) 1323,   -- 1287
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1288
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1289
      .br (.eq (.var "w") (.lit 0)) 1293,   -- 1290
      .jmp 1320,   -- 1291
      .jmp 1293,   -- 1292
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1293
      .prim "preempt_disable",   -- 1294
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1295
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1296
      .br (.ne (.var "sv") (.var "tk")) 1301,   -- 1297
      .prim "pause",   -- 1298
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1299
      .jmp 1297,   -- 1300
      .choose "more" (.lit 2),   -- 1301
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1302
      .br (.eq (.var "cnt") (.lit 0)) 1305,   -- 1303
      .jmp 1315,   -- 1304
      .choose "t" (.lit 9),   -- 1305
      .load "m" (Ref.at "onts" (.var "t")),   -- 1306
      .br (.ne (.var "m") (.var "l")) 1311,   -- 1307
      .choose "t" (.lit 9),   -- 1308
      .load "m" (Ref.at "onts" (.var "t")),   -- 1309
      .jmp 1307,   -- 1310
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1311
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1312
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1313
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1314
      .br (.eq (.var "more") (.lit 0)) 1318,   -- 1315
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1316
      .jmp 1318,   -- 1317
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1318
      .prim "preempt_enable",   -- 1319
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1320
      .jmp 1411,   -- 1321
      .jmp 1323,   -- 1322
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1323
      .assign "n" (.sym "FD_MAX" 1024),   -- 1324
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1325
      .br (.ne (.var "rv") (.lit 0)) 1362,   -- 1326
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1327
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1328
      .br (.eq (.var "w") (.lit 0)) 1332,   -- 1329
      .jmp 1359,   -- 1330
      .jmp 1332,   -- 1331
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1332
      .prim "preempt_disable",   -- 1333
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1334
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1335
      .br (.ne (.var "sv") (.var "tk")) 1340,   -- 1336
      .prim "pause",   -- 1337
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1338
      .jmp 1336,   -- 1339
      .choose "more" (.lit 2),   -- 1340
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1341
      .br (.eq (.var "cnt") (.lit 0)) 1344,   -- 1342
      .jmp 1354,   -- 1343
      .choose "t" (.lit 9),   -- 1344
      .load "m" (Ref.at "onts" (.var "t")),   -- 1345
      .br (.ne (.var "m") (.var "l")) 1350,   -- 1346
      .choose "t" (.lit 9),   -- 1347
      .load "m" (Ref.at "onts" (.var "t")),   -- 1348
      .jmp 1346,   -- 1349
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1350
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1351
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1352
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1353
      .br (.eq (.var "more") (.lit 0)) 1357,   -- 1354
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1355
      .jmp 1357,   -- 1356
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1357
      .prim "preempt_enable",   -- 1358
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 1359
      .jmp 1411,   -- 1360
      .jmp 1362,   -- 1361
      .load "of" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1362
      .br (.ne (.var "of") (.var "f")) 1367,   -- 1363
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1364
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 1365
      .jmp 1368,   -- 1366
      .assign "of" (.sym "NULL" 0),   -- 1367
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 1368
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1369
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1370
      .br (.eq (.var "w") (.lit 0)) 1374,   -- 1371
      .jmp 1401,   -- 1372
      .jmp 1374,   -- 1373
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1374
      .prim "preempt_disable",   -- 1375
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1376
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1377
      .br (.ne (.var "sv") (.var "tk")) 1382,   -- 1378
      .prim "pause",   -- 1379
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1380
      .jmp 1378,   -- 1381
      .choose "more" (.lit 2),   -- 1382
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1383
      .br (.eq (.var "cnt") (.lit 0)) 1386,   -- 1384
      .jmp 1396,   -- 1385
      .choose "t" (.lit 9),   -- 1386
      .load "m" (Ref.at "onts" (.var "t")),   -- 1387
      .br (.ne (.var "m") (.var "l")) 1392,   -- 1388
      .choose "t" (.lit 9),   -- 1389
      .load "m" (Ref.at "onts" (.var "t")),   -- 1390
      .jmp 1388,   -- 1391
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1392
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1393
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1394
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1395
      .br (.eq (.var "more") (.lit 0)) 1399,   -- 1396
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1397
      .jmp 1399,   -- 1398
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1399
      .prim "preempt_enable",   -- 1400
      .br (.ne (.var "of") (.sym "NULL" 0)) 1409,   -- 1401
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 1402
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1403
      .br (.ne (.var "sn") (.var "ov")) 1408,   -- 1404
      .assign "ov" (.var "sn"),   -- 1405
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1406
      .jmp 1404,   -- 1407
      .jmp 1409,   -- 1408
      .assign "r" (.var "newfd"),   -- 1409
      .jmp 1411,   -- 1410
      .assign "cr" (.var "r"),   -- 1411
      .assign "g_" (.lit 0),   -- 1412
      .jmp 1414,   -- 1413
      .jmp 1681,   -- 1414
      .br (.ne (.var "tab") (.lit 0)) 1681,   -- 1415
      .prim "(void)mode",   -- 1416
      .assign "ot" (.var "tab"),   -- 1417
      .br (.eq (.var "ot") (.sym "NULL" 0)) 1421,   -- 1418
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 1419
      .jmp 1680,   -- 1420
      .choose "v" (.lit 2),   -- 1421
      .choose "cr" (.lit 18446744073709551616),   -- 1422
      .br (.ne (.var "v") (.sym "NULL" 0)) 1674,   -- 1423
      .choose "cok" (.lit 2),   -- 1424
      .br (.ne (.var "cok") (.lit 0)) 1430,   -- 1425
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1426
      .assign "vputv" (.var "v"),   -- 1427
      .assign "cr" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 1428
      .jmp 1673,   -- 1429
      .choose "cok" (.lit 2),   -- 1430
      .br (.ne (.var "cok") (.lit 0)) 1436,   -- 1431
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1432
      .assign "vputv" (.var "v"),   -- 1433
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1434
      .jmp 1673,   -- 1435
      .choose "cok" (.lit 2),   -- 1436
      .br (.ne (.var "cok") (.lit 0)) 1442,   -- 1437
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1438
      .assign "vputv" (.var "v"),   -- 1439
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 1440
      .jmp 1673,   -- 1441
      .choose "cok" (.lit 2),   -- 1442
      .br (.ne (.var "cok") (.lit 0)) 1448,   -- 1443
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1444
      .assign "vputv" (.var "v"),   -- 1445
      .assign "cr" (.sym "ERR(EISDIR)" 18446744073709551595),   -- 1446
      .jmp 1673,   -- 1447
      .assign "ff" (.sym "NULL" 0),   -- 1448
      .assign "op" (.lit 5),   -- 1449
      .choose "nf" (.lit 3),   -- 1450
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1451
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1452
      .assign "cr" (.mul (.sym "ERR(ENFILE)" 18446744073709551593) (.sub (.lit 1) (.sub (.lit 1) (.var "ok")))),   -- 1453
      .br (.eq (.var "ok") (.lit 0)) 1457,   -- 1454
      .assign "ff" (.var "nf"),   -- 1455
      .jmp 1457,   -- 1456
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1457
      .assign "vputv" (.var "v"),   -- 1458
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 1673,   -- 1459
      .assign "fdt" (.var "tab"),   -- 1460
      .assign "f" (.var "nf"),   -- 1461
      .choose "cloexec" (.lit 2),   -- 1462
      .choose "minfd" (.lit 1025),   -- 1463
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1464
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1656,   -- 1465
      .assign "l" (.var "fdt"),   -- 1466
      .assign "me" .cpu,   -- 1467
      .load "self" (Ref.at "current" (.var "me")),   -- 1468
      .br .tt 1505,   -- 1469
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1470
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1474,   -- 1471
      .jmp 1505,   -- 1472
      .jmp 1474,   -- 1473
      .load "st" (Ref.at "state" (.var "old")),   -- 1474
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1478,   -- 1475
      .prim "pause",   -- 1476
      .jmp 1504,   -- 1477
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1478
      .prim "preempt_disable",   -- 1479
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1480
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1481
      .br (.ne (.var "sv") (.var "tk")) 1486,   -- 1482
      .prim "pause",   -- 1483
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1484
      .jmp 1482,   -- 1485
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1486
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1487
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1493,   -- 1488
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1489
      .prim "preempt_enable",   -- 1490
      .jmp 1505,   -- 1491
      .jmp 1504,   -- 1492
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1493
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1494
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1495
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1496
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1497
      .load "st2" (Ref.at "state" (.var "self")),   -- 1498
      .br (.eq (.var "st2") (.lit 0)) 1503,   -- 1499
      .prim "pause",   -- 1500
      .load "st2" (Ref.at "state" (.var "self")),   -- 1501
      .jmp 1499,   -- 1502
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1503
      .jmp 1469,   -- 1504
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1505
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1506
      .assign "i" (.var "minfd"),   -- 1507
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1623,   -- 1508
      .br (.lt (.var "i") (.var "n")) 1552,   -- 1509
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1510
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1511
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1550,   -- 1512
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1513
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1514
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1515
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1516
      .br (.eq (.var "w") (.lit 0)) 1520,   -- 1517
      .jmp 1547,   -- 1518
      .jmp 1520,   -- 1519
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1520
      .prim "preempt_disable",   -- 1521
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1522
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1523
      .br (.ne (.var "sv") (.var "tk")) 1528,   -- 1524
      .prim "pause",   -- 1525
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1526
      .jmp 1524,   -- 1527
      .choose "more" (.lit 2),   -- 1528
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1529
      .br (.eq (.var "cnt") (.lit 0)) 1532,   -- 1530
      .jmp 1542,   -- 1531
      .choose "t" (.lit 9),   -- 1532
      .load "m" (Ref.at "onts" (.var "t")),   -- 1533
      .br (.ne (.var "m") (.var "l")) 1538,   -- 1534
      .choose "t" (.lit 9),   -- 1535
      .load "m" (Ref.at "onts" (.var "t")),   -- 1536
      .jmp 1534,   -- 1537
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1538
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1539
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1540
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1541
      .br (.eq (.var "more") (.lit 0)) 1545,   -- 1542
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1543
      .jmp 1545,   -- 1544
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1545
      .prim "preempt_enable",   -- 1546
      .assign "r" (.var "i"),   -- 1547
      .jmp 1657,   -- 1548
      .jmp 1550,   -- 1549
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1550
      .jmp 1622,   -- 1551
      .assign "gr" (.lit 0),   -- 1552
      .choose "ns" (.lit 5),   -- 1553
      .br (.ne (.var "ns") (.lit 0)) 1567,   -- 1554
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1555
      .br (.eq (.var "sk") (.lit 0)) 1565,   -- 1556
      .assign "j" (.lit 0),   -- 1557
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1564,   -- 1558
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1559
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1560
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1561
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1562
      .jmp 1558,   -- 1563
      .jmp 1566,   -- 1564
      .assign "ns" (.lit 0),   -- 1565
      .jmp 1567,   -- 1566
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1584,   -- 1567
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1568
      .assign "j" (.lit 0),   -- 1569
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1579,   -- 1570
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1571
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1572
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1573
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1574
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1575
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1576
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1577
      .jmp 1570,   -- 1578
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1579
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1580
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1581
      .assign "gr" (.lit 1),   -- 1582
      .jmp 1584,   -- 1583
      .br (.eq (.var "gr") (.lit 0)) 1620,   -- 1584
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1585
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1586
      .br (.eq (.var "w") (.lit 0)) 1590,   -- 1587
      .jmp 1617,   -- 1588
      .jmp 1590,   -- 1589
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1590
      .prim "preempt_disable",   -- 1591
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1592
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1593
      .br (.ne (.var "sv") (.var "tk")) 1598,   -- 1594
      .prim "pause",   -- 1595
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1596
      .jmp 1594,   -- 1597
      .choose "more" (.lit 2),   -- 1598
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1599
      .br (.eq (.var "cnt") (.lit 0)) 1602,   -- 1600
      .jmp 1612,   -- 1601
      .choose "t" (.lit 9),   -- 1602
      .load "m" (Ref.at "onts" (.var "t")),   -- 1603
      .br (.ne (.var "m") (.var "l")) 1608,   -- 1604
      .choose "t" (.lit 9),   -- 1605
      .load "m" (Ref.at "onts" (.var "t")),   -- 1606
      .jmp 1604,   -- 1607
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1608
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1609
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1610
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1611
      .br (.eq (.var "more") (.lit 0)) 1615,   -- 1612
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1613
      .jmp 1615,   -- 1614
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1615
      .prim "preempt_enable",   -- 1616
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1617
      .jmp 1657,   -- 1618
      .jmp 1620,   -- 1619
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1620
      .assign "n" (.sym "FD_MAX" 1024),   -- 1621
      .jmp 1508,   -- 1622
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1623
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1624
      .br (.eq (.var "w") (.lit 0)) 1628,   -- 1625
      .jmp 1655,   -- 1626
      .jmp 1628,   -- 1627
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1628
      .prim "preempt_disable",   -- 1629
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1630
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1631
      .br (.ne (.var "sv") (.var "tk")) 1636,   -- 1632
      .prim "pause",   -- 1633
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1634
      .jmp 1632,   -- 1635
      .choose "more" (.lit 2),   -- 1636
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1637
      .br (.eq (.var "cnt") (.lit 0)) 1640,   -- 1638
      .jmp 1650,   -- 1639
      .choose "t" (.lit 9),   -- 1640
      .load "m" (Ref.at "onts" (.var "t")),   -- 1641
      .br (.ne (.var "m") (.var "l")) 1646,   -- 1642
      .choose "t" (.lit 9),   -- 1643
      .load "m" (Ref.at "onts" (.var "t")),   -- 1644
      .jmp 1642,   -- 1645
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1646
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1647
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1648
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1649
      .br (.eq (.var "more") (.lit 0)) 1653,   -- 1650
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1651
      .jmp 1653,   -- 1652
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1653
      .prim "preempt_enable",   -- 1654
      .jmp 1657,   -- 1655
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1656
      .assign "cr" (.var "r"),   -- 1657
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1672,   -- 1658
      .assign "pf" (.var "f"),   -- 1659
      .assign "g_" (.lit 0),   -- 1660
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1661
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1662
      .br (.ne (.var "sn") (.var "ov")) 1667,   -- 1663
      .assign "ov" (.var "sn"),   -- 1664
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1665
      .jmp 1663,   -- 1666
      .assign "pf" (.lit 0),   -- 1667
      .assign "g_" (.lit 0),   -- 1668
      .assign "g_" (.lit 0),   -- 1669
      .assign "g_" (.lit 0),   -- 1670
      .jmp 1672,   -- 1671
      .jmp 1673,   -- 1672
      .jmp 1680,   -- 1673
      .br (.eq (.var "cr") (.sym "ERR(ENOENT)" 18446744073709551614)) 1680,   -- 1674
      .choose "cok" (.lit 2),   -- 1675
      .br (.ne (.var "cok") (.lit 0)) 1679,   -- 1676
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 1677
      .jmp 1679,   -- 1678
      .jmp 1680,   -- 1679
      .jmp 1681,   -- 1680
      .choose "again" (.lit 2),   -- 1681
      .jmp 4,   -- 1682
      .choose "op" (.lit 13),   -- 1683
      .br (.eq (.var "op") (.lit 0)) 1719,   -- 1684
      .br (.eq (.var "tab") (.lit 0)) 1718,   -- 1685
      .assign "nt" (.lit 0),   -- 1686
      .choose "ns" (.lit 5),   -- 1687
      .br (.ne (.var "ns") (.lit 0)) 1701,   -- 1688
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1689
      .br (.eq (.var "sk") (.lit 0)) 1699,   -- 1690
      .assign "j" (.lit 0),   -- 1691
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1698,   -- 1692
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1693
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1694
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1695
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1696
      .jmp 1692,   -- 1697
      .jmp 1700,   -- 1698
      .assign "ns" (.lit 0),   -- 1699
      .jmp 1701,   -- 1700
      .br (.ne (.var "ns") (.lit 0)) 1716,   -- 1701
      .choose "nt" (.lit 4),   -- 1702
      .br (.ne (.var "nt") (.lit 0)) 1712,   -- 1703
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 1704
      .br (.eq (.var "ok") (.lit 0)) 1710,   -- 1705
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 1706
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 1707
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 1708
      .jmp 1711,   -- 1709
      .assign "nt" (.lit 0),   -- 1710
      .jmp 1712,   -- 1711
      .br (.eq (.var "nt") (.lit 0)) 1715,   -- 1712
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 1713
      .jmp 1715,   -- 1714
      .jmp 1716,   -- 1715
      .assign "tab" (.var "nt"),   -- 1716
      .jmp 1718,   -- 1717
      .jmp 3420,   -- 1718
      .br (.eq (.var "op") (.lit 1)) 1912,   -- 1719
      .br (.ne (.var "tab") (.lit 0)) 1911,   -- 1720
      .assign "src" (.var "tab"),   -- 1721
      .assign "l" (.var "src"),   -- 1722
      .assign "me" .cpu,   -- 1723
      .load "self" (Ref.at "current" (.var "me")),   -- 1724
      .br .tt 1761,   -- 1725
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1726
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1730,   -- 1727
      .jmp 1761,   -- 1728
      .jmp 1730,   -- 1729
      .load "st" (Ref.at "state" (.var "old")),   -- 1730
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1734,   -- 1731
      .prim "pause",   -- 1732
      .jmp 1760,   -- 1733
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1734
      .prim "preempt_disable",   -- 1735
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1736
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1737
      .br (.ne (.var "sv") (.var "tk")) 1742,   -- 1738
      .prim "pause",   -- 1739
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1740
      .jmp 1738,   -- 1741
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1742
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1743
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1749,   -- 1744
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1745
      .prim "preempt_enable",   -- 1746
      .jmp 1761,   -- 1747
      .jmp 1760,   -- 1748
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1749
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1750
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1751
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1752
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1753
      .load "st2" (Ref.at "state" (.var "self")),   -- 1754
      .br (.eq (.var "st2") (.lit 0)) 1759,   -- 1755
      .prim "pause",   -- 1756
      .load "st2" (Ref.at "state" (.var "self")),   -- 1757
      .jmp 1755,   -- 1758
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1759
      .jmp 1725,   -- 1760
      .load "sl" (Ref.at "stor" (.var "src")),   -- 1761
      .load "n" (Ref.at "cap" (.var "src")),   -- 1762
      .br (.lt (.sym "FD_SMALL" 64) (.var "n")) 1795,   -- 1763
      .assign "nt" (.lit 0),   -- 1764
      .choose "ns" (.lit 5),   -- 1765
      .br (.ne (.var "ns") (.lit 0)) 1779,   -- 1766
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1767
      .br (.eq (.var "sk") (.lit 0)) 1777,   -- 1768
      .assign "j" (.lit 0),   -- 1769
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1776,   -- 1770
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1771
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1772
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1773
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1774
      .jmp 1770,   -- 1775
      .jmp 1778,   -- 1776
      .assign "ns" (.lit 0),   -- 1777
      .jmp 1779,   -- 1778
      .br (.ne (.var "ns") (.lit 0)) 1794,   -- 1779
      .choose "nt" (.lit 4),   -- 1780
      .br (.ne (.var "nt") (.lit 0)) 1790,   -- 1781
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 1782
      .br (.eq (.var "ok") (.lit 0)) 1788,   -- 1783
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_MAX" 1024),   -- 1784
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 1785
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 1786
      .jmp 1789,   -- 1787
      .assign "nt" (.lit 0),   -- 1788
      .jmp 1790,   -- 1789
      .br (.eq (.var "nt") (.lit 0)) 1793,   -- 1790
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 1791
      .jmp 1793,   -- 1792
      .jmp 1794,   -- 1793
      .jmp 1825,   -- 1794
      .assign "nt" (.lit 0),   -- 1795
      .choose "ns" (.lit 5),   -- 1796
      .br (.ne (.var "ns") (.lit 0)) 1810,   -- 1797
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1798
      .br (.eq (.var "sk") (.lit 0)) 1808,   -- 1799
      .assign "j" (.lit 0),   -- 1800
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1807,   -- 1801
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1802
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1803
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1804
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1805
      .jmp 1801,   -- 1806
      .jmp 1809,   -- 1807
      .assign "ns" (.lit 0),   -- 1808
      .jmp 1810,   -- 1809
      .br (.ne (.var "ns") (.lit 0)) 1825,   -- 1810
      .choose "nt" (.lit 4),   -- 1811
      .br (.ne (.var "nt") (.lit 0)) 1821,   -- 1812
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 1813
      .br (.eq (.var "ok") (.lit 0)) 1819,   -- 1814
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 1815
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 1816
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 1817
      .jmp 1820,   -- 1818
      .assign "nt" (.lit 0),   -- 1819
      .jmp 1821,   -- 1820
      .br (.eq (.var "nt") (.lit 0)) 1824,   -- 1821
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 1822
      .jmp 1824,   -- 1823
      .jmp 1825,   -- 1824
      .br (.eq (.var "nt") (.sym "NULL" 0)) 1860,   -- 1825
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1826
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1827
      .br (.eq (.var "w") (.lit 0)) 1831,   -- 1828
      .jmp 1858,   -- 1829
      .jmp 1831,   -- 1830
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1831
      .prim "preempt_disable",   -- 1832
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1833
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1834
      .br (.ne (.var "sv") (.var "tk")) 1839,   -- 1835
      .prim "pause",   -- 1836
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1837
      .jmp 1835,   -- 1838
      .choose "more" (.lit 2),   -- 1839
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1840
      .br (.eq (.var "cnt") (.lit 0)) 1843,   -- 1841
      .jmp 1853,   -- 1842
      .choose "t" (.lit 9),   -- 1843
      .load "m" (Ref.at "onts" (.var "t")),   -- 1844
      .br (.ne (.var "m") (.var "l")) 1849,   -- 1845
      .choose "t" (.lit 9),   -- 1846
      .load "m" (Ref.at "onts" (.var "t")),   -- 1847
      .jmp 1845,   -- 1848
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1849
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1850
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1851
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1852
      .br (.eq (.var "more") (.lit 0)) 1856,   -- 1853
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1854
      .jmp 1856,   -- 1855
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1856
      .prim "preempt_enable",   -- 1857
      .jmp 1904,   -- 1858
      .jmp 1860,   -- 1859
      .load "nsl" (Ref.at "stor" (.var "nt")),   -- 1860
      .assign "i" (.lit 0),   -- 1861
      .br (.lt (.var "i") (.var "n")) 1872,   -- 1862
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1863
      .br (.ne (.var "f") (.sym "NULL" 0)) 1868,   -- 1864
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1865
      .store (Ref.at "pslot" (.add (.mul (.var "nsl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1866
      .jmp 1868,   -- 1867
      .load "e" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1868
      .store (Ref.at "pclx" (.add (.mul (.var "nsl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 1869
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1870
      .jmp 1862,   -- 1871
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1872
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1873
      .br (.eq (.var "w") (.lit 0)) 1877,   -- 1874
      .jmp 1904,   -- 1875
      .jmp 1877,   -- 1876
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1877
      .prim "preempt_disable",   -- 1878
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1879
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1880
      .br (.ne (.var "sv") (.var "tk")) 1885,   -- 1881
      .prim "pause",   -- 1882
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1883
      .jmp 1881,   -- 1884
      .choose "more" (.lit 2),   -- 1885
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1886
      .br (.eq (.var "cnt") (.lit 0)) 1889,   -- 1887
      .jmp 1899,   -- 1888
      .choose "t" (.lit 9),   -- 1889
      .load "m" (Ref.at "onts" (.var "t")),   -- 1890
      .br (.ne (.var "m") (.var "l")) 1895,   -- 1891
      .choose "t" (.lit 9),   -- 1892
      .load "m" (Ref.at "onts" (.var "t")),   -- 1893
      .jmp 1891,   -- 1894
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1895
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1896
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1897
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 1898
      .br (.eq (.var "more") (.lit 0)) 1902,   -- 1899
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1900
      .jmp 1902,   -- 1901
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1902
      .prim "preempt_enable",   -- 1903
      .br (.ne (.var "nt") (.lit 0)) 1910,   -- 1904
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 1905
      .br (.ne (.var "bx") (.lit 0)) 1909,   -- 1906
      .assign "pt" (.var "nt"),   -- 1907
      .jmp 1909,   -- 1908
      .jmp 1910,   -- 1909
      .jmp 1911,   -- 1910
      .jmp 3420,   -- 1911
      .br (.eq (.var "op") (.lit 2)) 1922,   -- 1912
      .br (.ne (.var "tab") (.lit 0)) 1921,   -- 1913
      .assign "fdt" (.var "tab"),   -- 1914
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 1915
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 1916
      .br (.ne (.var "bx") (.lit 0)) 1920,   -- 1917
      .assign "pt" (.var "tab"),   -- 1918
      .jmp 1920,   -- 1919
      .jmp 1921,   -- 1920
      .jmp 3420,   -- 1921
      .br (.eq (.var "op") (.lit 3)) 1927,   -- 1922
      .br (.eq (.var "tab") (.lit 0)) 1926,   -- 1923
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 1924
      .jmp 1926,   -- 1925
      .jmp 3420,   -- 1926
      .br (.eq (.var "op") (.lit 4)) 1933,   -- 1927
      .br (.ne (.var "tab") (.lit 0)) 1932,   -- 1928
      .assign "pt" (.var "tab"),   -- 1929
      .assign "tab" (.lit 0),   -- 1930
      .jmp 1932,   -- 1931
      .jmp 3420,   -- 1932
      .br (.eq (.var "op") (.lit 5)) 2142,   -- 1933
      .br (.ne (.var "tab") (.lit 0)) 2141,   -- 1934
      .choose "nf" (.lit 3),   -- 1935
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1936
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1937
      .br (.eq (.var "ok") (.lit 0)) 2140,   -- 1938
      .assign "fdt" (.var "tab"),   -- 1939
      .assign "f" (.var "nf"),   -- 1940
      .choose "cloexec" (.lit 2),   -- 1941
      .choose "minfd" (.lit 1025),   -- 1942
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1943
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2135,   -- 1944
      .assign "l" (.var "fdt"),   -- 1945
      .assign "me" .cpu,   -- 1946
      .load "self" (Ref.at "current" (.var "me")),   -- 1947
      .br .tt 1984,   -- 1948
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1949
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1953,   -- 1950
      .jmp 1984,   -- 1951
      .jmp 1953,   -- 1952
      .load "st" (Ref.at "state" (.var "old")),   -- 1953
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1957,   -- 1954
      .prim "pause",   -- 1955
      .jmp 1983,   -- 1956
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1957
      .prim "preempt_disable",   -- 1958
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1959
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1960
      .br (.ne (.var "sv") (.var "tk")) 1965,   -- 1961
      .prim "pause",   -- 1962
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1963
      .jmp 1961,   -- 1964
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1965
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1966
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1972,   -- 1967
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1968
      .prim "preempt_enable",   -- 1969
      .jmp 1984,   -- 1970
      .jmp 1983,   -- 1971
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1972
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1973
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1974
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1975
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1976
      .load "st2" (Ref.at "state" (.var "self")),   -- 1977
      .br (.eq (.var "st2") (.lit 0)) 1982,   -- 1978
      .prim "pause",   -- 1979
      .load "st2" (Ref.at "state" (.var "self")),   -- 1980
      .jmp 1978,   -- 1981
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1982
      .jmp 1948,   -- 1983
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1984
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1985
      .assign "i" (.var "minfd"),   -- 1986
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2102,   -- 1987
      .br (.lt (.var "i") (.var "n")) 2031,   -- 1988
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1989
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1990
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 2029,   -- 1991
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1992
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1993
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1994
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1995
      .br (.eq (.var "w") (.lit 0)) 1999,   -- 1996
      .jmp 2026,   -- 1997
      .jmp 1999,   -- 1998
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1999
      .prim "preempt_disable",   -- 2000
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2001
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2002
      .br (.ne (.var "sv") (.var "tk")) 2007,   -- 2003
      .prim "pause",   -- 2004
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2005
      .jmp 2003,   -- 2006
      .choose "more" (.lit 2),   -- 2007
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2008
      .br (.eq (.var "cnt") (.lit 0)) 2011,   -- 2009
      .jmp 2021,   -- 2010
      .choose "t" (.lit 9),   -- 2011
      .load "m" (Ref.at "onts" (.var "t")),   -- 2012
      .br (.ne (.var "m") (.var "l")) 2017,   -- 2013
      .choose "t" (.lit 9),   -- 2014
      .load "m" (Ref.at "onts" (.var "t")),   -- 2015
      .jmp 2013,   -- 2016
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2017
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2018
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2019
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2020
      .br (.eq (.var "more") (.lit 0)) 2024,   -- 2021
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2022
      .jmp 2024,   -- 2023
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2024
      .prim "preempt_enable",   -- 2025
      .assign "r" (.var "i"),   -- 2026
      .jmp 2136,   -- 2027
      .jmp 2029,   -- 2028
      .assign "i" (.add (.var "i") (.lit 1)),   -- 2029
      .jmp 2101,   -- 2030
      .assign "gr" (.lit 0),   -- 2031
      .choose "ns" (.lit 5),   -- 2032
      .br (.ne (.var "ns") (.lit 0)) 2046,   -- 2033
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 2034
      .br (.eq (.var "sk") (.lit 0)) 2044,   -- 2035
      .assign "j" (.lit 0),   -- 2036
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 2043,   -- 2037
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2038
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2039
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2040
      .assign "j" (.add (.var "j") (.lit 1)),   -- 2041
      .jmp 2037,   -- 2042
      .jmp 2045,   -- 2043
      .assign "ns" (.lit 0),   -- 2044
      .jmp 2046,   -- 2045
      .br (.ne (.var "ns") (.sym "NULL" 0)) 2063,   -- 2046
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 2047
      .assign "j" (.lit 0),   -- 2048
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 2058,   -- 2049
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2050
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 2051
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2052
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 2053
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2054
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 2055
      .assign "j" (.add (.var "j") (.lit 1)),   -- 2056
      .jmp 2049,   -- 2057
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 2058
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 2059
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 2060
      .assign "gr" (.lit 1),   -- 2061
      .jmp 2063,   -- 2062
      .br (.eq (.var "gr") (.lit 0)) 2099,   -- 2063
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2064
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2065
      .br (.eq (.var "w") (.lit 0)) 2069,   -- 2066
      .jmp 2096,   -- 2067
      .jmp 2069,   -- 2068
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2069
      .prim "preempt_disable",   -- 2070
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2071
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2072
      .br (.ne (.var "sv") (.var "tk")) 2077,   -- 2073
      .prim "pause",   -- 2074
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2075
      .jmp 2073,   -- 2076
      .choose "more" (.lit 2),   -- 2077
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2078
      .br (.eq (.var "cnt") (.lit 0)) 2081,   -- 2079
      .jmp 2091,   -- 2080
      .choose "t" (.lit 9),   -- 2081
      .load "m" (Ref.at "onts" (.var "t")),   -- 2082
      .br (.ne (.var "m") (.var "l")) 2087,   -- 2083
      .choose "t" (.lit 9),   -- 2084
      .load "m" (Ref.at "onts" (.var "t")),   -- 2085
      .jmp 2083,   -- 2086
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2087
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2088
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2089
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2090
      .br (.eq (.var "more") (.lit 0)) 2094,   -- 2091
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2092
      .jmp 2094,   -- 2093
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2094
      .prim "preempt_enable",   -- 2095
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 2096
      .jmp 2136,   -- 2097
      .jmp 2099,   -- 2098
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2099
      .assign "n" (.sym "FD_MAX" 1024),   -- 2100
      .jmp 1987,   -- 2101
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2102
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2103
      .br (.eq (.var "w") (.lit 0)) 2107,   -- 2104
      .jmp 2134,   -- 2105
      .jmp 2107,   -- 2106
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2107
      .prim "preempt_disable",   -- 2108
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2109
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2110
      .br (.ne (.var "sv") (.var "tk")) 2115,   -- 2111
      .prim "pause",   -- 2112
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2113
      .jmp 2111,   -- 2114
      .choose "more" (.lit 2),   -- 2115
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2116
      .br (.eq (.var "cnt") (.lit 0)) 2119,   -- 2117
      .jmp 2129,   -- 2118
      .choose "t" (.lit 9),   -- 2119
      .load "m" (Ref.at "onts" (.var "t")),   -- 2120
      .br (.ne (.var "m") (.var "l")) 2125,   -- 2121
      .choose "t" (.lit 9),   -- 2122
      .load "m" (Ref.at "onts" (.var "t")),   -- 2123
      .jmp 2121,   -- 2124
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2125
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2126
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2127
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2128
      .br (.eq (.var "more") (.lit 0)) 2132,   -- 2129
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2130
      .jmp 2132,   -- 2131
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2132
      .prim "preempt_enable",   -- 2133
      .jmp 2136,   -- 2134
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2135
      .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 2138,   -- 2136
      .jmp 2139,   -- 2137
      .assign "pf" (.var "f"),   -- 2138
      .jmp 2140,   -- 2139
      .jmp 2141,   -- 2140
      .jmp 3420,   -- 2141
      .br (.eq (.var "op") (.lit 6)) 2231,   -- 2142
      .br (.ne (.var "tab") (.lit 0)) 2230,   -- 2143
      .assign "fdt" (.var "tab"),   -- 2144
      .choose "fd" (.lit 1025),   -- 2145
      .assign "f" (.sym "NULL" 0),   -- 2146
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2228,   -- 2147
      .assign "l" (.var "fdt"),   -- 2148
      .assign "me" .cpu,   -- 2149
      .load "self" (Ref.at "current" (.var "me")),   -- 2150
      .br .tt 2187,   -- 2151
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2152
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2156,   -- 2153
      .jmp 2187,   -- 2154
      .jmp 2156,   -- 2155
      .load "st" (Ref.at "state" (.var "old")),   -- 2156
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2160,   -- 2157
      .prim "pause",   -- 2158
      .jmp 2186,   -- 2159
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2160
      .prim "preempt_disable",   -- 2161
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2162
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2163
      .br (.ne (.var "sv") (.var "tk")) 2168,   -- 2164
      .prim "pause",   -- 2165
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2166
      .jmp 2164,   -- 2167
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2168
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2169
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2175,   -- 2170
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2171
      .prim "preempt_enable",   -- 2172
      .jmp 2187,   -- 2173
      .jmp 2186,   -- 2174
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2175
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2176
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2177
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2178
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2179
      .load "st2" (Ref.at "state" (.var "self")),   -- 2180
      .br (.eq (.var "st2") (.lit 0)) 2185,   -- 2181
      .prim "pause",   -- 2182
      .load "st2" (Ref.at "state" (.var "self")),   -- 2183
      .jmp 2181,   -- 2184
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2185
      .jmp 2151,   -- 2186
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2187
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 2188
      .br (.lt (.var "fd") (.var "n")) 2195,   -- 2189
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2190
      .br (.ne (.var "f") (.sym "NULL" 0)) 2194,   -- 2191
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 2192
      .jmp 2194,   -- 2193
      .jmp 2195,   -- 2194
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2195
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2196
      .br (.eq (.var "w") (.lit 0)) 2200,   -- 2197
      .jmp 2227,   -- 2198
      .jmp 2200,   -- 2199
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2200
      .prim "preempt_disable",   -- 2201
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2202
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2203
      .br (.ne (.var "sv") (.var "tk")) 2208,   -- 2204
      .prim "pause",   -- 2205
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2206
      .jmp 2204,   -- 2207
      .choose "more" (.lit 2),   -- 2208
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2209
      .br (.eq (.var "cnt") (.lit 0)) 2212,   -- 2210
      .jmp 2222,   -- 2211
      .choose "t" (.lit 9),   -- 2212
      .load "m" (Ref.at "onts" (.var "t")),   -- 2213
      .br (.ne (.var "m") (.var "l")) 2218,   -- 2214
      .choose "t" (.lit 9),   -- 2215
      .load "m" (Ref.at "onts" (.var "t")),   -- 2216
      .jmp 2214,   -- 2217
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2218
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2219
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2220
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2221
      .br (.eq (.var "more") (.lit 0)) 2225,   -- 2222
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2223
      .jmp 2225,   -- 2224
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2225
      .prim "preempt_enable",   -- 2226
      .jmp 2228,   -- 2227
      .assign "pf" (.var "f"),   -- 2228
      .jmp 2230,   -- 2229
      .jmp 3420,   -- 2230
      .br (.eq (.var "op") (.lit 7)) 2328,   -- 2231
      .br (.ne (.var "tab") (.lit 0)) 2327,   -- 2232
      .assign "fdt" (.var "tab"),   -- 2233
      .choose "fd" (.lit 1025),   -- 2234
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2235
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2326,   -- 2236
      .assign "l" (.var "fdt"),   -- 2237
      .assign "me" .cpu,   -- 2238
      .load "self" (Ref.at "current" (.var "me")),   -- 2239
      .br .tt 2276,   -- 2240
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2241
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2245,   -- 2242
      .jmp 2276,   -- 2243
      .jmp 2245,   -- 2244
      .load "st" (Ref.at "state" (.var "old")),   -- 2245
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2249,   -- 2246
      .prim "pause",   -- 2247
      .jmp 2275,   -- 2248
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2249
      .prim "preempt_disable",   -- 2250
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2251
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2252
      .br (.ne (.var "sv") (.var "tk")) 2257,   -- 2253
      .prim "pause",   -- 2254
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2255
      .jmp 2253,   -- 2256
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2257
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2258
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2264,   -- 2259
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2260
      .prim "preempt_enable",   -- 2261
      .jmp 2276,   -- 2262
      .jmp 2275,   -- 2263
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2264
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2265
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2266
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2267
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2268
      .load "st2" (Ref.at "state" (.var "self")),   -- 2269
      .br (.eq (.var "st2") (.lit 0)) 2274,   -- 2270
      .prim "pause",   -- 2271
      .load "st2" (Ref.at "state" (.var "self")),   -- 2272
      .jmp 2270,   -- 2273
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2274
      .jmp 2240,   -- 2275
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2276
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 2277
      .br (.lt (.var "fd") (.var "n")) 2283,   -- 2278
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2279
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 2280
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2281
      .jmp 2284,   -- 2282
      .assign "f" (.sym "NULL" 0),   -- 2283
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2284
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2285
      .br (.eq (.var "w") (.lit 0)) 2289,   -- 2286
      .jmp 2316,   -- 2287
      .jmp 2289,   -- 2288
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2289
      .prim "preempt_disable",   -- 2290
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2291
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2292
      .br (.ne (.var "sv") (.var "tk")) 2297,   -- 2293
      .prim "pause",   -- 2294
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2295
      .jmp 2293,   -- 2296
      .choose "more" (.lit 2),   -- 2297
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2298
      .br (.eq (.var "cnt") (.lit 0)) 2301,   -- 2299
      .jmp 2311,   -- 2300
      .choose "t" (.lit 9),   -- 2301
      .load "m" (Ref.at "onts" (.var "t")),   -- 2302
      .br (.ne (.var "m") (.var "l")) 2307,   -- 2303
      .choose "t" (.lit 9),   -- 2304
      .load "m" (Ref.at "onts" (.var "t")),   -- 2305
      .jmp 2303,   -- 2306
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2307
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2308
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2309
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2310
      .br (.eq (.var "more") (.lit 0)) 2314,   -- 2311
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2312
      .jmp 2314,   -- 2313
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2314
      .prim "preempt_enable",   -- 2315
      .br (.ne (.var "f") (.sym "NULL" 0)) 2325,   -- 2316
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 2317
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2318
      .br (.ne (.var "sn") (.var "ov")) 2323,   -- 2319
      .assign "ov" (.var "sn"),   -- 2320
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2321
      .jmp 2319,   -- 2322
      .assign "r" (.lit 0),   -- 2323
      .jmp 2325,   -- 2324
      .jmp 2326,   -- 2325
      .jmp 2327,   -- 2326
      .jmp 3420,   -- 2327
      .br (.eq (.var "op") (.lit 8)) 2576,   -- 2328
      .br (.ne (.var "tab") (.lit 0)) 2575,   -- 2329
      .assign "fdt" (.var "tab"),   -- 2330
      .choose "oldfd" (.lit 1025),   -- 2331
      .choose "newfd" (.lit 1025),   -- 2332
      .choose "cloexec" (.lit 2),   -- 2333
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2334
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 2574,   -- 2335
      .assign "l" (.var "fdt"),   -- 2336
      .assign "me" .cpu,   -- 2337
      .load "self" (Ref.at "current" (.var "me")),   -- 2338
      .br .tt 2375,   -- 2339
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2340
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2344,   -- 2341
      .jmp 2375,   -- 2342
      .jmp 2344,   -- 2343
      .load "st" (Ref.at "state" (.var "old")),   -- 2344
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2348,   -- 2345
      .prim "pause",   -- 2346
      .jmp 2374,   -- 2347
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2348
      .prim "preempt_disable",   -- 2349
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2350
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2351
      .br (.ne (.var "sv") (.var "tk")) 2356,   -- 2352
      .prim "pause",   -- 2353
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2354
      .jmp 2352,   -- 2355
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2356
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2357
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2363,   -- 2358
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2359
      .prim "preempt_enable",   -- 2360
      .jmp 2375,   -- 2361
      .jmp 2374,   -- 2362
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2363
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2364
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2365
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2366
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2367
      .load "st2" (Ref.at "state" (.var "self")),   -- 2368
      .br (.eq (.var "st2") (.lit 0)) 2373,   -- 2369
      .prim "pause",   -- 2370
      .load "st2" (Ref.at "state" (.var "self")),   -- 2371
      .jmp 2369,   -- 2372
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2373
      .jmp 2339,   -- 2374
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2375
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 2376
      .br (.lt (.var "oldfd") (.var "n")) 2380,   -- 2377
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 2378
      .jmp 2381,   -- 2379
      .assign "f" (.sym "NULL" 0),   -- 2380
      .br (.eq (.var "f") (.sym "NULL" 0)) 2416,   -- 2381
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2382
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2383
      .br (.eq (.var "w") (.lit 0)) 2387,   -- 2384
      .jmp 2414,   -- 2385
      .jmp 2387,   -- 2386
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2387
      .prim "preempt_disable",   -- 2388
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2389
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2390
      .br (.ne (.var "sv") (.var "tk")) 2395,   -- 2391
      .prim "pause",   -- 2392
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2393
      .jmp 2391,   -- 2394
      .choose "more" (.lit 2),   -- 2395
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2396
      .br (.eq (.var "cnt") (.lit 0)) 2399,   -- 2397
      .jmp 2409,   -- 2398
      .choose "t" (.lit 9),   -- 2399
      .load "m" (Ref.at "onts" (.var "t")),   -- 2400
      .br (.ne (.var "m") (.var "l")) 2405,   -- 2401
      .choose "t" (.lit 9),   -- 2402
      .load "m" (Ref.at "onts" (.var "t")),   -- 2403
      .jmp 2401,   -- 2404
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2405
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2406
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2407
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2408
      .br (.eq (.var "more") (.lit 0)) 2412,   -- 2409
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2410
      .jmp 2412,   -- 2411
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2412
      .prim "preempt_enable",   -- 2413
      .jmp 2574,   -- 2414
      .jmp 2416,   -- 2415
      .br (.lt (.var "newfd") (.var "n")) 2418,   -- 2416
      .jmp 2488,   -- 2417
      .assign "gr" (.lit 0),   -- 2418
      .choose "ns" (.lit 5),   -- 2419
      .br (.ne (.var "ns") (.lit 0)) 2433,   -- 2420
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 2421
      .br (.eq (.var "sk") (.lit 0)) 2431,   -- 2422
      .assign "j" (.lit 0),   -- 2423
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 2430,   -- 2424
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2425
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2426
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2427
      .assign "j" (.add (.var "j") (.lit 1)),   -- 2428
      .jmp 2424,   -- 2429
      .jmp 2432,   -- 2430
      .assign "ns" (.lit 0),   -- 2431
      .jmp 2433,   -- 2432
      .br (.ne (.var "ns") (.sym "NULL" 0)) 2450,   -- 2433
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 2434
      .assign "j" (.lit 0),   -- 2435
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 2445,   -- 2436
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2437
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 2438
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2439
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 2440
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2441
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 2442
      .assign "j" (.add (.var "j") (.lit 1)),   -- 2443
      .jmp 2436,   -- 2444
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 2445
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 2446
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 2447
      .assign "gr" (.lit 1),   -- 2448
      .jmp 2450,   -- 2449
      .br (.eq (.var "gr") (.lit 0)) 2486,   -- 2450
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2451
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2452
      .br (.eq (.var "w") (.lit 0)) 2456,   -- 2453
      .jmp 2483,   -- 2454
      .jmp 2456,   -- 2455
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2456
      .prim "preempt_disable",   -- 2457
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2458
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2459
      .br (.ne (.var "sv") (.var "tk")) 2464,   -- 2460
      .prim "pause",   -- 2461
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2462
      .jmp 2460,   -- 2463
      .choose "more" (.lit 2),   -- 2464
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2465
      .br (.eq (.var "cnt") (.lit 0)) 2468,   -- 2466
      .jmp 2478,   -- 2467
      .choose "t" (.lit 9),   -- 2468
      .load "m" (Ref.at "onts" (.var "t")),   -- 2469
      .br (.ne (.var "m") (.var "l")) 2474,   -- 2470
      .choose "t" (.lit 9),   -- 2471
      .load "m" (Ref.at "onts" (.var "t")),   -- 2472
      .jmp 2470,   -- 2473
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2474
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2475
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2476
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2477
      .br (.eq (.var "more") (.lit 0)) 2481,   -- 2478
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2479
      .jmp 2481,   -- 2480
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2481
      .prim "preempt_enable",   -- 2482
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 2483
      .jmp 2574,   -- 2484
      .jmp 2486,   -- 2485
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2486
      .assign "n" (.sym "FD_MAX" 1024),   -- 2487
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 2488
      .br (.ne (.var "rv") (.lit 0)) 2525,   -- 2489
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2490
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2491
      .br (.eq (.var "w") (.lit 0)) 2495,   -- 2492
      .jmp 2522,   -- 2493
      .jmp 2495,   -- 2494
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2495
      .prim "preempt_disable",   -- 2496
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2497
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2498
      .br (.ne (.var "sv") (.var "tk")) 2503,   -- 2499
      .prim "pause",   -- 2500
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2501
      .jmp 2499,   -- 2502
      .choose "more" (.lit 2),   -- 2503
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2504
      .br (.eq (.var "cnt") (.lit 0)) 2507,   -- 2505
      .jmp 2517,   -- 2506
      .choose "t" (.lit 9),   -- 2507
      .load "m" (Ref.at "onts" (.var "t")),   -- 2508
      .br (.ne (.var "m") (.var "l")) 2513,   -- 2509
      .choose "t" (.lit 9),   -- 2510
      .load "m" (Ref.at "onts" (.var "t")),   -- 2511
      .jmp 2509,   -- 2512
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2513
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2514
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2515
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2516
      .br (.eq (.var "more") (.lit 0)) 2520,   -- 2517
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2518
      .jmp 2520,   -- 2519
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2520
      .prim "preempt_enable",   -- 2521
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 2522
      .jmp 2574,   -- 2523
      .jmp 2525,   -- 2524
      .load "of" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 2525
      .br (.ne (.var "of") (.var "f")) 2530,   -- 2526
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 2527
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 2528
      .jmp 2531,   -- 2529
      .assign "of" (.sym "NULL" 0),   -- 2530
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 2531
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2532
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2533
      .br (.eq (.var "w") (.lit 0)) 2537,   -- 2534
      .jmp 2564,   -- 2535
      .jmp 2537,   -- 2536
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2537
      .prim "preempt_disable",   -- 2538
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2539
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2540
      .br (.ne (.var "sv") (.var "tk")) 2545,   -- 2541
      .prim "pause",   -- 2542
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2543
      .jmp 2541,   -- 2544
      .choose "more" (.lit 2),   -- 2545
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2546
      .br (.eq (.var "cnt") (.lit 0)) 2549,   -- 2547
      .jmp 2559,   -- 2548
      .choose "t" (.lit 9),   -- 2549
      .load "m" (Ref.at "onts" (.var "t")),   -- 2550
      .br (.ne (.var "m") (.var "l")) 2555,   -- 2551
      .choose "t" (.lit 9),   -- 2552
      .load "m" (Ref.at "onts" (.var "t")),   -- 2553
      .jmp 2551,   -- 2554
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2555
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2556
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2557
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2558
      .br (.eq (.var "more") (.lit 0)) 2562,   -- 2559
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2560
      .jmp 2562,   -- 2561
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2562
      .prim "preempt_enable",   -- 2563
      .br (.ne (.var "of") (.sym "NULL" 0)) 2572,   -- 2564
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 2565
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2566
      .br (.ne (.var "sn") (.var "ov")) 2571,   -- 2567
      .assign "ov" (.var "sn"),   -- 2568
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2569
      .jmp 2567,   -- 2570
      .jmp 2572,   -- 2571
      .assign "r" (.var "newfd"),   -- 2572
      .jmp 2574,   -- 2573
      .jmp 2575,   -- 2574
      .jmp 3420,   -- 2575
      .br (.eq (.var "op") (.lit 9)) 2664,   -- 2576
      .br (.ne (.var "tab") (.lit 0)) 2663,   -- 2577
      .assign "fdt" (.var "tab"),   -- 2578
      .choose "fd" (.lit 1025),   -- 2579
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2580
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2662,   -- 2581
      .assign "l" (.var "fdt"),   -- 2582
      .assign "me" .cpu,   -- 2583
      .load "self" (Ref.at "current" (.var "me")),   -- 2584
      .br .tt 2621,   -- 2585
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2586
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2590,   -- 2587
      .jmp 2621,   -- 2588
      .jmp 2590,   -- 2589
      .load "st" (Ref.at "state" (.var "old")),   -- 2590
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2594,   -- 2591
      .prim "pause",   -- 2592
      .jmp 2620,   -- 2593
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2594
      .prim "preempt_disable",   -- 2595
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2596
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2597
      .br (.ne (.var "sv") (.var "tk")) 2602,   -- 2598
      .prim "pause",   -- 2599
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2600
      .jmp 2598,   -- 2601
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2602
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2603
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2609,   -- 2604
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2605
      .prim "preempt_enable",   -- 2606
      .jmp 2621,   -- 2607
      .jmp 2620,   -- 2608
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2609
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2610
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2611
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2612
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2613
      .load "st2" (Ref.at "state" (.var "self")),   -- 2614
      .br (.eq (.var "st2") (.lit 0)) 2619,   -- 2615
      .prim "pause",   -- 2616
      .load "st2" (Ref.at "state" (.var "self")),   -- 2617
      .jmp 2615,   -- 2618
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2619
      .jmp 2585,   -- 2620
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2621
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 2622
      .br (.lt (.var "fd") (.var "n")) 2629,   -- 2623
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2624
      .br (.ne (.var "f") (.sym "NULL" 0)) 2628,   -- 2625
      .load "r" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2626
      .jmp 2628,   -- 2627
      .jmp 2629,   -- 2628
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2629
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2630
      .br (.eq (.var "w") (.lit 0)) 2634,   -- 2631
      .jmp 2661,   -- 2632
      .jmp 2634,   -- 2633
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2634
      .prim "preempt_disable",   -- 2635
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2636
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2637
      .br (.ne (.var "sv") (.var "tk")) 2642,   -- 2638
      .prim "pause",   -- 2639
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2640
      .jmp 2638,   -- 2641
      .choose "more" (.lit 2),   -- 2642
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2643
      .br (.eq (.var "cnt") (.lit 0)) 2646,   -- 2644
      .jmp 2656,   -- 2645
      .choose "t" (.lit 9),   -- 2646
      .load "m" (Ref.at "onts" (.var "t")),   -- 2647
      .br (.ne (.var "m") (.var "l")) 2652,   -- 2648
      .choose "t" (.lit 9),   -- 2649
      .load "m" (Ref.at "onts" (.var "t")),   -- 2650
      .jmp 2648,   -- 2651
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2652
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2653
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2654
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2655
      .br (.eq (.var "more") (.lit 0)) 2659,   -- 2656
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2657
      .jmp 2659,   -- 2658
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2659
      .prim "preempt_enable",   -- 2660
      .jmp 2662,   -- 2661
      .jmp 2663,   -- 2662
      .jmp 3420,   -- 2663
      .br (.eq (.var "op") (.lit 10)) 2754,   -- 2664
      .br (.ne (.var "tab") (.lit 0)) 2753,   -- 2665
      .assign "fdt" (.var "tab"),   -- 2666
      .choose "fd" (.lit 1025),   -- 2667
      .choose "on" (.lit 2),   -- 2668
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2669
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2752,   -- 2670
      .assign "l" (.var "fdt"),   -- 2671
      .assign "me" .cpu,   -- 2672
      .load "self" (Ref.at "current" (.var "me")),   -- 2673
      .br .tt 2710,   -- 2674
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2675
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2679,   -- 2676
      .jmp 2710,   -- 2677
      .jmp 2679,   -- 2678
      .load "st" (Ref.at "state" (.var "old")),   -- 2679
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2683,   -- 2680
      .prim "pause",   -- 2681
      .jmp 2709,   -- 2682
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2683
      .prim "preempt_disable",   -- 2684
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2685
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2686
      .br (.ne (.var "sv") (.var "tk")) 2691,   -- 2687
      .prim "pause",   -- 2688
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2689
      .jmp 2687,   -- 2690
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2691
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2692
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2698,   -- 2693
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2694
      .prim "preempt_enable",   -- 2695
      .jmp 2710,   -- 2696
      .jmp 2709,   -- 2697
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2698
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2699
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2700
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2701
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2702
      .load "st2" (Ref.at "state" (.var "self")),   -- 2703
      .br (.eq (.var "st2") (.lit 0)) 2708,   -- 2704
      .prim "pause",   -- 2705
      .load "st2" (Ref.at "state" (.var "self")),   -- 2706
      .jmp 2704,   -- 2707
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2708
      .jmp 2674,   -- 2709
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2710
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 2711
      .br (.lt (.var "fd") (.var "n")) 2719,   -- 2712
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2713
      .br (.ne (.var "f") (.sym "NULL" 0)) 2718,   -- 2714
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 2715
      .assign "r" (.lit 0),   -- 2716
      .jmp 2718,   -- 2717
      .jmp 2719,   -- 2718
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2719
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2720
      .br (.eq (.var "w") (.lit 0)) 2724,   -- 2721
      .jmp 2751,   -- 2722
      .jmp 2724,   -- 2723
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2724
      .prim "preempt_disable",   -- 2725
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2726
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2727
      .br (.ne (.var "sv") (.var "tk")) 2732,   -- 2728
      .prim "pause",   -- 2729
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2730
      .jmp 2728,   -- 2731
      .choose "more" (.lit 2),   -- 2732
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2733
      .br (.eq (.var "cnt") (.lit 0)) 2736,   -- 2734
      .jmp 2746,   -- 2735
      .choose "t" (.lit 9),   -- 2736
      .load "m" (Ref.at "onts" (.var "t")),   -- 2737
      .br (.ne (.var "m") (.var "l")) 2742,   -- 2738
      .choose "t" (.lit 9),   -- 2739
      .load "m" (Ref.at "onts" (.var "t")),   -- 2740
      .jmp 2738,   -- 2741
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2742
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2743
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2744
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2745
      .br (.eq (.var "more") (.lit 0)) 2749,   -- 2746
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2747
      .jmp 2749,   -- 2748
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2749
      .prim "preempt_enable",   -- 2750
      .jmp 2752,   -- 2751
      .jmp 2753,   -- 2752
      .jmp 3420,   -- 2753
      .br (.eq (.var "op") (.lit 11)) 3319,   -- 2754
      .br (.ne (.var "tab") (.lit 0)) 3318,   -- 2755
      .assign "fdt" (.var "tab"),   -- 2756
      .assign "rb" (.sym "FD_MAX" 1024),   -- 2757
      .choose "minfd" (.lit 1025),   -- 2758
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 2759
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2950,   -- 2760
      .assign "l" (.var "fdt"),   -- 2761
      .assign "me" .cpu,   -- 2762
      .load "self" (Ref.at "current" (.var "me")),   -- 2763
      .br .tt 2800,   -- 2764
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2765
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2769,   -- 2766
      .jmp 2800,   -- 2767
      .jmp 2769,   -- 2768
      .load "st" (Ref.at "state" (.var "old")),   -- 2769
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2773,   -- 2770
      .prim "pause",   -- 2771
      .jmp 2799,   -- 2772
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2773
      .prim "preempt_disable",   -- 2774
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2775
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2776
      .br (.ne (.var "sv") (.var "tk")) 2781,   -- 2777
      .prim "pause",   -- 2778
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2779
      .jmp 2777,   -- 2780
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2781
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2782
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2788,   -- 2783
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2784
      .prim "preempt_enable",   -- 2785
      .jmp 2800,   -- 2786
      .jmp 2799,   -- 2787
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2788
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2789
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2790
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2791
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2792
      .load "st2" (Ref.at "state" (.var "self")),   -- 2793
      .br (.eq (.var "st2") (.lit 0)) 2798,   -- 2794
      .prim "pause",   -- 2795
      .load "st2" (Ref.at "state" (.var "self")),   -- 2796
      .jmp 2794,   -- 2797
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2798
      .jmp 2764,   -- 2799
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2800
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 2801
      .assign "i" (.var "minfd"),   -- 2802
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2917,   -- 2803
      .br (.lt (.var "i") (.var "n")) 2846,   -- 2804
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2805
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2806
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 2844,   -- 2807
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 2808
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2809
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2810
      .br (.eq (.var "w") (.lit 0)) 2814,   -- 2811
      .jmp 2841,   -- 2812
      .jmp 2814,   -- 2813
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2814
      .prim "preempt_disable",   -- 2815
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2816
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2817
      .br (.ne (.var "sv") (.var "tk")) 2822,   -- 2818
      .prim "pause",   -- 2819
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2820
      .jmp 2818,   -- 2821
      .choose "more" (.lit 2),   -- 2822
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2823
      .br (.eq (.var "cnt") (.lit 0)) 2826,   -- 2824
      .jmp 2836,   -- 2825
      .choose "t" (.lit 9),   -- 2826
      .load "m" (Ref.at "onts" (.var "t")),   -- 2827
      .br (.ne (.var "m") (.var "l")) 2832,   -- 2828
      .choose "t" (.lit 9),   -- 2829
      .load "m" (Ref.at "onts" (.var "t")),   -- 2830
      .jmp 2828,   -- 2831
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2832
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2833
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2834
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2835
      .br (.eq (.var "more") (.lit 0)) 2839,   -- 2836
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2837
      .jmp 2839,   -- 2838
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2839
      .prim "preempt_enable",   -- 2840
      .assign "r" (.var "i"),   -- 2841
      .jmp 2951,   -- 2842
      .jmp 2844,   -- 2843
      .assign "i" (.add (.var "i") (.lit 1)),   -- 2844
      .jmp 2916,   -- 2845
      .assign "gr" (.lit 0),   -- 2846
      .choose "ns" (.lit 5),   -- 2847
      .br (.ne (.var "ns") (.lit 0)) 2861,   -- 2848
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 2849
      .br (.eq (.var "sk") (.lit 0)) 2859,   -- 2850
      .assign "j" (.lit 0),   -- 2851
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 2858,   -- 2852
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2853
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2854
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 2855
      .assign "j" (.add (.var "j") (.lit 1)),   -- 2856
      .jmp 2852,   -- 2857
      .jmp 2860,   -- 2858
      .assign "ns" (.lit 0),   -- 2859
      .jmp 2861,   -- 2860
      .br (.ne (.var "ns") (.sym "NULL" 0)) 2878,   -- 2861
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 2862
      .assign "j" (.lit 0),   -- 2863
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 2873,   -- 2864
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2865
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 2866
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2867
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 2868
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 2869
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 2870
      .assign "j" (.add (.var "j") (.lit 1)),   -- 2871
      .jmp 2864,   -- 2872
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 2873
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 2874
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 2875
      .assign "gr" (.lit 1),   -- 2876
      .jmp 2878,   -- 2877
      .br (.eq (.var "gr") (.lit 0)) 2914,   -- 2878
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2879
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2880
      .br (.eq (.var "w") (.lit 0)) 2884,   -- 2881
      .jmp 2911,   -- 2882
      .jmp 2884,   -- 2883
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2884
      .prim "preempt_disable",   -- 2885
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2886
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2887
      .br (.ne (.var "sv") (.var "tk")) 2892,   -- 2888
      .prim "pause",   -- 2889
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2890
      .jmp 2888,   -- 2891
      .choose "more" (.lit 2),   -- 2892
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2893
      .br (.eq (.var "cnt") (.lit 0)) 2896,   -- 2894
      .jmp 2906,   -- 2895
      .choose "t" (.lit 9),   -- 2896
      .load "m" (Ref.at "onts" (.var "t")),   -- 2897
      .br (.ne (.var "m") (.var "l")) 2902,   -- 2898
      .choose "t" (.lit 9),   -- 2899
      .load "m" (Ref.at "onts" (.var "t")),   -- 2900
      .jmp 2898,   -- 2901
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2902
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2903
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2904
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2905
      .br (.eq (.var "more") (.lit 0)) 2909,   -- 2906
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2907
      .jmp 2909,   -- 2908
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2909
      .prim "preempt_enable",   -- 2910
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 2911
      .jmp 2951,   -- 2912
      .jmp 2914,   -- 2913
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2914
      .assign "n" (.sym "FD_MAX" 1024),   -- 2915
      .jmp 2803,   -- 2916
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2917
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2918
      .br (.eq (.var "w") (.lit 0)) 2922,   -- 2919
      .jmp 2949,   -- 2920
      .jmp 2922,   -- 2921
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2922
      .prim "preempt_disable",   -- 2923
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2924
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2925
      .br (.ne (.var "sv") (.var "tk")) 2930,   -- 2926
      .prim "pause",   -- 2927
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2928
      .jmp 2926,   -- 2929
      .choose "more" (.lit 2),   -- 2930
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2931
      .br (.eq (.var "cnt") (.lit 0)) 2934,   -- 2932
      .jmp 2944,   -- 2933
      .choose "t" (.lit 9),   -- 2934
      .load "m" (Ref.at "onts" (.var "t")),   -- 2935
      .br (.ne (.var "m") (.var "l")) 2940,   -- 2936
      .choose "t" (.lit 9),   -- 2937
      .load "m" (Ref.at "onts" (.var "t")),   -- 2938
      .jmp 2936,   -- 2939
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2940
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2941
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2942
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 2943
      .br (.eq (.var "more") (.lit 0)) 2947,   -- 2944
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2945
      .jmp 2947,   -- 2946
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2947
      .prim "preempt_enable",   -- 2948
      .jmp 2951,   -- 2949
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2950
      .assign "ra" (.var "r"),   -- 2951
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 3317,   -- 2952
      .choose "two" (.lit 2),   -- 2953
      .br (.ne (.var "two") (.lit 0)) 3150,   -- 2954
      .choose "minfd" (.lit 1025),   -- 2955
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 2956
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 3147,   -- 2957
      .assign "l" (.var "fdt"),   -- 2958
      .assign "me" .cpu,   -- 2959
      .load "self" (Ref.at "current" (.var "me")),   -- 2960
      .br .tt 2997,   -- 2961
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2962
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2966,   -- 2963
      .jmp 2997,   -- 2964
      .jmp 2966,   -- 2965
      .load "st" (Ref.at "state" (.var "old")),   -- 2966
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2970,   -- 2967
      .prim "pause",   -- 2968
      .jmp 2996,   -- 2969
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2970
      .prim "preempt_disable",   -- 2971
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2972
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2973
      .br (.ne (.var "sv") (.var "tk")) 2978,   -- 2974
      .prim "pause",   -- 2975
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2976
      .jmp 2974,   -- 2977
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2978
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2979
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2985,   -- 2980
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2981
      .prim "preempt_enable",   -- 2982
      .jmp 2997,   -- 2983
      .jmp 2996,   -- 2984
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2985
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2986
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2987
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2988
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2989
      .load "st2" (Ref.at "state" (.var "self")),   -- 2990
      .br (.eq (.var "st2") (.lit 0)) 2995,   -- 2991
      .prim "pause",   -- 2992
      .load "st2" (Ref.at "state" (.var "self")),   -- 2993
      .jmp 2991,   -- 2994
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2995
      .jmp 2961,   -- 2996
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2997
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 2998
      .assign "i" (.var "minfd"),   -- 2999
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 3114,   -- 3000
      .br (.lt (.var "i") (.var "n")) 3043,   -- 3001
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3002
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3003
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 3041,   -- 3004
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 3005
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3006
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3007
      .br (.eq (.var "w") (.lit 0)) 3011,   -- 3008
      .jmp 3038,   -- 3009
      .jmp 3011,   -- 3010
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3011
      .prim "preempt_disable",   -- 3012
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3013
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3014
      .br (.ne (.var "sv") (.var "tk")) 3019,   -- 3015
      .prim "pause",   -- 3016
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3017
      .jmp 3015,   -- 3018
      .choose "more" (.lit 2),   -- 3019
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3020
      .br (.eq (.var "cnt") (.lit 0)) 3023,   -- 3021
      .jmp 3033,   -- 3022
      .choose "t" (.lit 9),   -- 3023
      .load "m" (Ref.at "onts" (.var "t")),   -- 3024
      .br (.ne (.var "m") (.var "l")) 3029,   -- 3025
      .choose "t" (.lit 9),   -- 3026
      .load "m" (Ref.at "onts" (.var "t")),   -- 3027
      .jmp 3025,   -- 3028
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3029
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3030
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3031
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3032
      .br (.eq (.var "more") (.lit 0)) 3036,   -- 3033
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3034
      .jmp 3036,   -- 3035
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3036
      .prim "preempt_enable",   -- 3037
      .assign "r" (.var "i"),   -- 3038
      .jmp 3148,   -- 3039
      .jmp 3041,   -- 3040
      .assign "i" (.add (.var "i") (.lit 1)),   -- 3041
      .jmp 3113,   -- 3042
      .assign "gr" (.lit 0),   -- 3043
      .choose "ns" (.lit 5),   -- 3044
      .br (.ne (.var "ns") (.lit 0)) 3058,   -- 3045
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 3046
      .br (.eq (.var "sk") (.lit 0)) 3056,   -- 3047
      .assign "j" (.lit 0),   -- 3048
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 3055,   -- 3049
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3050
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3051
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3052
      .assign "j" (.add (.var "j") (.lit 1)),   -- 3053
      .jmp 3049,   -- 3054
      .jmp 3057,   -- 3055
      .assign "ns" (.lit 0),   -- 3056
      .jmp 3058,   -- 3057
      .br (.ne (.var "ns") (.sym "NULL" 0)) 3075,   -- 3058
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 3059
      .assign "j" (.lit 0),   -- 3060
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 3070,   -- 3061
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3062
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 3063
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3064
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 3065
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3066
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 3067
      .assign "j" (.add (.var "j") (.lit 1)),   -- 3068
      .jmp 3061,   -- 3069
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 3070
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 3071
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 3072
      .assign "gr" (.lit 1),   -- 3073
      .jmp 3075,   -- 3074
      .br (.eq (.var "gr") (.lit 0)) 3111,   -- 3075
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3076
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3077
      .br (.eq (.var "w") (.lit 0)) 3081,   -- 3078
      .jmp 3108,   -- 3079
      .jmp 3081,   -- 3080
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3081
      .prim "preempt_disable",   -- 3082
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3083
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3084
      .br (.ne (.var "sv") (.var "tk")) 3089,   -- 3085
      .prim "pause",   -- 3086
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3087
      .jmp 3085,   -- 3088
      .choose "more" (.lit 2),   -- 3089
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3090
      .br (.eq (.var "cnt") (.lit 0)) 3093,   -- 3091
      .jmp 3103,   -- 3092
      .choose "t" (.lit 9),   -- 3093
      .load "m" (Ref.at "onts" (.var "t")),   -- 3094
      .br (.ne (.var "m") (.var "l")) 3099,   -- 3095
      .choose "t" (.lit 9),   -- 3096
      .load "m" (Ref.at "onts" (.var "t")),   -- 3097
      .jmp 3095,   -- 3098
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3099
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3100
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3101
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3102
      .br (.eq (.var "more") (.lit 0)) 3106,   -- 3103
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3104
      .jmp 3106,   -- 3105
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3106
      .prim "preempt_enable",   -- 3107
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 3108
      .jmp 3148,   -- 3109
      .jmp 3111,   -- 3110
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3111
      .assign "n" (.sym "FD_MAX" 1024),   -- 3112
      .jmp 3000,   -- 3113
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3114
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3115
      .br (.eq (.var "w") (.lit 0)) 3119,   -- 3116
      .jmp 3146,   -- 3117
      .jmp 3119,   -- 3118
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3119
      .prim "preempt_disable",   -- 3120
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3121
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3122
      .br (.ne (.var "sv") (.var "tk")) 3127,   -- 3123
      .prim "pause",   -- 3124
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3125
      .jmp 3123,   -- 3126
      .choose "more" (.lit 2),   -- 3127
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3128
      .br (.eq (.var "cnt") (.lit 0)) 3131,   -- 3129
      .jmp 3141,   -- 3130
      .choose "t" (.lit 9),   -- 3131
      .load "m" (Ref.at "onts" (.var "t")),   -- 3132
      .br (.ne (.var "m") (.var "l")) 3137,   -- 3133
      .choose "t" (.lit 9),   -- 3134
      .load "m" (Ref.at "onts" (.var "t")),   -- 3135
      .jmp 3133,   -- 3136
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3137
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3138
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3139
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3140
      .br (.eq (.var "more") (.lit 0)) 3144,   -- 3141
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3142
      .jmp 3144,   -- 3143
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3144
      .prim "preempt_enable",   -- 3145
      .jmp 3148,   -- 3146
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 3147
      .assign "rb" (.var "r"),   -- 3148
      .jmp 3150,   -- 3149
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 3316,   -- 3150
      .assign "fd" (.var "ra"),   -- 3151
      .assign "f" (.sym "NULL" 0),   -- 3152
      .choose "go" (.lit 2),   -- 3153
      .br (.ne (.var "go") (.lit 0)) 3162,   -- 3154
      .choose "nf" (.lit 3),   -- 3155
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 3156
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 3157
      .br (.eq (.var "ok") (.lit 0)) 3161,   -- 3158
      .assign "f" (.var "nf"),   -- 3159
      .jmp 3161,   -- 3160
      .jmp 3162,   -- 3161
      .br (.ne (.var "f") (.sym "NULL" 0)) 3240,   -- 3162
      .choose "cloexec" (.lit 2),   -- 3163
      .assign "l" (.var "fdt"),   -- 3164
      .assign "me" .cpu,   -- 3165
      .load "self" (Ref.at "current" (.var "me")),   -- 3166
      .br .tt 3203,   -- 3167
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3168
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3172,   -- 3169
      .jmp 3203,   -- 3170
      .jmp 3172,   -- 3171
      .load "st" (Ref.at "state" (.var "old")),   -- 3172
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3176,   -- 3173
      .prim "pause",   -- 3174
      .jmp 3202,   -- 3175
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3176
      .prim "preempt_disable",   -- 3177
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3178
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3179
      .br (.ne (.var "sv") (.var "tk")) 3184,   -- 3180
      .prim "pause",   -- 3181
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3182
      .jmp 3180,   -- 3183
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3184
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3185
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3191,   -- 3186
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3187
      .prim "preempt_enable",   -- 3188
      .jmp 3203,   -- 3189
      .jmp 3202,   -- 3190
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3191
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3192
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3193
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3194
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3195
      .load "st2" (Ref.at "state" (.var "self")),   -- 3196
      .br (.eq (.var "st2") (.lit 0)) 3201,   -- 3197
      .prim "pause",   -- 3198
      .load "st2" (Ref.at "state" (.var "self")),   -- 3199
      .jmp 3197,   -- 3200
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3201
      .jmp 3167,   -- 3202
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3203
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 3204
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 3205
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 3206
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3207
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3208
      .br (.eq (.var "w") (.lit 0)) 3212,   -- 3209
      .jmp 3239,   -- 3210
      .jmp 3212,   -- 3211
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3212
      .prim "preempt_disable",   -- 3213
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3214
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3215
      .br (.ne (.var "sv") (.var "tk")) 3220,   -- 3216
      .prim "pause",   -- 3217
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3218
      .jmp 3216,   -- 3219
      .choose "more" (.lit 2),   -- 3220
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3221
      .br (.eq (.var "cnt") (.lit 0)) 3224,   -- 3222
      .jmp 3234,   -- 3223
      .choose "t" (.lit 9),   -- 3224
      .load "m" (Ref.at "onts" (.var "t")),   -- 3225
      .br (.ne (.var "m") (.var "l")) 3230,   -- 3226
      .choose "t" (.lit 9),   -- 3227
      .load "m" (Ref.at "onts" (.var "t")),   -- 3228
      .jmp 3226,   -- 3229
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3230
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3231
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3232
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3233
      .br (.eq (.var "more") (.lit 0)) 3237,   -- 3234
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3235
      .jmp 3237,   -- 3236
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3237
      .prim "preempt_enable",   -- 3238
      .jmp 3313,   -- 3239
      .assign "l" (.var "fdt"),   -- 3240
      .assign "me" .cpu,   -- 3241
      .load "self" (Ref.at "current" (.var "me")),   -- 3242
      .br .tt 3279,   -- 3243
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3244
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3248,   -- 3245
      .jmp 3279,   -- 3246
      .jmp 3248,   -- 3247
      .load "st" (Ref.at "state" (.var "old")),   -- 3248
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3252,   -- 3249
      .prim "pause",   -- 3250
      .jmp 3278,   -- 3251
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3252
      .prim "preempt_disable",   -- 3253
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3254
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3255
      .br (.ne (.var "sv") (.var "tk")) 3260,   -- 3256
      .prim "pause",   -- 3257
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3258
      .jmp 3256,   -- 3259
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3260
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3261
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3267,   -- 3262
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3263
      .prim "preempt_enable",   -- 3264
      .jmp 3279,   -- 3265
      .jmp 3278,   -- 3266
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3267
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3268
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3269
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3270
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3271
      .load "st2" (Ref.at "state" (.var "self")),   -- 3272
      .br (.eq (.var "st2") (.lit 0)) 3277,   -- 3273
      .prim "pause",   -- 3274
      .load "st2" (Ref.at "state" (.var "self")),   -- 3275
      .jmp 3273,   -- 3276
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3277
      .jmp 3243,   -- 3278
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3279
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 3280
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3281
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3282
      .br (.eq (.var "w") (.lit 0)) 3286,   -- 3283
      .jmp 3313,   -- 3284
      .jmp 3286,   -- 3285
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3286
      .prim "preempt_disable",   -- 3287
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3288
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3289
      .br (.ne (.var "sv") (.var "tk")) 3294,   -- 3290
      .prim "pause",   -- 3291
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3292
      .jmp 3290,   -- 3293
      .choose "more" (.lit 2),   -- 3294
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3295
      .br (.eq (.var "cnt") (.lit 0)) 3298,   -- 3296
      .jmp 3308,   -- 3297
      .choose "t" (.lit 9),   -- 3298
      .load "m" (Ref.at "onts" (.var "t")),   -- 3299
      .br (.ne (.var "m") (.var "l")) 3304,   -- 3300
      .choose "t" (.lit 9),   -- 3301
      .load "m" (Ref.at "onts" (.var "t")),   -- 3302
      .jmp 3300,   -- 3303
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3304
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3305
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3306
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3307
      .br (.eq (.var "more") (.lit 0)) 3311,   -- 3308
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3309
      .jmp 3311,   -- 3310
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3311
      .prim "preempt_enable",   -- 3312
      .assign "ra" (.var "rb"),   -- 3313
      .assign "rb" (.sym "FD_MAX" 1024),   -- 3314
      .jmp 3150,   -- 3315
      .jmp 3317,   -- 3316
      .jmp 3318,   -- 3317
      .jmp 3420,   -- 3318
      .br (.ne (.var "tab") (.lit 0)) 3420,   -- 3319
      .assign "fdt" (.var "tab"),   -- 3320
      .assign "i" (.lit 0),   -- 3321
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 3419,   -- 3322
      .assign "l" (.var "fdt"),   -- 3323
      .assign "me" .cpu,   -- 3324
      .load "self" (Ref.at "current" (.var "me")),   -- 3325
      .br .tt 3362,   -- 3326
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3327
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3331,   -- 3328
      .jmp 3362,   -- 3329
      .jmp 3331,   -- 3330
      .load "st" (Ref.at "state" (.var "old")),   -- 3331
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3335,   -- 3332
      .prim "pause",   -- 3333
      .jmp 3361,   -- 3334
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3335
      .prim "preempt_disable",   -- 3336
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3337
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3338
      .br (.ne (.var "sv") (.var "tk")) 3343,   -- 3339
      .prim "pause",   -- 3340
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3341
      .jmp 3339,   -- 3342
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3343
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3344
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3350,   -- 3345
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3346
      .prim "preempt_enable",   -- 3347
      .jmp 3362,   -- 3348
      .jmp 3361,   -- 3349
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3350
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3351
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3352
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3353
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3354
      .load "st2" (Ref.at "state" (.var "self")),   -- 3355
      .br (.eq (.var "st2") (.lit 0)) 3360,   -- 3356
      .prim "pause",   -- 3357
      .load "st2" (Ref.at "state" (.var "self")),   -- 3358
      .jmp 3356,   -- 3359
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3360
      .jmp 3326,   -- 3361
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3362
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 3363
      .assign "f" (.sym "NULL" 0),   -- 3364
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "f") (.sym "NULL" 0))) 3375,   -- 3365
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3366
      .load "e" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3367
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 3373,   -- 3368
      .assign "f" (.var "s"),   -- 3369
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 3370
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 3371
      .jmp 3373,   -- 3372
      .assign "i" (.add (.var "i") (.lit 1)),   -- 3373
      .jmp 3365,   -- 3374
      .br (.lt (.var "i") (.var "n")) 3377,   -- 3375
      .jmp 3378,   -- 3376
      .assign "i" (.sym "FD_MAX" 1024),   -- 3377
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3378
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3379
      .br (.eq (.var "w") (.lit 0)) 3383,   -- 3380
      .jmp 3410,   -- 3381
      .jmp 3383,   -- 3382
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3383
      .prim "preempt_disable",   -- 3384
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3385
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3386
      .br (.ne (.var "sv") (.var "tk")) 3391,   -- 3387
      .prim "pause",   -- 3388
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3389
      .jmp 3387,   -- 3390
      .choose "more" (.lit 2),   -- 3391
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3392
      .br (.eq (.var "cnt") (.lit 0)) 3395,   -- 3393
      .jmp 3405,   -- 3394
      .choose "t" (.lit 9),   -- 3395
      .load "m" (Ref.at "onts" (.var "t")),   -- 3396
      .br (.ne (.var "m") (.var "l")) 3401,   -- 3397
      .choose "t" (.lit 9),   -- 3398
      .load "m" (Ref.at "onts" (.var "t")),   -- 3399
      .jmp 3397,   -- 3400
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3401
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3402
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3403
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3404
      .br (.eq (.var "more") (.lit 0)) 3408,   -- 3405
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3406
      .jmp 3408,   -- 3407
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3408
      .prim "preempt_enable",   -- 3409
      .br (.ne (.var "f") (.sym "NULL" 0)) 3418,   -- 3410
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 3411
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3412
      .br (.ne (.var "sn") (.var "ov")) 3417,   -- 3413
      .assign "ov" (.var "sn"),   -- 3414
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3415
      .jmp 3413,   -- 3416
      .jmp 3418,   -- 3417
      .jmp 3322,   -- 3418
      .jmp 3420,   -- 3419
      .br (.ne (.var "pt") (.lit 0)) 3453,   -- 3420
      .assign "fdt" (.var "pt"),   -- 3421
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 3422
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3423
      .br (.ne (.var "sn") (.var "ov")) 3428,   -- 3424
      .assign "ov" (.var "sn"),   -- 3425
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3426
      .jmp 3424,   -- 3427
      .br (.ne (.var "ov") (.lit 1)) 3431,   -- 3428
      .jmp 3451,   -- 3429
      .jmp 3431,   -- 3430
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3431
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 3432
      .assign "i" (.lit 0),   -- 3433
      .br (.lt (.var "i") (.var "n")) 3448,   -- 3434
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3435
      .br (.ne (.var "f") (.sym "NULL" 0)) 3445,   -- 3436
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 3437
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 3438
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3439
      .br (.ne (.var "sn") (.var "ov")) 3444,   -- 3440
      .assign "ov" (.var "sn"),   -- 3441
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3442
      .jmp 3440,   -- 3443
      .jmp 3445,   -- 3444
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 3445
      .assign "i" (.add (.var "i") (.lit 1)),   -- 3446
      .jmp 3434,   -- 3447
      .store (Ref.at "stor" (.var "fdt")) (.lit 0),   -- 3448
      .xchg "_" (Ref.at "slive" (.var "sl")) (.lit 0),   -- 3449
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 3450
      .assign "pt" (.lit 0),   -- 3451
      .jmp 3453,   -- 3452
      .br (.ne (.var "pf") (.lit 0)) 3463,   -- 3453
      .assign "f" (.var "pf"),   -- 3454
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 3455
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3456
      .br (.ne (.var "sn") (.var "ov")) 3461,   -- 3457
      .assign "ov" (.var "sn"),   -- 3458
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3459
      .jmp 3457,   -- 3460
      .assign "pf" (.lit 0),   -- 3461
      .jmp 3463,   -- 3462
      .choose "op" (.lit 16),   -- 3463
      .br (.eq (.var "op") (.lit 13)) 4259,   -- 3464
      .choose "fd" (.lit 1025),   -- 3465
      .choose "cloexec" (.lit 2),   -- 3466
      .choose "minfd" (.lit 1025),   -- 3467
      .choose "on" (.lit 2),   -- 3468
      .choose "kind" (.lit 2),   -- 3469
      .br (.eq (.var "kind") (.lit 0)) 3767,   -- 3470
      .assign "cmd" (.lit 0),   -- 3471
      .assign "fdt" (.var "tab"),   -- 3472
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 3476,   -- 3473
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3474
      .jmp 3766,   -- 3475
      .assign "f" (.sym "NULL" 0),   -- 3476
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 3558,   -- 3477
      .assign "l" (.var "fdt"),   -- 3478
      .assign "me" .cpu,   -- 3479
      .load "self" (Ref.at "current" (.var "me")),   -- 3480
      .br .tt 3517,   -- 3481
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3482
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3486,   -- 3483
      .jmp 3517,   -- 3484
      .jmp 3486,   -- 3485
      .load "st" (Ref.at "state" (.var "old")),   -- 3486
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3490,   -- 3487
      .prim "pause",   -- 3488
      .jmp 3516,   -- 3489
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3490
      .prim "preempt_disable",   -- 3491
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3492
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3493
      .br (.ne (.var "sv") (.var "tk")) 3498,   -- 3494
      .prim "pause",   -- 3495
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3496
      .jmp 3494,   -- 3497
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3498
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3499
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3505,   -- 3500
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3501
      .prim "preempt_enable",   -- 3502
      .jmp 3517,   -- 3503
      .jmp 3516,   -- 3504
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3505
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3506
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3507
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3508
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3509
      .load "st2" (Ref.at "state" (.var "self")),   -- 3510
      .br (.eq (.var "st2") (.lit 0)) 3515,   -- 3511
      .prim "pause",   -- 3512
      .load "st2" (Ref.at "state" (.var "self")),   -- 3513
      .jmp 3511,   -- 3514
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3515
      .jmp 3481,   -- 3516
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3517
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 3518
      .br (.lt (.var "fd") (.var "n")) 3525,   -- 3519
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 3520
      .br (.ne (.var "f") (.sym "NULL" 0)) 3524,   -- 3521
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 3522
      .jmp 3524,   -- 3523
      .jmp 3525,   -- 3524
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3525
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3526
      .br (.eq (.var "w") (.lit 0)) 3530,   -- 3527
      .jmp 3557,   -- 3528
      .jmp 3530,   -- 3529
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3530
      .prim "preempt_disable",   -- 3531
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3532
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3533
      .br (.ne (.var "sv") (.var "tk")) 3538,   -- 3534
      .prim "pause",   -- 3535
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3536
      .jmp 3534,   -- 3537
      .choose "more" (.lit 2),   -- 3538
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3539
      .br (.eq (.var "cnt") (.lit 0)) 3542,   -- 3540
      .jmp 3552,   -- 3541
      .choose "t" (.lit 9),   -- 3542
      .load "m" (Ref.at "onts" (.var "t")),   -- 3543
      .br (.ne (.var "m") (.var "l")) 3548,   -- 3544
      .choose "t" (.lit 9),   -- 3545
      .load "m" (Ref.at "onts" (.var "t")),   -- 3546
      .jmp 3544,   -- 3547
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3548
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3549
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3550
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3551
      .br (.eq (.var "more") (.lit 0)) 3555,   -- 3552
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3553
      .jmp 3555,   -- 3554
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3555
      .prim "preempt_enable",   -- 3556
      .jmp 3558,   -- 3557
      .assign "hf" (.var "f"),   -- 3558
      .br (.eq (.var "hf") (.sym "NULL" 0)) 3562,   -- 3559
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3560
      .jmp 3766,   -- 3561
      .assign "rf" (.lit 0),   -- 3562
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 3563
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 3755,   -- 3564
      .assign "l" (.var "fdt"),   -- 3565
      .assign "me" .cpu,   -- 3566
      .load "self" (Ref.at "current" (.var "me")),   -- 3567
      .br .tt 3604,   -- 3568
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3569
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3573,   -- 3570
      .jmp 3604,   -- 3571
      .jmp 3573,   -- 3572
      .load "st" (Ref.at "state" (.var "old")),   -- 3573
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3577,   -- 3574
      .prim "pause",   -- 3575
      .jmp 3603,   -- 3576
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3577
      .prim "preempt_disable",   -- 3578
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3579
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3580
      .br (.ne (.var "sv") (.var "tk")) 3585,   -- 3581
      .prim "pause",   -- 3582
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3583
      .jmp 3581,   -- 3584
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3585
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3586
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3592,   -- 3587
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3588
      .prim "preempt_enable",   -- 3589
      .jmp 3604,   -- 3590
      .jmp 3603,   -- 3591
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3592
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3593
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3594
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3595
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3596
      .load "st2" (Ref.at "state" (.var "self")),   -- 3597
      .br (.eq (.var "st2") (.lit 0)) 3602,   -- 3598
      .prim "pause",   -- 3599
      .load "st2" (Ref.at "state" (.var "self")),   -- 3600
      .jmp 3598,   -- 3601
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3602
      .jmp 3568,   -- 3603
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3604
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 3605
      .assign "i" (.var "minfd"),   -- 3606
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 3722,   -- 3607
      .br (.lt (.var "i") (.var "n")) 3651,   -- 3608
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3609
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3610
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 3649,   -- 3611
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 3612
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 3613
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3614
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3615
      .br (.eq (.var "w") (.lit 0)) 3619,   -- 3616
      .jmp 3646,   -- 3617
      .jmp 3619,   -- 3618
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3619
      .prim "preempt_disable",   -- 3620
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3621
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3622
      .br (.ne (.var "sv") (.var "tk")) 3627,   -- 3623
      .prim "pause",   -- 3624
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3625
      .jmp 3623,   -- 3626
      .choose "more" (.lit 2),   -- 3627
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3628
      .br (.eq (.var "cnt") (.lit 0)) 3631,   -- 3629
      .jmp 3641,   -- 3630
      .choose "t" (.lit 9),   -- 3631
      .load "m" (Ref.at "onts" (.var "t")),   -- 3632
      .br (.ne (.var "m") (.var "l")) 3637,   -- 3633
      .choose "t" (.lit 9),   -- 3634
      .load "m" (Ref.at "onts" (.var "t")),   -- 3635
      .jmp 3633,   -- 3636
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3637
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3638
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3639
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3640
      .br (.eq (.var "more") (.lit 0)) 3644,   -- 3641
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3642
      .jmp 3644,   -- 3643
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3644
      .prim "preempt_enable",   -- 3645
      .assign "r" (.var "i"),   -- 3646
      .jmp 3756,   -- 3647
      .jmp 3649,   -- 3648
      .assign "i" (.add (.var "i") (.lit 1)),   -- 3649
      .jmp 3721,   -- 3650
      .assign "gr" (.lit 0),   -- 3651
      .choose "ns" (.lit 5),   -- 3652
      .br (.ne (.var "ns") (.lit 0)) 3666,   -- 3653
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 3654
      .br (.eq (.var "sk") (.lit 0)) 3664,   -- 3655
      .assign "j" (.lit 0),   -- 3656
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 3663,   -- 3657
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3658
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3659
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3660
      .assign "j" (.add (.var "j") (.lit 1)),   -- 3661
      .jmp 3657,   -- 3662
      .jmp 3665,   -- 3663
      .assign "ns" (.lit 0),   -- 3664
      .jmp 3666,   -- 3665
      .br (.ne (.var "ns") (.sym "NULL" 0)) 3683,   -- 3666
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 3667
      .assign "j" (.lit 0),   -- 3668
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 3678,   -- 3669
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3670
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 3671
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3672
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 3673
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3674
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 3675
      .assign "j" (.add (.var "j") (.lit 1)),   -- 3676
      .jmp 3669,   -- 3677
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 3678
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 3679
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 3680
      .assign "gr" (.lit 1),   -- 3681
      .jmp 3683,   -- 3682
      .br (.eq (.var "gr") (.lit 0)) 3719,   -- 3683
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3684
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3685
      .br (.eq (.var "w") (.lit 0)) 3689,   -- 3686
      .jmp 3716,   -- 3687
      .jmp 3689,   -- 3688
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3689
      .prim "preempt_disable",   -- 3690
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3691
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3692
      .br (.ne (.var "sv") (.var "tk")) 3697,   -- 3693
      .prim "pause",   -- 3694
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3695
      .jmp 3693,   -- 3696
      .choose "more" (.lit 2),   -- 3697
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3698
      .br (.eq (.var "cnt") (.lit 0)) 3701,   -- 3699
      .jmp 3711,   -- 3700
      .choose "t" (.lit 9),   -- 3701
      .load "m" (Ref.at "onts" (.var "t")),   -- 3702
      .br (.ne (.var "m") (.var "l")) 3707,   -- 3703
      .choose "t" (.lit 9),   -- 3704
      .load "m" (Ref.at "onts" (.var "t")),   -- 3705
      .jmp 3703,   -- 3706
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3707
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3708
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3709
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3710
      .br (.eq (.var "more") (.lit 0)) 3714,   -- 3711
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3712
      .jmp 3714,   -- 3713
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3714
      .prim "preempt_enable",   -- 3715
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 3716
      .jmp 3756,   -- 3717
      .jmp 3719,   -- 3718
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3719
      .assign "n" (.sym "FD_MAX" 1024),   -- 3720
      .jmp 3607,   -- 3721
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3722
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3723
      .br (.eq (.var "w") (.lit 0)) 3727,   -- 3724
      .jmp 3754,   -- 3725
      .jmp 3727,   -- 3726
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3727
      .prim "preempt_disable",   -- 3728
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3729
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3730
      .br (.ne (.var "sv") (.var "tk")) 3735,   -- 3731
      .prim "pause",   -- 3732
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3733
      .jmp 3731,   -- 3734
      .choose "more" (.lit 2),   -- 3735
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3736
      .br (.eq (.var "cnt") (.lit 0)) 3739,   -- 3737
      .jmp 3749,   -- 3738
      .choose "t" (.lit 9),   -- 3739
      .load "m" (Ref.at "onts" (.var "t")),   -- 3740
      .br (.ne (.var "m") (.var "l")) 3745,   -- 3741
      .choose "t" (.lit 9),   -- 3742
      .load "m" (Ref.at "onts" (.var "t")),   -- 3743
      .jmp 3741,   -- 3744
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3745
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3746
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3747
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3748
      .br (.eq (.var "more") (.lit 0)) 3752,   -- 3749
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3750
      .jmp 3752,   -- 3751
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3752
      .prim "preempt_enable",   -- 3753
      .jmp 3756,   -- 3754
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 3755
      .assign "cr" (.var "r"),   -- 3756
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 3766,   -- 3757
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 3758
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3759
      .br (.ne (.var "sn") (.var "ov")) 3764,   -- 3760
      .assign "ov" (.var "sn"),   -- 3761
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3762
      .jmp 3760,   -- 3763
      .assign "g_" (.lit 0),   -- 3764
      .jmp 3766,   -- 3765
      .jmp 4258,   -- 3766
      .choose "cmd" (.lit 1031),   -- 3767
      .assign "fdt" (.var "tab"),   -- 3768
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 3772,   -- 3769
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3770
      .jmp 4258,   -- 3771
      .assign "f" (.sym "NULL" 0),   -- 3772
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 3854,   -- 3773
      .assign "l" (.var "fdt"),   -- 3774
      .assign "me" .cpu,   -- 3775
      .load "self" (Ref.at "current" (.var "me")),   -- 3776
      .br .tt 3813,   -- 3777
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3778
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3782,   -- 3779
      .jmp 3813,   -- 3780
      .jmp 3782,   -- 3781
      .load "st" (Ref.at "state" (.var "old")),   -- 3782
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3786,   -- 3783
      .prim "pause",   -- 3784
      .jmp 3812,   -- 3785
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3786
      .prim "preempt_disable",   -- 3787
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3788
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3789
      .br (.ne (.var "sv") (.var "tk")) 3794,   -- 3790
      .prim "pause",   -- 3791
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3792
      .jmp 3790,   -- 3793
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3794
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3795
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3801,   -- 3796
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3797
      .prim "preempt_enable",   -- 3798
      .jmp 3813,   -- 3799
      .jmp 3812,   -- 3800
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3801
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3802
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3803
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3804
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3805
      .load "st2" (Ref.at "state" (.var "self")),   -- 3806
      .br (.eq (.var "st2") (.lit 0)) 3811,   -- 3807
      .prim "pause",   -- 3808
      .load "st2" (Ref.at "state" (.var "self")),   -- 3809
      .jmp 3807,   -- 3810
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3811
      .jmp 3777,   -- 3812
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3813
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 3814
      .br (.lt (.var "fd") (.var "n")) 3821,   -- 3815
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 3816
      .br (.ne (.var "f") (.sym "NULL" 0)) 3820,   -- 3817
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 3818
      .jmp 3820,   -- 3819
      .jmp 3821,   -- 3820
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3821
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3822
      .br (.eq (.var "w") (.lit 0)) 3826,   -- 3823
      .jmp 3853,   -- 3824
      .jmp 3826,   -- 3825
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3826
      .prim "preempt_disable",   -- 3827
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3828
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3829
      .br (.ne (.var "sv") (.var "tk")) 3834,   -- 3830
      .prim "pause",   -- 3831
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3832
      .jmp 3830,   -- 3833
      .choose "more" (.lit 2),   -- 3834
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3835
      .br (.eq (.var "cnt") (.lit 0)) 3838,   -- 3836
      .jmp 3848,   -- 3837
      .choose "t" (.lit 9),   -- 3838
      .load "m" (Ref.at "onts" (.var "t")),   -- 3839
      .br (.ne (.var "m") (.var "l")) 3844,   -- 3840
      .choose "t" (.lit 9),   -- 3841
      .load "m" (Ref.at "onts" (.var "t")),   -- 3842
      .jmp 3840,   -- 3843
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3844
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3845
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3846
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3847
      .br (.eq (.var "more") (.lit 0)) 3851,   -- 3848
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3849
      .jmp 3851,   -- 3850
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3851
      .prim "preempt_enable",   -- 3852
      .jmp 3854,   -- 3853
      .assign "hf" (.var "f"),   -- 3854
      .br (.eq (.var "hf") (.sym "NULL" 0)) 3858,   -- 3855
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3856
      .jmp 4258,   -- 3857
      .choose "rf" (.lit 2),   -- 3858
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 3868,   -- 3859
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3860
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 3861
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3862
      .br (.ne (.var "sn") (.var "ov")) 3867,   -- 3863
      .assign "ov" (.var "sn"),   -- 3864
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3865
      .jmp 3863,   -- 3866
      .jmp 4258,   -- 3867
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 4072,   -- 3868
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 3869
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 4061,   -- 3870
      .assign "l" (.var "fdt"),   -- 3871
      .assign "me" .cpu,   -- 3872
      .load "self" (Ref.at "current" (.var "me")),   -- 3873
      .br .tt 3910,   -- 3874
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3875
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3879,   -- 3876
      .jmp 3910,   -- 3877
      .jmp 3879,   -- 3878
      .load "st" (Ref.at "state" (.var "old")),   -- 3879
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3883,   -- 3880
      .prim "pause",   -- 3881
      .jmp 3909,   -- 3882
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3883
      .prim "preempt_disable",   -- 3884
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3885
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3886
      .br (.ne (.var "sv") (.var "tk")) 3891,   -- 3887
      .prim "pause",   -- 3888
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3889
      .jmp 3887,   -- 3890
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3891
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3892
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3898,   -- 3893
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3894
      .prim "preempt_enable",   -- 3895
      .jmp 3910,   -- 3896
      .jmp 3909,   -- 3897
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3898
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3899
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3900
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3901
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3902
      .load "st2" (Ref.at "state" (.var "self")),   -- 3903
      .br (.eq (.var "st2") (.lit 0)) 3908,   -- 3904
      .prim "pause",   -- 3905
      .load "st2" (Ref.at "state" (.var "self")),   -- 3906
      .jmp 3904,   -- 3907
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3908
      .jmp 3874,   -- 3909
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 3910
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 3911
      .assign "i" (.var "minfd"),   -- 3912
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 4028,   -- 3913
      .br (.lt (.var "i") (.var "n")) 3957,   -- 3914
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3915
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3916
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 3955,   -- 3917
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 3918
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 3919
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3920
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3921
      .br (.eq (.var "w") (.lit 0)) 3925,   -- 3922
      .jmp 3952,   -- 3923
      .jmp 3925,   -- 3924
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3925
      .prim "preempt_disable",   -- 3926
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3927
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3928
      .br (.ne (.var "sv") (.var "tk")) 3933,   -- 3929
      .prim "pause",   -- 3930
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3931
      .jmp 3929,   -- 3932
      .choose "more" (.lit 2),   -- 3933
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3934
      .br (.eq (.var "cnt") (.lit 0)) 3937,   -- 3935
      .jmp 3947,   -- 3936
      .choose "t" (.lit 9),   -- 3937
      .load "m" (Ref.at "onts" (.var "t")),   -- 3938
      .br (.ne (.var "m") (.var "l")) 3943,   -- 3939
      .choose "t" (.lit 9),   -- 3940
      .load "m" (Ref.at "onts" (.var "t")),   -- 3941
      .jmp 3939,   -- 3942
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3943
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3944
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3945
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 3946
      .br (.eq (.var "more") (.lit 0)) 3950,   -- 3947
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3948
      .jmp 3950,   -- 3949
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3950
      .prim "preempt_enable",   -- 3951
      .assign "r" (.var "i"),   -- 3952
      .jmp 4062,   -- 3953
      .jmp 3955,   -- 3954
      .assign "i" (.add (.var "i") (.lit 1)),   -- 3955
      .jmp 4027,   -- 3956
      .assign "gr" (.lit 0),   -- 3957
      .choose "ns" (.lit 5),   -- 3958
      .br (.ne (.var "ns") (.lit 0)) 3972,   -- 3959
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 3960
      .br (.eq (.var "sk") (.lit 0)) 3970,   -- 3961
      .assign "j" (.lit 0),   -- 3962
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 3969,   -- 3963
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3964
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3965
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 3966
      .assign "j" (.add (.var "j") (.lit 1)),   -- 3967
      .jmp 3963,   -- 3968
      .jmp 3971,   -- 3969
      .assign "ns" (.lit 0),   -- 3970
      .jmp 3972,   -- 3971
      .br (.ne (.var "ns") (.sym "NULL" 0)) 3989,   -- 3972
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 3973
      .assign "j" (.lit 0),   -- 3974
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 3984,   -- 3975
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3976
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 3977
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3978
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 3979
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 3980
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 3981
      .assign "j" (.add (.var "j") (.lit 1)),   -- 3982
      .jmp 3975,   -- 3983
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 3984
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 3985
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 3986
      .assign "gr" (.lit 1),   -- 3987
      .jmp 3989,   -- 3988
      .br (.eq (.var "gr") (.lit 0)) 4025,   -- 3989
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3990
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3991
      .br (.eq (.var "w") (.lit 0)) 3995,   -- 3992
      .jmp 4022,   -- 3993
      .jmp 3995,   -- 3994
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3995
      .prim "preempt_disable",   -- 3996
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3997
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3998
      .br (.ne (.var "sv") (.var "tk")) 4003,   -- 3999
      .prim "pause",   -- 4000
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4001
      .jmp 3999,   -- 4002
      .choose "more" (.lit 2),   -- 4003
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4004
      .br (.eq (.var "cnt") (.lit 0)) 4007,   -- 4005
      .jmp 4017,   -- 4006
      .choose "t" (.lit 9),   -- 4007
      .load "m" (Ref.at "onts" (.var "t")),   -- 4008
      .br (.ne (.var "m") (.var "l")) 4013,   -- 4009
      .choose "t" (.lit 9),   -- 4010
      .load "m" (Ref.at "onts" (.var "t")),   -- 4011
      .jmp 4009,   -- 4012
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4013
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4014
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4015
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4016
      .br (.eq (.var "more") (.lit 0)) 4020,   -- 4017
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4018
      .jmp 4020,   -- 4019
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4020
      .prim "preempt_enable",   -- 4021
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 4022
      .jmp 4062,   -- 4023
      .jmp 4025,   -- 4024
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4025
      .assign "n" (.sym "FD_MAX" 1024),   -- 4026
      .jmp 3913,   -- 4027
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4028
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4029
      .br (.eq (.var "w") (.lit 0)) 4033,   -- 4030
      .jmp 4060,   -- 4031
      .jmp 4033,   -- 4032
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4033
      .prim "preempt_disable",   -- 4034
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4035
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4036
      .br (.ne (.var "sv") (.var "tk")) 4041,   -- 4037
      .prim "pause",   -- 4038
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4039
      .jmp 4037,   -- 4040
      .choose "more" (.lit 2),   -- 4041
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4042
      .br (.eq (.var "cnt") (.lit 0)) 4045,   -- 4043
      .jmp 4055,   -- 4044
      .choose "t" (.lit 9),   -- 4045
      .load "m" (Ref.at "onts" (.var "t")),   -- 4046
      .br (.ne (.var "m") (.var "l")) 4051,   -- 4047
      .choose "t" (.lit 9),   -- 4048
      .load "m" (Ref.at "onts" (.var "t")),   -- 4049
      .jmp 4047,   -- 4050
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4051
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4052
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4053
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4054
      .br (.eq (.var "more") (.lit 0)) 4058,   -- 4055
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4056
      .jmp 4058,   -- 4057
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4058
      .prim "preempt_enable",   -- 4059
      .jmp 4062,   -- 4060
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 4061
      .assign "cr" (.var "r"),   -- 4062
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 4071,   -- 4063
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 4064
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4065
      .br (.ne (.var "sn") (.var "ov")) 4070,   -- 4066
      .assign "ov" (.var "sn"),   -- 4067
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4068
      .jmp 4066,   -- 4069
      .jmp 4071,   -- 4070
      .jmp 4258,   -- 4071
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 4157,   -- 4072
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 4073
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 4155,   -- 4074
      .assign "l" (.var "fdt"),   -- 4075
      .assign "me" .cpu,   -- 4076
      .load "self" (Ref.at "current" (.var "me")),   -- 4077
      .br .tt 4114,   -- 4078
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4079
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4083,   -- 4080
      .jmp 4114,   -- 4081
      .jmp 4083,   -- 4082
      .load "st" (Ref.at "state" (.var "old")),   -- 4083
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4087,   -- 4084
      .prim "pause",   -- 4085
      .jmp 4113,   -- 4086
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4087
      .prim "preempt_disable",   -- 4088
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4089
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4090
      .br (.ne (.var "sv") (.var "tk")) 4095,   -- 4091
      .prim "pause",   -- 4092
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4093
      .jmp 4091,   -- 4094
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4095
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4096
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4102,   -- 4097
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4098
      .prim "preempt_enable",   -- 4099
      .jmp 4114,   -- 4100
      .jmp 4113,   -- 4101
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4102
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4103
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4104
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4105
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4106
      .load "st2" (Ref.at "state" (.var "self")),   -- 4107
      .br (.eq (.var "st2") (.lit 0)) 4112,   -- 4108
      .prim "pause",   -- 4109
      .load "st2" (Ref.at "state" (.var "self")),   -- 4110
      .jmp 4108,   -- 4111
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 4112
      .jmp 4078,   -- 4113
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4114
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 4115
      .br (.lt (.var "fd") (.var "n")) 4122,   -- 4116
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 4117
      .br (.ne (.var "f") (.sym "NULL" 0)) 4121,   -- 4118
      .load "r" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 4119
      .jmp 4121,   -- 4120
      .jmp 4122,   -- 4121
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4122
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4123
      .br (.eq (.var "w") (.lit 0)) 4127,   -- 4124
      .jmp 4154,   -- 4125
      .jmp 4127,   -- 4126
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4127
      .prim "preempt_disable",   -- 4128
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4129
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4130
      .br (.ne (.var "sv") (.var "tk")) 4135,   -- 4131
      .prim "pause",   -- 4132
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4133
      .jmp 4131,   -- 4134
      .choose "more" (.lit 2),   -- 4135
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4136
      .br (.eq (.var "cnt") (.lit 0)) 4139,   -- 4137
      .jmp 4149,   -- 4138
      .choose "t" (.lit 9),   -- 4139
      .load "m" (Ref.at "onts" (.var "t")),   -- 4140
      .br (.ne (.var "m") (.var "l")) 4145,   -- 4141
      .choose "t" (.lit 9),   -- 4142
      .load "m" (Ref.at "onts" (.var "t")),   -- 4143
      .jmp 4141,   -- 4144
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4145
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4146
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4147
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4148
      .br (.eq (.var "more") (.lit 0)) 4152,   -- 4149
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4150
      .jmp 4152,   -- 4151
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4152
      .prim "preempt_enable",   -- 4153
      .jmp 4155,   -- 4154
      .assign "cr" (.var "r"),   -- 4155
      .jmp 4252,   -- 4156
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 4243,   -- 4157
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 4158
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 4241,   -- 4159
      .assign "l" (.var "fdt"),   -- 4160
      .assign "me" .cpu,   -- 4161
      .load "self" (Ref.at "current" (.var "me")),   -- 4162
      .br .tt 4199,   -- 4163
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4164
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4168,   -- 4165
      .jmp 4199,   -- 4166
      .jmp 4168,   -- 4167
      .load "st" (Ref.at "state" (.var "old")),   -- 4168
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4172,   -- 4169
      .prim "pause",   -- 4170
      .jmp 4198,   -- 4171
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4172
      .prim "preempt_disable",   -- 4173
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4174
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4175
      .br (.ne (.var "sv") (.var "tk")) 4180,   -- 4176
      .prim "pause",   -- 4177
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4178
      .jmp 4176,   -- 4179
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4180
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4181
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4187,   -- 4182
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4183
      .prim "preempt_enable",   -- 4184
      .jmp 4199,   -- 4185
      .jmp 4198,   -- 4186
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4187
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4188
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4189
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4190
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4191
      .load "st2" (Ref.at "state" (.var "self")),   -- 4192
      .br (.eq (.var "st2") (.lit 0)) 4197,   -- 4193
      .prim "pause",   -- 4194
      .load "st2" (Ref.at "state" (.var "self")),   -- 4195
      .jmp 4193,   -- 4196
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 4197
      .jmp 4163,   -- 4198
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4199
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 4200
      .br (.lt (.var "fd") (.var "n")) 4208,   -- 4201
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 4202
      .br (.ne (.var "f") (.sym "NULL" 0)) 4207,   -- 4203
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 4204
      .assign "r" (.lit 0),   -- 4205
      .jmp 4207,   -- 4206
      .jmp 4208,   -- 4207
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4208
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4209
      .br (.eq (.var "w") (.lit 0)) 4213,   -- 4210
      .jmp 4240,   -- 4211
      .jmp 4213,   -- 4212
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4213
      .prim "preempt_disable",   -- 4214
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4215
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4216
      .br (.ne (.var "sv") (.var "tk")) 4221,   -- 4217
      .prim "pause",   -- 4218
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4219
      .jmp 4217,   -- 4220
      .choose "more" (.lit 2),   -- 4221
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4222
      .br (.eq (.var "cnt") (.lit 0)) 4225,   -- 4223
      .jmp 4235,   -- 4224
      .choose "t" (.lit 9),   -- 4225
      .load "m" (Ref.at "onts" (.var "t")),   -- 4226
      .br (.ne (.var "m") (.var "l")) 4231,   -- 4227
      .choose "t" (.lit 9),   -- 4228
      .load "m" (Ref.at "onts" (.var "t")),   -- 4229
      .jmp 4227,   -- 4230
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4231
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4232
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4233
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4234
      .br (.eq (.var "more") (.lit 0)) 4238,   -- 4235
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4236
      .jmp 4238,   -- 4237
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4238
      .prim "preempt_enable",   -- 4239
      .jmp 4241,   -- 4240
      .assign "cr" (.var "r"),   -- 4241
      .jmp 4252,   -- 4242
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 4246,   -- 4243
      .load "cr" (Ref.at "aflags" (.var "hf")),   -- 4244
      .jmp 4252,   -- 4245
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 4251,   -- 4246
      .assign "sets" (.add (.var "sets") (.lit 1)),   -- 4247
      .assign "setf" (.var "hf"),   -- 4248
      .assign "cr" (.lit 0),   -- 4249
      .jmp 4252,   -- 4250
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 4251
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 4252
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4253
      .br (.ne (.var "sn") (.var "ov")) 4258,   -- 4254
      .assign "ov" (.var "sn"),   -- 4255
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4256
      .jmp 4254,   -- 4257
      .jmp 5199,   -- 4258
      .br (.eq (.var "op") (.lit 14)) 5122,   -- 4259
      .assign "fdt" (.var "tab"),   -- 4260
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 4264,   -- 4261
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 4262
      .jmp 4789,   -- 4263
      .choose "fl" (.lit 2),   -- 4264
      .br (.eq (.var "fl") (.lit 0)) 4268,   -- 4265
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 4266
      .jmp 4789,   -- 4267
      .choose "nf" (.lit 3),   -- 4268
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 4269
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 4270
      .br (.eq (.var "ok") (.lit 0)) 4288,   -- 4271
      .assign "fa" (.var "nf"),   -- 4272
      .choose "nf" (.lit 3),   -- 4273
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 4274
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 4275
      .br (.eq (.var "ok") (.lit 0)) 4280,   -- 4276
      .assign "fb" (.var "nf"),   -- 4277
      .assign "pr" (.lit 0),   -- 4278
      .jmp 4287,   -- 4279
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 4280
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4281
      .br (.ne (.var "sn") (.var "ov")) 4286,   -- 4282
      .assign "ov" (.var "sn"),   -- 4283
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4284
      .jmp 4282,   -- 4285
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 4286
      .jmp 4289,   -- 4287
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 4288
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 4789,   -- 4289
      .assign "minfd" (.lit 0),   -- 4290
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 4291
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 4482,   -- 4292
      .assign "l" (.var "fdt"),   -- 4293
      .assign "me" .cpu,   -- 4294
      .load "self" (Ref.at "current" (.var "me")),   -- 4295
      .br .tt 4332,   -- 4296
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4297
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4301,   -- 4298
      .jmp 4332,   -- 4299
      .jmp 4301,   -- 4300
      .load "st" (Ref.at "state" (.var "old")),   -- 4301
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4305,   -- 4302
      .prim "pause",   -- 4303
      .jmp 4331,   -- 4304
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4305
      .prim "preempt_disable",   -- 4306
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4307
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4308
      .br (.ne (.var "sv") (.var "tk")) 4313,   -- 4309
      .prim "pause",   -- 4310
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4311
      .jmp 4309,   -- 4312
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4313
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4314
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4320,   -- 4315
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4316
      .prim "preempt_enable",   -- 4317
      .jmp 4332,   -- 4318
      .jmp 4331,   -- 4319
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4320
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4321
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4322
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4323
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4324
      .load "st2" (Ref.at "state" (.var "self")),   -- 4325
      .br (.eq (.var "st2") (.lit 0)) 4330,   -- 4326
      .prim "pause",   -- 4327
      .load "st2" (Ref.at "state" (.var "self")),   -- 4328
      .jmp 4326,   -- 4329
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 4330
      .jmp 4296,   -- 4331
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4332
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 4333
      .assign "i" (.var "minfd"),   -- 4334
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 4449,   -- 4335
      .br (.lt (.var "i") (.var "n")) 4378,   -- 4336
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 4337
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 4338
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 4376,   -- 4339
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 4340
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4341
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4342
      .br (.eq (.var "w") (.lit 0)) 4346,   -- 4343
      .jmp 4373,   -- 4344
      .jmp 4346,   -- 4345
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4346
      .prim "preempt_disable",   -- 4347
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4348
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4349
      .br (.ne (.var "sv") (.var "tk")) 4354,   -- 4350
      .prim "pause",   -- 4351
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4352
      .jmp 4350,   -- 4353
      .choose "more" (.lit 2),   -- 4354
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4355
      .br (.eq (.var "cnt") (.lit 0)) 4358,   -- 4356
      .jmp 4368,   -- 4357
      .choose "t" (.lit 9),   -- 4358
      .load "m" (Ref.at "onts" (.var "t")),   -- 4359
      .br (.ne (.var "m") (.var "l")) 4364,   -- 4360
      .choose "t" (.lit 9),   -- 4361
      .load "m" (Ref.at "onts" (.var "t")),   -- 4362
      .jmp 4360,   -- 4363
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4364
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4365
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4366
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4367
      .br (.eq (.var "more") (.lit 0)) 4371,   -- 4368
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4369
      .jmp 4371,   -- 4370
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4371
      .prim "preempt_enable",   -- 4372
      .assign "r" (.var "i"),   -- 4373
      .jmp 4483,   -- 4374
      .jmp 4376,   -- 4375
      .assign "i" (.add (.var "i") (.lit 1)),   -- 4376
      .jmp 4448,   -- 4377
      .assign "gr" (.lit 0),   -- 4378
      .choose "ns" (.lit 5),   -- 4379
      .br (.ne (.var "ns") (.lit 0)) 4393,   -- 4380
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 4381
      .br (.eq (.var "sk") (.lit 0)) 4391,   -- 4382
      .assign "j" (.lit 0),   -- 4383
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 4390,   -- 4384
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 4385
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 4386
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 4387
      .assign "j" (.add (.var "j") (.lit 1)),   -- 4388
      .jmp 4384,   -- 4389
      .jmp 4392,   -- 4390
      .assign "ns" (.lit 0),   -- 4391
      .jmp 4393,   -- 4392
      .br (.ne (.var "ns") (.sym "NULL" 0)) 4410,   -- 4393
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 4394
      .assign "j" (.lit 0),   -- 4395
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 4405,   -- 4396
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 4397
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 4398
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 4399
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 4400
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 4401
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 4402
      .assign "j" (.add (.var "j") (.lit 1)),   -- 4403
      .jmp 4396,   -- 4404
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 4405
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 4406
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 4407
      .assign "gr" (.lit 1),   -- 4408
      .jmp 4410,   -- 4409
      .br (.eq (.var "gr") (.lit 0)) 4446,   -- 4410
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4411
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4412
      .br (.eq (.var "w") (.lit 0)) 4416,   -- 4413
      .jmp 4443,   -- 4414
      .jmp 4416,   -- 4415
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4416
      .prim "preempt_disable",   -- 4417
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4418
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4419
      .br (.ne (.var "sv") (.var "tk")) 4424,   -- 4420
      .prim "pause",   -- 4421
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4422
      .jmp 4420,   -- 4423
      .choose "more" (.lit 2),   -- 4424
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4425
      .br (.eq (.var "cnt") (.lit 0)) 4428,   -- 4426
      .jmp 4438,   -- 4427
      .choose "t" (.lit 9),   -- 4428
      .load "m" (Ref.at "onts" (.var "t")),   -- 4429
      .br (.ne (.var "m") (.var "l")) 4434,   -- 4430
      .choose "t" (.lit 9),   -- 4431
      .load "m" (Ref.at "onts" (.var "t")),   -- 4432
      .jmp 4430,   -- 4433
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4434
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4435
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4436
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4437
      .br (.eq (.var "more") (.lit 0)) 4441,   -- 4438
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4439
      .jmp 4441,   -- 4440
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4441
      .prim "preempt_enable",   -- 4442
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 4443
      .jmp 4483,   -- 4444
      .jmp 4446,   -- 4445
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4446
      .assign "n" (.sym "FD_MAX" 1024),   -- 4447
      .jmp 4335,   -- 4448
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4449
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4450
      .br (.eq (.var "w") (.lit 0)) 4454,   -- 4451
      .jmp 4481,   -- 4452
      .jmp 4454,   -- 4453
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4454
      .prim "preempt_disable",   -- 4455
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4456
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4457
      .br (.ne (.var "sv") (.var "tk")) 4462,   -- 4458
      .prim "pause",   -- 4459
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4460
      .jmp 4458,   -- 4461
      .choose "more" (.lit 2),   -- 4462
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4463
      .br (.eq (.var "cnt") (.lit 0)) 4466,   -- 4464
      .jmp 4476,   -- 4465
      .choose "t" (.lit 9),   -- 4466
      .load "m" (Ref.at "onts" (.var "t")),   -- 4467
      .br (.ne (.var "m") (.var "l")) 4472,   -- 4468
      .choose "t" (.lit 9),   -- 4469
      .load "m" (Ref.at "onts" (.var "t")),   -- 4470
      .jmp 4468,   -- 4471
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4472
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4473
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4474
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4475
      .br (.eq (.var "more") (.lit 0)) 4479,   -- 4476
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4477
      .jmp 4479,   -- 4478
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4479
      .prim "preempt_enable",   -- 4480
      .jmp 4483,   -- 4481
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 4482
      .assign "ra" (.var "r"),   -- 4483
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 4775,   -- 4484
      .assign "minfd" (.lit 0),   -- 4485
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 4486
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 4677,   -- 4487
      .assign "l" (.var "fdt"),   -- 4488
      .assign "me" .cpu,   -- 4489
      .load "self" (Ref.at "current" (.var "me")),   -- 4490
      .br .tt 4527,   -- 4491
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4492
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4496,   -- 4493
      .jmp 4527,   -- 4494
      .jmp 4496,   -- 4495
      .load "st" (Ref.at "state" (.var "old")),   -- 4496
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4500,   -- 4497
      .prim "pause",   -- 4498
      .jmp 4526,   -- 4499
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4500
      .prim "preempt_disable",   -- 4501
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4502
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4503
      .br (.ne (.var "sv") (.var "tk")) 4508,   -- 4504
      .prim "pause",   -- 4505
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4506
      .jmp 4504,   -- 4507
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4508
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4509
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4515,   -- 4510
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4511
      .prim "preempt_enable",   -- 4512
      .jmp 4527,   -- 4513
      .jmp 4526,   -- 4514
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4515
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4516
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4517
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4518
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4519
      .load "st2" (Ref.at "state" (.var "self")),   -- 4520
      .br (.eq (.var "st2") (.lit 0)) 4525,   -- 4521
      .prim "pause",   -- 4522
      .load "st2" (Ref.at "state" (.var "self")),   -- 4523
      .jmp 4521,   -- 4524
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 4525
      .jmp 4491,   -- 4526
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4527
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 4528
      .assign "i" (.var "minfd"),   -- 4529
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 4644,   -- 4530
      .br (.lt (.var "i") (.var "n")) 4573,   -- 4531
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 4532
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 4533
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 4571,   -- 4534
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 4535
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4536
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4537
      .br (.eq (.var "w") (.lit 0)) 4541,   -- 4538
      .jmp 4568,   -- 4539
      .jmp 4541,   -- 4540
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4541
      .prim "preempt_disable",   -- 4542
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4543
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4544
      .br (.ne (.var "sv") (.var "tk")) 4549,   -- 4545
      .prim "pause",   -- 4546
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4547
      .jmp 4545,   -- 4548
      .choose "more" (.lit 2),   -- 4549
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4550
      .br (.eq (.var "cnt") (.lit 0)) 4553,   -- 4551
      .jmp 4563,   -- 4552
      .choose "t" (.lit 9),   -- 4553
      .load "m" (Ref.at "onts" (.var "t")),   -- 4554
      .br (.ne (.var "m") (.var "l")) 4559,   -- 4555
      .choose "t" (.lit 9),   -- 4556
      .load "m" (Ref.at "onts" (.var "t")),   -- 4557
      .jmp 4555,   -- 4558
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4559
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4560
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4561
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4562
      .br (.eq (.var "more") (.lit 0)) 4566,   -- 4563
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4564
      .jmp 4566,   -- 4565
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4566
      .prim "preempt_enable",   -- 4567
      .assign "r" (.var "i"),   -- 4568
      .jmp 4678,   -- 4569
      .jmp 4571,   -- 4570
      .assign "i" (.add (.var "i") (.lit 1)),   -- 4571
      .jmp 4643,   -- 4572
      .assign "gr" (.lit 0),   -- 4573
      .choose "ns" (.lit 5),   -- 4574
      .br (.ne (.var "ns") (.lit 0)) 4588,   -- 4575
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 4576
      .br (.eq (.var "sk") (.lit 0)) 4586,   -- 4577
      .assign "j" (.lit 0),   -- 4578
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 4585,   -- 4579
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 4580
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 4581
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 4582
      .assign "j" (.add (.var "j") (.lit 1)),   -- 4583
      .jmp 4579,   -- 4584
      .jmp 4587,   -- 4585
      .assign "ns" (.lit 0),   -- 4586
      .jmp 4588,   -- 4587
      .br (.ne (.var "ns") (.sym "NULL" 0)) 4605,   -- 4588
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 4589
      .assign "j" (.lit 0),   -- 4590
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 4600,   -- 4591
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 4592
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 4593
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 4594
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 4595
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 4596
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 4597
      .assign "j" (.add (.var "j") (.lit 1)),   -- 4598
      .jmp 4591,   -- 4599
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 4600
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 4601
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 4602
      .assign "gr" (.lit 1),   -- 4603
      .jmp 4605,   -- 4604
      .br (.eq (.var "gr") (.lit 0)) 4641,   -- 4605
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4606
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4607
      .br (.eq (.var "w") (.lit 0)) 4611,   -- 4608
      .jmp 4638,   -- 4609
      .jmp 4611,   -- 4610
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4611
      .prim "preempt_disable",   -- 4612
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4613
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4614
      .br (.ne (.var "sv") (.var "tk")) 4619,   -- 4615
      .prim "pause",   -- 4616
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4617
      .jmp 4615,   -- 4618
      .choose "more" (.lit 2),   -- 4619
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4620
      .br (.eq (.var "cnt") (.lit 0)) 4623,   -- 4621
      .jmp 4633,   -- 4622
      .choose "t" (.lit 9),   -- 4623
      .load "m" (Ref.at "onts" (.var "t")),   -- 4624
      .br (.ne (.var "m") (.var "l")) 4629,   -- 4625
      .choose "t" (.lit 9),   -- 4626
      .load "m" (Ref.at "onts" (.var "t")),   -- 4627
      .jmp 4625,   -- 4628
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4629
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4630
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4631
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4632
      .br (.eq (.var "more") (.lit 0)) 4636,   -- 4633
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4634
      .jmp 4636,   -- 4635
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4636
      .prim "preempt_enable",   -- 4637
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 4638
      .jmp 4678,   -- 4639
      .jmp 4641,   -- 4640
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4641
      .assign "n" (.sym "FD_MAX" 1024),   -- 4642
      .jmp 4530,   -- 4643
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4644
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4645
      .br (.eq (.var "w") (.lit 0)) 4649,   -- 4646
      .jmp 4676,   -- 4647
      .jmp 4649,   -- 4648
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4649
      .prim "preempt_disable",   -- 4650
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4651
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4652
      .br (.ne (.var "sv") (.var "tk")) 4657,   -- 4653
      .prim "pause",   -- 4654
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4655
      .jmp 4653,   -- 4656
      .choose "more" (.lit 2),   -- 4657
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4658
      .br (.eq (.var "cnt") (.lit 0)) 4661,   -- 4659
      .jmp 4671,   -- 4660
      .choose "t" (.lit 9),   -- 4661
      .load "m" (Ref.at "onts" (.var "t")),   -- 4662
      .br (.ne (.var "m") (.var "l")) 4667,   -- 4663
      .choose "t" (.lit 9),   -- 4664
      .load "m" (Ref.at "onts" (.var "t")),   -- 4665
      .jmp 4663,   -- 4666
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4667
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4668
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4669
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4670
      .br (.eq (.var "more") (.lit 0)) 4674,   -- 4671
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4672
      .jmp 4674,   -- 4673
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4674
      .prim "preempt_enable",   -- 4675
      .jmp 4678,   -- 4676
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 4677
      .assign "rb" (.var "r"),   -- 4678
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 4687,   -- 4679
      .assign "kT" (.var "fdt"),   -- 4680
      .assign "kA" (.var "ra"),   -- 4681
      .assign "kB" (.var "rb"),   -- 4682
      .assign "kRd" (.var "fa"),   -- 4683
      .assign "kWr" (.var "fb"),   -- 4684
      .assign "pr" (.lit 0),   -- 4685
      .jmp 4774,   -- 4686
      .assign "fd" (.var "ra"),   -- 4687
      .assign "l" (.var "fdt"),   -- 4688
      .assign "me" .cpu,   -- 4689
      .load "self" (Ref.at "current" (.var "me")),   -- 4690
      .br .tt 4727,   -- 4691
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4692
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4696,   -- 4693
      .jmp 4727,   -- 4694
      .jmp 4696,   -- 4695
      .load "st" (Ref.at "state" (.var "old")),   -- 4696
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4700,   -- 4697
      .prim "pause",   -- 4698
      .jmp 4726,   -- 4699
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4700
      .prim "preempt_disable",   -- 4701
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4702
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4703
      .br (.ne (.var "sv") (.var "tk")) 4708,   -- 4704
      .prim "pause",   -- 4705
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4706
      .jmp 4704,   -- 4707
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4708
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4709
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4715,   -- 4710
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4711
      .prim "preempt_enable",   -- 4712
      .jmp 4727,   -- 4713
      .jmp 4726,   -- 4714
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4715
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4716
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4717
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4718
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4719
      .load "st2" (Ref.at "state" (.var "self")),   -- 4720
      .br (.eq (.var "st2") (.lit 0)) 4725,   -- 4721
      .prim "pause",   -- 4722
      .load "st2" (Ref.at "state" (.var "self")),   -- 4723
      .jmp 4721,   -- 4724
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 4725
      .jmp 4691,   -- 4726
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4727
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 4728
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4729
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4730
      .br (.eq (.var "w") (.lit 0)) 4734,   -- 4731
      .jmp 4761,   -- 4732
      .jmp 4734,   -- 4733
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4734
      .prim "preempt_disable",   -- 4735
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4736
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4737
      .br (.ne (.var "sv") (.var "tk")) 4742,   -- 4738
      .prim "pause",   -- 4739
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4740
      .jmp 4738,   -- 4741
      .choose "more" (.lit 2),   -- 4742
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4743
      .br (.eq (.var "cnt") (.lit 0)) 4746,   -- 4744
      .jmp 4756,   -- 4745
      .choose "t" (.lit 9),   -- 4746
      .load "m" (Ref.at "onts" (.var "t")),   -- 4747
      .br (.ne (.var "m") (.var "l")) 4752,   -- 4748
      .choose "t" (.lit 9),   -- 4749
      .load "m" (Ref.at "onts" (.var "t")),   -- 4750
      .jmp 4748,   -- 4751
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4752
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4753
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4754
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4755
      .br (.eq (.var "more") (.lit 0)) 4759,   -- 4756
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4757
      .jmp 4759,   -- 4758
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4759
      .prim "preempt_enable",   -- 4760
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 4761
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4762
      .br (.ne (.var "sn") (.var "ov")) 4767,   -- 4763
      .assign "ov" (.var "sn"),   -- 4764
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4765
      .jmp 4763,   -- 4766
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 4767
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4768
      .br (.ne (.var "sn") (.var "ov")) 4773,   -- 4769
      .assign "ov" (.var "sn"),   -- 4770
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4771
      .jmp 4769,   -- 4772
      .assign "pr" (.var "rb"),   -- 4773
      .jmp 4788,   -- 4774
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 4775
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4776
      .br (.ne (.var "sn") (.var "ov")) 4781,   -- 4777
      .assign "ov" (.var "sn"),   -- 4778
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4779
      .jmp 4777,   -- 4780
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 4781
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4782
      .br (.ne (.var "sn") (.var "ov")) 4787,   -- 4783
      .assign "ov" (.var "sn"),   -- 4784
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4785
      .jmp 4783,   -- 4786
      .assign "pr" (.var "ra"),   -- 4787
      .jmp 4789,   -- 4788
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 5121,   -- 4789
      .choose "go" (.lit 2),   -- 4790
      .br (.ne (.var "go") (.lit 0)) 4959,   -- 4791
      .assign "fdt" (.var "kT"),   -- 4792
      .assign "ra" (.var "kA"),   -- 4793
      .assign "rb" (.var "kB"),   -- 4794
      .assign "fa" (.var "kRd"),   -- 4795
      .assign "fb" (.var "kWr"),   -- 4796
      .assign "fd" (.var "ra"),   -- 4797
      .assign "l" (.var "fdt"),   -- 4798
      .assign "me" .cpu,   -- 4799
      .load "self" (Ref.at "current" (.var "me")),   -- 4800
      .br .tt 4837,   -- 4801
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4802
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4806,   -- 4803
      .jmp 4837,   -- 4804
      .jmp 4806,   -- 4805
      .load "st" (Ref.at "state" (.var "old")),   -- 4806
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4810,   -- 4807
      .prim "pause",   -- 4808
      .jmp 4836,   -- 4809
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4810
      .prim "preempt_disable",   -- 4811
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4812
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4813
      .br (.ne (.var "sv") (.var "tk")) 4818,   -- 4814
      .prim "pause",   -- 4815
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4816
      .jmp 4814,   -- 4817
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4818
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4819
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4825,   -- 4820
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4821
      .prim "preempt_enable",   -- 4822
      .jmp 4837,   -- 4823
      .jmp 4836,   -- 4824
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4825
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4826
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4827
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4828
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4829
      .load "st2" (Ref.at "state" (.var "self")),   -- 4830
      .br (.eq (.var "st2") (.lit 0)) 4835,   -- 4831
      .prim "pause",   -- 4832
      .load "st2" (Ref.at "state" (.var "self")),   -- 4833
      .jmp 4831,   -- 4834
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 4835
      .jmp 4801,   -- 4836
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4837
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 4838
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4839
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4840
      .br (.eq (.var "w") (.lit 0)) 4844,   -- 4841
      .jmp 4871,   -- 4842
      .jmp 4844,   -- 4843
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4844
      .prim "preempt_disable",   -- 4845
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4846
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4847
      .br (.ne (.var "sv") (.var "tk")) 4852,   -- 4848
      .prim "pause",   -- 4849
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4850
      .jmp 4848,   -- 4851
      .choose "more" (.lit 2),   -- 4852
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4853
      .br (.eq (.var "cnt") (.lit 0)) 4856,   -- 4854
      .jmp 4866,   -- 4855
      .choose "t" (.lit 9),   -- 4856
      .load "m" (Ref.at "onts" (.var "t")),   -- 4857
      .br (.ne (.var "m") (.var "l")) 4862,   -- 4858
      .choose "t" (.lit 9),   -- 4859
      .load "m" (Ref.at "onts" (.var "t")),   -- 4860
      .jmp 4858,   -- 4861
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4862
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4863
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4864
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4865
      .br (.eq (.var "more") (.lit 0)) 4869,   -- 4866
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4867
      .jmp 4869,   -- 4868
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4869
      .prim "preempt_enable",   -- 4870
      .assign "fd" (.var "rb"),   -- 4871
      .assign "l" (.var "fdt"),   -- 4872
      .assign "me" .cpu,   -- 4873
      .load "self" (Ref.at "current" (.var "me")),   -- 4874
      .br .tt 4911,   -- 4875
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4876
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4880,   -- 4877
      .jmp 4911,   -- 4878
      .jmp 4880,   -- 4879
      .load "st" (Ref.at "state" (.var "old")),   -- 4880
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4884,   -- 4881
      .prim "pause",   -- 4882
      .jmp 4910,   -- 4883
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4884
      .prim "preempt_disable",   -- 4885
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4886
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4887
      .br (.ne (.var "sv") (.var "tk")) 4892,   -- 4888
      .prim "pause",   -- 4889
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4890
      .jmp 4888,   -- 4891
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4892
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4893
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4899,   -- 4894
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4895
      .prim "preempt_enable",   -- 4896
      .jmp 4911,   -- 4897
      .jmp 4910,   -- 4898
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4899
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4900
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4901
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4902
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4903
      .load "st2" (Ref.at "state" (.var "self")),   -- 4904
      .br (.eq (.var "st2") (.lit 0)) 4909,   -- 4905
      .prim "pause",   -- 4906
      .load "st2" (Ref.at "state" (.var "self")),   -- 4907
      .jmp 4905,   -- 4908
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 4909
      .jmp 4875,   -- 4910
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 4911
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 4912
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4913
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4914
      .br (.eq (.var "w") (.lit 0)) 4918,   -- 4915
      .jmp 4945,   -- 4916
      .jmp 4918,   -- 4917
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4918
      .prim "preempt_disable",   -- 4919
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4920
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4921
      .br (.ne (.var "sv") (.var "tk")) 4926,   -- 4922
      .prim "pause",   -- 4923
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4924
      .jmp 4922,   -- 4925
      .choose "more" (.lit 2),   -- 4926
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4927
      .br (.eq (.var "cnt") (.lit 0)) 4930,   -- 4928
      .jmp 4940,   -- 4929
      .choose "t" (.lit 9),   -- 4930
      .load "m" (Ref.at "onts" (.var "t")),   -- 4931
      .br (.ne (.var "m") (.var "l")) 4936,   -- 4932
      .choose "t" (.lit 9),   -- 4933
      .load "m" (Ref.at "onts" (.var "t")),   -- 4934
      .jmp 4932,   -- 4935
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4936
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4937
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4938
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 4939
      .br (.eq (.var "more") (.lit 0)) 4943,   -- 4940
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4941
      .jmp 4943,   -- 4942
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4943
      .prim "preempt_enable",   -- 4944
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 4945
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4946
      .br (.ne (.var "sn") (.var "ov")) 4951,   -- 4947
      .assign "ov" (.var "sn"),   -- 4948
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4949
      .jmp 4947,   -- 4950
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 4951
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4952
      .br (.ne (.var "sn") (.var "ov")) 4957,   -- 4953
      .assign "ov" (.var "sn"),   -- 4954
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4955
      .jmp 4953,   -- 4956
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 4957
      .jmp 5120,   -- 4958
      .assign "fdt" (.var "kT"),   -- 4959
      .assign "ra" (.var "kA"),   -- 4960
      .assign "rb" (.var "kB"),   -- 4961
      .assign "fa" (.var "kRd"),   -- 4962
      .assign "fb" (.var "kWr"),   -- 4963
      .assign "fd" (.var "ra"),   -- 4964
      .assign "f" (.var "fa"),   -- 4965
      .choose "cloexec" (.lit 2),   -- 4966
      .assign "l" (.var "fdt"),   -- 4967
      .assign "me" .cpu,   -- 4968
      .load "self" (Ref.at "current" (.var "me")),   -- 4969
      .br .tt 5006,   -- 4970
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4971
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4975,   -- 4972
      .jmp 5006,   -- 4973
      .jmp 4975,   -- 4974
      .load "st" (Ref.at "state" (.var "old")),   -- 4975
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4979,   -- 4976
      .prim "pause",   -- 4977
      .jmp 5005,   -- 4978
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4979
      .prim "preempt_disable",   -- 4980
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4981
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4982
      .br (.ne (.var "sv") (.var "tk")) 4987,   -- 4983
      .prim "pause",   -- 4984
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4985
      .jmp 4983,   -- 4986
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4987
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4988
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4994,   -- 4989
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4990
      .prim "preempt_enable",   -- 4991
      .jmp 5006,   -- 4992
      .jmp 5005,   -- 4993
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4994
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4995
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4996
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4997
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4998
      .load "st2" (Ref.at "state" (.var "self")),   -- 4999
      .br (.eq (.var "st2") (.lit 0)) 5004,   -- 5000
      .prim "pause",   -- 5001
      .load "st2" (Ref.at "state" (.var "self")),   -- 5002
      .jmp 5000,   -- 5003
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 5004
      .jmp 4970,   -- 5005
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 5006
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 5007
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 5008
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 5009
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 5010
      .load "w" (Ref.at "waiters" (.var "l")),   -- 5011
      .br (.eq (.var "w") (.lit 0)) 5015,   -- 5012
      .jmp 5042,   -- 5013
      .jmp 5015,   -- 5014
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 5015
      .prim "preempt_disable",   -- 5016
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 5017
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5018
      .br (.ne (.var "sv") (.var "tk")) 5023,   -- 5019
      .prim "pause",   -- 5020
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5021
      .jmp 5019,   -- 5022
      .choose "more" (.lit 2),   -- 5023
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 5024
      .br (.eq (.var "cnt") (.lit 0)) 5027,   -- 5025
      .jmp 5037,   -- 5026
      .choose "t" (.lit 9),   -- 5027
      .load "m" (Ref.at "onts" (.var "t")),   -- 5028
      .br (.ne (.var "m") (.var "l")) 5033,   -- 5029
      .choose "t" (.lit 9),   -- 5030
      .load "m" (Ref.at "onts" (.var "t")),   -- 5031
      .jmp 5029,   -- 5032
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 5033
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 5034
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 5035
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 5036
      .br (.eq (.var "more") (.lit 0)) 5040,   -- 5037
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 5038
      .jmp 5040,   -- 5039
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 5040
      .prim "preempt_enable",   -- 5041
      .assign "fd" (.var "rb"),   -- 5042
      .assign "f" (.var "fb"),   -- 5043
      .choose "cloexec" (.lit 2),   -- 5044
      .assign "l" (.var "fdt"),   -- 5045
      .assign "me" .cpu,   -- 5046
      .load "self" (Ref.at "current" (.var "me")),   -- 5047
      .br .tt 5084,   -- 5048
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 5049
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 5053,   -- 5050
      .jmp 5084,   -- 5051
      .jmp 5053,   -- 5052
      .load "st" (Ref.at "state" (.var "old")),   -- 5053
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 5057,   -- 5054
      .prim "pause",   -- 5055
      .jmp 5083,   -- 5056
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 5057
      .prim "preempt_disable",   -- 5058
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 5059
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5060
      .br (.ne (.var "sv") (.var "tk")) 5065,   -- 5061
      .prim "pause",   -- 5062
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5063
      .jmp 5061,   -- 5064
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 5065
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 5066
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 5072,   -- 5067
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 5068
      .prim "preempt_enable",   -- 5069
      .jmp 5084,   -- 5070
      .jmp 5083,   -- 5071
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 5072
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 5073
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 5074
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 5075
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 5076
      .load "st2" (Ref.at "state" (.var "self")),   -- 5077
      .br (.eq (.var "st2") (.lit 0)) 5082,   -- 5078
      .prim "pause",   -- 5079
      .load "st2" (Ref.at "state" (.var "self")),   -- 5080
      .jmp 5078,   -- 5081
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 5082
      .jmp 5048,   -- 5083
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 5084
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 5085
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 5086
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 5087
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 5088
      .load "w" (Ref.at "waiters" (.var "l")),   -- 5089
      .br (.eq (.var "w") (.lit 0)) 5093,   -- 5090
      .jmp 5120,   -- 5091
      .jmp 5093,   -- 5092
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 5093
      .prim "preempt_disable",   -- 5094
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 5095
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5096
      .br (.ne (.var "sv") (.var "tk")) 5101,   -- 5097
      .prim "pause",   -- 5098
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5099
      .jmp 5097,   -- 5100
      .choose "more" (.lit 2),   -- 5101
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 5102
      .br (.eq (.var "cnt") (.lit 0)) 5105,   -- 5103
      .jmp 5115,   -- 5104
      .choose "t" (.lit 9),   -- 5105
      .load "m" (Ref.at "onts" (.var "t")),   -- 5106
      .br (.ne (.var "m") (.var "l")) 5111,   -- 5107
      .choose "t" (.lit 9),   -- 5108
      .load "m" (Ref.at "onts" (.var "t")),   -- 5109
      .jmp 5107,   -- 5110
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 5111
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 5112
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 5113
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 5114
      .br (.eq (.var "more") (.lit 0)) 5118,   -- 5115
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 5116
      .jmp 5118,   -- 5117
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 5118
      .prim "preempt_enable",   -- 5119
      .jmp 5121,   -- 5120
      .jmp 5199,   -- 5121
      .br (.eq (.var "op") (.lit 15)) 5199,   -- 5122
      .br (.ne (.var "tab") (.lit 0)) 5198,   -- 5123
      .assign "fdt" (.var "tab"),   -- 5124
      .assign "l" (.var "fdt"),   -- 5125
      .assign "me" .cpu,   -- 5126
      .load "self" (Ref.at "current" (.var "me")),   -- 5127
      .br .tt 5164,   -- 5128
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 5129
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 5133,   -- 5130
      .jmp 5164,   -- 5131
      .jmp 5133,   -- 5132
      .load "st" (Ref.at "state" (.var "old")),   -- 5133
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 5137,   -- 5134
      .prim "pause",   -- 5135
      .jmp 5163,   -- 5136
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 5137
      .prim "preempt_disable",   -- 5138
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 5139
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5140
      .br (.ne (.var "sv") (.var "tk")) 5145,   -- 5141
      .prim "pause",   -- 5142
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5143
      .jmp 5141,   -- 5144
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 5145
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 5146
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 5152,   -- 5147
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 5148
      .prim "preempt_enable",   -- 5149
      .jmp 5164,   -- 5150
      .jmp 5163,   -- 5151
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 5152
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 5153
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 5154
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 5155
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 5156
      .load "st2" (Ref.at "state" (.var "self")),   -- 5157
      .br (.eq (.var "st2") (.lit 0)) 5162,   -- 5158
      .prim "pause",   -- 5159
      .load "st2" (Ref.at "state" (.var "self")),   -- 5160
      .jmp 5158,   -- 5161
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 5162
      .jmp 5128,   -- 5163
      .load "r" (Ref.at "cap" (.var "fdt")),   -- 5164
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 5165
      .load "w" (Ref.at "waiters" (.var "l")),   -- 5166
      .br (.eq (.var "w") (.lit 0)) 5170,   -- 5167
      .jmp 5197,   -- 5168
      .jmp 5170,   -- 5169
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 5170
      .prim "preempt_disable",   -- 5171
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 5172
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5173
      .br (.ne (.var "sv") (.var "tk")) 5178,   -- 5174
      .prim "pause",   -- 5175
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 5176
      .jmp 5174,   -- 5177
      .choose "more" (.lit 2),   -- 5178
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 5179
      .br (.eq (.var "cnt") (.lit 0)) 5182,   -- 5180
      .jmp 5192,   -- 5181
      .choose "t" (.lit 9),   -- 5182
      .load "m" (Ref.at "onts" (.var "t")),   -- 5183
      .br (.ne (.var "m") (.var "l")) 5188,   -- 5184
      .choose "t" (.lit 9),   -- 5185
      .load "m" (Ref.at "onts" (.var "t")),   -- 5186
      .jmp 5184,   -- 5187
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 5188
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 5189
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 5190
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 5191
      .br (.eq (.var "more") (.lit 0)) 5195,   -- 5192
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 5193
      .jmp 5195,   -- 5194
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 5195
      .prim "preempt_enable",   -- 5196
      .jmp 5198,   -- 5197
      .jmp 5199,   -- 5198
      .jmp 2   -- 5199
    ]

set_option maxRecDepth 200000 in
theorem progR_eq : progR = progRL := by decide +kernel

theorem progRL_length : progRL.length = 5200 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The pc map onto files/calls_fdg.lean's `prog`, printed from
`phiOf`. -/
def phiTable : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 23, 23, 23,
   23, 23, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23,
   23, 23, 23, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33,
   33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 35, 36,
   37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60,
   61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 80, 80, 80, 80, 80,
   75, 76, 76, 76, 76, 76, 76, 76, 76, 77, 78, 78, 78, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80,
   80, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90,
   90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 91, 92, 93, 94, 95,
   96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
   116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134,
   135, 137, 137, 137, 137, 137, 137, 132, 133, 133, 133, 133, 133, 133, 133, 133, 134, 135, 135,
   135, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 138, 139, 140, 141, 142,
   143, 144, 145, 146, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147,
   147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 148, 149,
   150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168,
   169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187,
   188, 189, 190, 191, 192, 194, 194, 194, 194, 194, 194, 189, 190, 190, 190, 190, 190, 190, 190,
   190, 191, 192, 192, 192, 194, 194, 194, 194, 194, 194, 194, 194, 194, 194, 194, 194, 194, 195,
   196, 197, 198, 199, 200, 201, 202, 203, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204,
   204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204, 204,
   204, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221,
   222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 249, 251, 251, 251, 251, 251, 251, 246, 247, 247, 247,
   247, 247, 247, 247, 247, 248, 249, 249, 249, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251,
   251, 251, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 261, 261, 261, 261, 261, 261,
   261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261, 261,
   261, 261, 261, 261, 261, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274,
   275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 289, 289, 289, 289, 289, 289,
   284, 285, 285, 285, 285, 285, 285, 285, 285, 286, 287, 287, 287, 289, 289, 289, 289, 289, 289,
   289, 289, 289, 289, 289, 289, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 299, 299,
   299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 299,
   299, 299, 299, 299, 299, 299, 299, 299, 299, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308,
   309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327,
   328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 341, 341, 341, 341, 341, 341, 336,
   337, 337, 337, 337, 337, 337, 337, 337, 338, 339, 339, 339, 341, 341, 341, 341, 341, 341, 341,
   341, 341, 341, 341, 341, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 351, 351, 351,
   351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351,
   351, 351, 351, 351, 351, 351, 351, 351, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361,
   362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380,
   381, 382, 383, 384, 385, 387, 387, 387, 387, 387, 387, 382, 383, 383, 383, 383, 383, 383, 383,
   383, 384, 385, 385, 385, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 388,
   389, 390, 391, 392, 393, 394, 395, 396, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397,
   397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397,
   397, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414,
   415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 429, 429, 429, 429, 429, 429,
   424, 425, 425, 425, 425, 425, 425, 425, 425, 426, 427, 427, 427, 429, 429, 429, 429, 429, 429,
   429, 429, 429, 429, 429, 429, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 438, 438, 438,
   438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438,
   438, 438, 438, 438, 438, 438, 438, 438, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448,
   449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467,
   468, 469, 470, 471, 472, 473, 474, 475, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476,
   476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476, 476,
   476, 476, 477, 478, 479, 480, 481, 482, 483, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484,
   484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484, 484,
   484, 484, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 495, 495, 495, 495, 495,
   495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495, 495,
   495, 495, 495, 495, 495, 495, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507,
   508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526,
   527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 539, 539, 539, 539, 539, 539, 534, 535,
   535, 535, 535, 535, 535, 535, 535, 536, 537, 537, 537, 539, 539, 539, 539, 539, 539, 539, 539,
   539, 539, 539, 539, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 548, 548, 548, 548, 548,
   548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548, 548,
   548, 548, 548, 548, 548, 548, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560,
   561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579,
   580, 581, 582, 583, 584, 585, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586,
   586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586, 586,
   587, 588, 589, 590, 591, 592, 593, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594,
   594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594,
   594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 605, 605, 605, 605, 605, 605, 605,
   605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605,
   605, 605, 605, 605, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619,
   620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638,
   639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657,
   658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676,
   678, 678, 678, 678, 678, 678, 673, 674, 674, 674, 674, 674, 674, 674, 674, 675, 676, 676, 676,
   678, 678, 678, 678, 678, 678, 678, 678, 678, 678, 678, 678, 678, 679, 680, 681, 682, 683, 684,
   685, 686, 687, 688, 689, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690,
   690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 690, 691,
   692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710,
   711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729,
   729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729,
   729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 729, 730, 731, 732, 733, 734, 735, 736,
   736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736,
   736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 737, 738, 739, 740, 741, 742, 743,
   744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762,
   763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781,
   782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800,
   801, 802, 803, 804, 805, 806, 807, 808, 809, 811, 811, 811, 811, 811, 811, 806, 807, 807, 807,
   807, 807, 807, 807, 807, 808, 809, 809, 809, 811, 811, 811, 811, 811, 811, 811, 811, 811, 811,
   811, 811, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827,
   828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846,
   847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 864, 865,
   866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 878, 878, 878, 878, 878, 878,
   878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878, 878,
   878, 878, 878, 878, 878, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891,
   892, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893,
   893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 893, 894, 895, 896, 897, 898,
   899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917,
   918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936,
   937, 938, 939, 940, 942, 942, 942, 942, 942, 942, 937, 938, 938, 938, 938, 938, 938, 938, 938,
   939, 940, 940, 940, 942, 942, 942, 942, 942, 942, 942, 942, 942, 942, 942, 942, 942, 943, 944,
   945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954,
   954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954,
   954, 954, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970,
   971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989,
   990, 991, 992, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993,
   993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 993, 994, 995, 996,
   997, 998, 999, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000,
   1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000,
   1000, 1000, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013,
   1014, 1015, 1016, 1017, 1018, 1019, 1020, 1022, 1022, 1022, 1022, 1022, 1022, 1017, 1018, 1018,
   1018, 1018, 1018, 1018, 1018, 1018, 1019, 1020, 1020, 1020, 1022, 1022, 1022, 1022, 1022, 1022,
   1022, 1022, 1022, 1022, 1022, 1022, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031,
   1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032,
   1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032, 1032,
   1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048,
   1050, 1050, 1050, 1050, 1050, 1050, 1045, 1046, 1046, 1046, 1046, 1046, 1046, 1046, 1046, 1047,
   1048, 1048, 1048, 1050, 1050, 1050, 1050, 1050, 1050, 1050, 1050, 1050, 1050, 1050, 1050, 1050,
   1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1060, 1060, 1060, 1060, 1060, 1060,
   1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060,
   1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067,
   1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083,
   1084, 1085, 1086, 1088, 1088, 1088, 1088, 1088, 1088, 1083, 1084, 1084, 1084, 1084, 1084, 1084,
   1084, 1084, 1085, 1086, 1086, 1086, 1088, 1088, 1088, 1088, 1088, 1088, 1088, 1088, 1088, 1088,
   1088, 1088, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1097, 1097, 1097, 1097,
   1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097,
   1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1097, 1098, 1099, 1100, 1101, 1102,
   1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118,
   1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134,
   1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135,
   1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135,
   1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143,
   1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143,
   1143, 1143, 1143, 1143, 1143, 1143, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152,
   1153, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154,
   1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154, 1154,
   1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169,
   1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1180, 1180, 1180, 1180, 1180, 1180, 1175,
   1176, 1176, 1176, 1176, 1176, 1176, 1176, 1176, 1177, 1178, 1178, 1178, 1180, 1180, 1180, 1180,
   1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187,
   1188, 1189, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190,
   1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190, 1190,
   1190, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204,
   1205, 1206, 1208, 1208, 1208, 1208, 1208, 1208, 1203, 1204, 1204, 1204, 1204, 1204, 1204, 1204,
   1204, 1205, 1206, 1206, 1206, 1208, 1208, 1208, 1208, 1208, 1208, 1208, 1208, 1208, 1208, 1208,
   1208, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1219, 1219, 1219,
   1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219,
   1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1219, 1220, 1221, 1222, 1223,
   1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1237, 1237, 1237, 1237,
   1237, 1237, 1232, 1233, 1233, 1233, 1233, 1233, 1233, 1233, 1233, 1234, 1235, 1235, 1235, 1237,
   1237, 1237, 1237, 1237, 1237, 1237, 1237, 1237, 1237, 1237, 1237, 1237, 1238, 1239, 1240, 1241,
   1242, 1243, 1244, 1245, 1246, 1247, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248,
   1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248, 1248,
   1248, 1248, 1248, 1248, 1248, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258,
   1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273, 1274,
   1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1287, 1287, 1287,
   1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287,
   1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1287, 1288, 1289, 1290, 1291,
   1292, 1293, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294,
   1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294, 1294,
   1294, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308,
   1309, 1311, 1311, 1311, 1311, 1311, 1311, 1306, 1307, 1307, 1307, 1307, 1307, 1307, 1307, 1307,
   1308, 1309, 1309, 1309, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311,
   1311, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1322, 1322, 1322, 1322,
   1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322,
   1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1323, 1324, 1325, 1326, 1327,
   1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343,
   1344, 1345, 1346, 1347, 1348, 1349, 1350, 1351, 1352, 1353, 1354, 1355, 1356, 1357, 1358, 1359,
   1360, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361,
   1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361, 1361,
   1361, 1362, 1363, 1364, 1365, 1366, 1367, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368,
   1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368,
   1368, 1368, 1368, 1368, 1368, 1368, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377,
   1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386, 1387, 1388, 1389, 1390, 1391, 1392, 1394,
   1394, 1394, 1394, 1394, 1394, 1389, 1390, 1390, 1390, 1390, 1390, 1390, 1390, 1390, 1391, 1392,
   1392, 1392, 1394, 1394, 1394, 1394, 1394, 1394, 1394, 1394, 1394, 1394, 1394, 1394, 1394, 1395,
   1396, 1397, 1398, 1399, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400,
   1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400, 1400,
   1400, 1400, 1400, 1400, 1401, 1402, 1403, 1404, 1405, 1406, 1407, 1409, 1409, 1409, 1409, 1409,
   1409, 1404, 1405, 1405, 1405, 1405, 1405, 1405, 1405, 1405, 1406, 1407, 1407, 1407, 1409, 1409,
   1409, 1409, 1409, 1409, 1409, 1409, 1409, 1409, 1409, 1409, 1409, 1410, 1411, 1412, 1413, 1413,
   1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413,
   1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1413, 1414, 1415,
   1416, 1417, 1418, 1419, 1420, 1421, 1422, 1423, 1424, 1425, 1426, 1427, 1428, 1429, 1431, 1431,
   1431, 1431, 1431, 1431, 1426, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1428, 1429, 1429,
   1429, 1431, 1431, 1431, 1431, 1431, 1431, 1431, 1431, 1431, 1431, 1431, 1431, 1431, 1432, 1433,
   1434, 1435, 1436, 1437, 1438, 1439, 1440, 1441, 1442, 1443, 1444, 1445, 1446, 1447, 1448, 1449,
   1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449,
   1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1450,
   1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1463, 1464, 1465, 1466,
   1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474, 1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482,
   1483, 1484, 1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498,
   1499, 1500, 1501, 1502, 1503, 1504, 1505, 1506, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514,
   1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522, 1523, 1525, 1525, 1525, 1525, 1525, 1525, 1520,
   1521, 1521, 1521, 1521, 1521, 1521, 1521, 1521, 1522, 1523, 1523, 1523, 1525, 1525, 1525, 1525,
   1525, 1525, 1525, 1525, 1525, 1525, 1525, 1525, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532,
   1533, 1534, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535,
   1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535, 1535,
   1535, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549,
   1551, 1551, 1551, 1551, 1551, 1551, 1546, 1547, 1547, 1547, 1547, 1547, 1547, 1547, 1547, 1548,
   1549, 1549, 1549, 1551, 1551, 1551, 1551, 1551, 1551, 1551, 1551, 1551, 1551, 1551, 1551, 1551,
   1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1563, 1563, 1563, 1563,
   1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563,
   1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1563, 1564, 1565, 1566, 1567, 1568,
   1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584,
   1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600,
   1601, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602,
   1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602, 1602,
   1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609,
   1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609, 1609,
   1609, 1609, 1609, 1609, 1609, 1609, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618,
   1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634,
   1635, 1637, 1637, 1637, 1637, 1637, 1637, 1632, 1633, 1633, 1633, 1633, 1633, 1633, 1633, 1633,
   1634, 1635, 1635, 1635, 1637, 1637, 1637, 1637, 1637, 1637, 1637, 1637, 1637, 1637, 1637, 1637,
   1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1647, 1647, 1647, 1647, 1647,
   1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647,
   1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1647, 1648, 1649, 1650, 1651, 1652, 1653,
   1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669,
   1670, 1671, 1673, 1673, 1673, 1673, 1673, 1673, 1668, 1669, 1669, 1669, 1669, 1669, 1669, 1669,
   1669, 1670, 1671, 1671, 1671, 1673, 1673, 1673, 1673, 1673, 1673, 1673, 1673, 1673, 1673, 1673,
   1673, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1685, 1685,
   1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685,
   1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1685, 1686, 1687, 1688,
   1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704,
   1705, 1706, 1707, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720,
   1721, 1722, 1723, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724,
   1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724, 1724,
   1724, 1724, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1731, 1731, 1731, 1731, 1731, 1731,
   1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731,
   1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738,
   1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1754, 1754,
   1754, 1754, 1754, 1754, 1749, 1750, 1750, 1750, 1750, 1750, 1750, 1750, 1750, 1751, 1752, 1752,
   1752, 1754, 1754, 1754, 1754, 1754, 1754, 1754, 1754, 1754, 1754, 1754, 1754, 1754, 1755, 1756,
   1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764,
   1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764, 1764,
   1764, 1764, 1764, 1764, 1764, 1764, 1764, 1765, 1766, 1767, 1768, 1769, 1770, 1771, 1772, 1773,
   1774, 1775, 1776, 1778, 1778, 1778, 1778, 1778, 1778, 1773, 1774, 1774, 1774, 1774, 1774, 1774,
   1774, 1774, 1775, 1776, 1776, 1776, 1778, 1778, 1778, 1778, 1778, 1778, 1778, 1778, 1778, 1778,
   1778, 1778, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1789, 1789,
   1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789,
   1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1789, 1790, 1791, 1792,
   1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808,
   1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824,
   1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840,
   1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1850, 1850, 1850, 1850, 1850, 1850, 1845, 1846,
   1846, 1846, 1846, 1846, 1846, 1846, 1846, 1847, 1848, 1848, 1848, 1850, 1850, 1850, 1850, 1850,
   1850, 1850, 1850, 1850, 1850, 1850, 1850, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858,
   1859, 1860, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861,
   1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861, 1861,
   1861, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873, 1874, 1875,
   1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891,
   1892, 1893, 1894, 1895, 1896, 1897, 1898, 1899, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900,
   1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900,
   1900, 1900, 1900, 1900, 1900, 1900, 1900, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1907,
   1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907,
   1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1908, 1909,
   1910, 1911, 1912, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1920, 1922, 1922, 1922, 1922, 1922,
   1922, 1917, 1918, 1918, 1918, 1918, 1918, 1918, 1918, 1918, 1919, 1920, 1920, 1920, 1922, 1922,
   1922, 1922, 1922, 1922, 1922, 1922, 1922, 1922, 1922, 1922, 1922, 1923, 1924, 1925, 1926, 1927,
   1928, 1929, 1930, 1931, 1932, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933,
   1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933, 1933,
   1933, 1933, 1933, 1933, 1933, 1934, 1935, 1936, 1937, 1938, 1939, 1940, 1941, 1942, 1943, 1944,
   1945, 1946, 1947, 1948, 1949, 1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960,
   1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1972, 1972, 1972, 1972,
   1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972,
   1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1972, 1973, 1974, 1975, 1976, 1977,
   1978, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979,
   1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979, 1979,
   1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994,
   1995, 1996, 1997, 1999, 1999, 1999, 1999, 1999, 1999, 1994, 1995, 1995, 1995, 1995, 1995, 1995,
   1995, 1995, 1996, 1997, 1997, 1997, 1999, 1999, 1999, 1999, 1999, 1999, 1999, 1999, 1999, 1999,
   1999, 1999, 1999, 2000, 2001, 2002, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003,
   2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003, 2003,
   2003, 2003, 2003, 2003, 2003, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013,
   2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024, 2025, 2026, 2027, 2028, 2029,
   2030, 2031, 2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045,
   2046, 2048, 2048, 2048, 2048, 2048, 2048, 2043, 2044, 2044, 2044, 2044, 2044, 2044, 2044, 2044,
   2045, 2046, 2046, 2046, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048, 2048,
   2048, 2049, 2050, 2051, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052,
   2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052, 2052,
   2052, 2052, 2052, 2052, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2061, 2061, 2061, 2061, 2061,
   2061, 2056, 2057, 2057, 2057, 2057, 2057, 2057, 2057, 2057, 2058, 2059, 2059, 2059, 2061, 2061,
   2061, 2061, 2061, 2061, 2061, 2061, 2061, 2061, 2061, 2061, 2061, 2062, 2063, 2064, 2065, 2065,
   2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065,
   2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2065, 2066, 2067,
   2068, 2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083,
   2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2095, 2095, 2095, 2095, 2095, 2095,
   2090, 2091, 2091, 2091, 2091, 2091, 2091, 2091, 2091, 2092, 2093, 2093, 2093, 2095, 2095, 2095,
   2095, 2095, 2095, 2095, 2095, 2095, 2095, 2095, 2095, 2095, 2096, 2097, 2098, 2099, 2100, 2101,
   2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101,
   2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2101, 2102,
   2103, 2104, 2105, 2106, 2107, 2108, 2109, 2110, 2112, 2112, 2112, 2112, 2112, 2112, 2107, 2108,
   2108, 2108, 2108, 2108, 2108, 2108, 2108, 2109, 2110, 2110, 2110, 2112, 2112, 2112, 2112, 2112,
   2112, 2112, 2112, 2112, 2112, 2112, 2112, 2112, 2113, 2114, 2115, 2116, 2117, 2118, 2118, 2118,
   2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118,
   2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2118, 2119, 2120, 2121,
   2122, 2123, 2124, 2125, 2126, 2127, 2128, 2129, 2131, 2131, 2131, 2131, 2131, 2131, 2126, 2127,
   2127, 2127, 2127, 2127, 2127, 2127, 2127, 2128, 2129, 2129, 2129, 2131, 2131, 2131, 2131, 2131,
   2131, 2131, 2131, 2131, 2131, 2131, 2131, 2131, 2132, 2133, 2134, 2134, 2134, 2134, 2134, 2134,
   2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134,
   2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2134, 2135, 2136]

#guard Fdg.phiOf (CallsFdg.test acquire release) (CallsFdg.test absAcquire absRelease) 0 == phiTable

/-- The projection: every word and local but the lock's private ones;
the pc map `phiTable`. -/
def rc : RMap :=
  { keepW := fun w => !(w == "waiters" || w == "state" || w == "onts" || w == "nwait" ||
                        w == "blk" || w == "lk_next" || w == "lk_owner")
    keepL := fun x => !(x == "st" || x == "b" || x == "tk" || x == "sv" || x == "st2" ||
                        x == "w" || x == "more" || x == "cnt" || x == "t" || x == "m" ||
                        x == "wo" || x == "_")
    φ := fun p => phiTable.getD p 2137 }

set_option maxRecDepth 100000 in
/-- `phiTable` as a trie (model/Trie.lean). Printed by `#eval
IO.println (Tr.ofList phiTable.toArray).src`; `rcT_ok` is the check
that it is the list. -/
def rcT : Tr Nat :=
  (.node (some 0) (.node (some 1) (.node (some 3) (.node (some 7) (.node (some 15) (.node (some
  19) (.node (some 33) (.node (some 66) (.node (some 133) (.node (some 249) (.node (some 474)
  (.node (some 975) (.node (some 1750) .nil .nil) .nil) (.node (some 1355) (.node (some 2118) .nil
  .nil) .nil)) (.node (some 690) (.node (some 1154) (.node (some 1972) .nil .nil) .nil) (.node
  (some 1547) .nil .nil))) (.node (some 351) (.node (some 576) (.node (some 1060) (.node (some
  1861) .nil .nil) .nil) (.node (some 1427) .nil .nil)) (.node (some 842) (.node (some 1248)
  (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node (some 190) (.node
  (some 299) (.node (some 509) (.node (some 1022) (.node (some 1789) .nil .nil) .nil) (.node (some
  1394) .nil .nil)) (.node (some 744) (.node (some 1204) (.node (some 2003) .nil .nil) .nil)
  (.node (some 1602) .nil .nil))) (.node (some 407) (.node (some 611) (.node (some 1114) (.node
  (some 1907) .nil .nil) .nil) (.node (some 1494) .nil .nil)) (.node (some 908) (.node (some 1294)
  (.node (some 2093) .nil .nil) .nil) (.node (some 1700) .nil .nil))))) (.node (some 90) (.node
  (some 147) (.node (some 270) (.node (some 484) (.node (some 1000) (.node (some 1769) .nil .nil)
  .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some
  1183) (.node (some 1979) .nil .nil) .nil) (.node (some 1564) .nil .nil))) (.node (some 385)
  (.node (some 594) (.node (some 1088) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil
  .nil)) (.node (some 878) (.node (some 1286) (.node (some 2065) .nil .nil) .nil) (.node (some
  1673) .nil .nil)))) (.node (some 204) (.node (some 337) (.node (some 543) (.node (some 1044)
  (.node (some 1836) .nil .nil) .nil) (.node (some 1407) .nil .nil)) (.node (some 808) (.node
  (some 1219) (.node (some 2041) .nil .nil) .nil) (.node (some 1630) .nil .nil))) (.node (some
  438) (.node (some 675) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1528)
  .nil .nil)) (.node (some 942) (.node (some 1322) (.node (some 2112) .nil .nil) .nil) (.node
  (some 1731) .nil .nil)))))) (.node (some 34) (.node (some 80) (.node (some 137) (.node (some
  261) (.node (some 476) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1361)
  (.node (some 2131) .nil .nil) .nil)) (.node (some 710) (.node (some 1180) (.node (some 1973)
  .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 372) (.node (some 586) (.node
  (some 1079) (.node (some 1871) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 874)
  (.node (some 1254) (.node (some 2059) .nil .nil) .nil) (.node (some 1665) .nil .nil)))) (.node
  (some 202) (.node (some 305) (.node (some 539) (.node (some 1032) (.node (some 1804) .nil .nil)
  .nil) (.node (some 1400) .nil .nil)) (.node (some 776) (.node (some 1218) (.node (some 2009)
  .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some 425) (.node (some 643) (.node
  (some 1135) (.node (some 1920) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 940)
  (.node (some 1307) (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node
  (some 101) (.node (some 168) (.node (some 285) (.node (some 495) (.node (some 1009) (.node (some
  1778) .nil .nil) .nil) (.node (some 1389) .nil .nil)) (.node (some 736) (.node (some 1190)
  (.node (some 1995) .nil .nil) .nil) (.node (some 1596) .nil .nil))) (.node (some 397) (.node
  (some 605) (.node (some 1097) (.node (some 1904) .nil .nil) .nil) (.node (some 1462) .nil .nil))
  (.node (some 893) (.node (some 1287) (.node (some 2079) .nil .nil) .nil) (.node (some 1685) .nil
  .nil)))) (.node (some 235) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some
  1850) .nil .nil) .nil) (.node (some 1413) .nil .nil)) (.node (some 811) (.node (some 1234)
  (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 442) (.node
  (some 678) (.node (some 1148) (.node (some 1940) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 954) (.node (some 1323) (.node (some 2116) .nil .nil) .nil) (.node (some 1734) .nil
  .nil))))))) (.node (some 23) (.node (some 33) (.node (some 80) (.node (some 133) (.node (some
  253) (.node (some 476) (.node (some 991) (.node (some 1754) .nil .nil) .nil) (.node (some 1361)
  (.node (some 2131) .nil .nil) .nil)) (.node (some 694) (.node (some 1165) (.node (some 1972)
  .nil .nil) .nil) (.node (some 1551) .nil .nil))) (.node (some 356) (.node (some 586) (.node
  (some 1063) (.node (some 1861) .nil .nil) .nil) (.node (some 1427) .nil .nil)) (.node (some 858)
  (.node (some 1248) (.node (some 2061) .nil .nil) .nil) (.node (some 1649) .nil .nil)))) (.node
  (some 194) (.node (some 299) (.node (some 525) (.node (some 1027) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1400) .nil .nil)) (.node (some 760) (.node (some 1208) (.node (some 2003)
  .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some 423) (.node (some 627) (.node
  (some 1130) (.node (some 1922) .nil .nil) .nil) (.node (some 1510) .nil .nil)) (.node (some 924)
  (.node (some 1304) (.node (some 2097) .nil .nil) .nil) (.node (some 1716) .nil .nil))))) (.node
  (some 90) (.node (some 152) (.node (some 286) (.node (some 492) (.node (some 1000) (.node (some
  1774) .nil .nil) .nil) (.node (some 1373) (.node (some 2136) .nil .nil) .nil)) (.node (some 729)
  (.node (some 1190) (.node (some 1990) .nil .nil) .nil) (.node (some 1580) .nil .nil))) (.node
  (some 390) (.node (some 594) (.node (some 1097) (.node (some 1900) .nil .nil) .nil) (.node (some
  1449) .nil .nil)) (.node (some 891) (.node (some 1287) (.node (some 2065) .nil .nil) .nil)
  (.node (some 1683) .nil .nil)))) (.node (some 219) (.node (some 337) (.node (some 548) (.node
  (some 1046) (.node (some 1850) .nil .nil) .nil) (.node (some 1410) .nil .nil)) (.node (some 807)
  (.node (some 1235) (.node (some 2044) .nil .nil) .nil) (.node (some 1633) .nil .nil))) (.node
  (some 438) (.node (some 674) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some
  1535) .nil .nil)) (.node (some 954) (.node (some 1322) (.node (some 2112) .nil .nil) .nil)
  (.node (some 1731) .nil .nil)))))) (.node (some 50) (.node (some 84) (.node (some 147) (.node
  (some 261) (.node (some 484) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some
  1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 726) (.node (some 1178) (.node (some
  1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 387) (.node (some 593)
  (.node (some 1084) (.node (some 1887) .nil .nil) .nil) (.node (some 1445) .nil .nil)) (.node
  (some 878) (.node (some 1270) (.node (some 2062) .nil .nil) .nil) (.node (some 1669) .nil
  .nil)))) (.node (some 204) (.node (some 321) (.node (some 539) (.node (some 1032) (.node (some
  1820) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 792) (.node (some 1219)
  (.node (some 2025) .nil .nil) .nil) (.node (some 1614) .nil .nil))) (.node (some 429) (.node
  (some 659) (.node (some 1135) (.node (some 1923) .nil .nil) .nil) (.node (some 1523) .nil .nil))
  (.node (some 939) (.node (some 1311) (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil
  .nil))))) (.node (some 117) (.node (some 184) (.node (some 289) (.node (some 495) (.node (some
  1022) (.node (some 1787) .nil .nil) .nil) (.node (some 1390) .nil .nil)) (.node (some 736)
  (.node (some 1200) (.node (some 1999) .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node
  (some 397) (.node (some 605) (.node (some 1098) (.node (some 1907) .nil .nil) .nil) (.node (some
  1478) .nil .nil)) (.node (some 893) (.node (some 1294) (.node (some 2095) .nil .nil) .nil)
  (.node (some 1685) .nil .nil)))) (.node (some 251) (.node (some 351) (.node (some 560) (.node
  (some 1060) (.node (some 1854) .nil .nil) .nil) (.node (some 1413) .nil .nil)) (.node (some 826)
  (.node (some 1237) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node
  (some 458) (.node (some 690) (.node (some 1154) (.node (some 1956) .nil .nil) .nil) (.node (some
  1545) .nil .nil)) (.node (some 959) (.node (some 1339) (.node (some 2118) .nil .nil) .nil)
  (.node (some 1750) .nil .nil)))))))) (.node (some 23) (.node (some 21) (.node (some 33) (.node
  (some 74) (.node (some 137) (.node (some 251) (.node (some 476) (.node (some 983) (.node (some
  1754) .nil .nil) .nil) (.node (some 1361) (.node (some 2125) .nil .nil) .nil)) (.node (some 690)
  (.node (some 1157) (.node (some 1972) .nil .nil) .nil) (.node (some 1551) .nil .nil))) (.node
  (some 351) (.node (some 584) (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some
  1431) .nil .nil)) (.node (some 850) (.node (some 1248) (.node (some 2052) .nil .nil) .nil)
  (.node (some 1647) .nil .nil)))) (.node (some 191) (.node (some 299) (.node (some 517) (.node
  (some 1022) (.node (some 1789) .nil .nil) .nil) (.node (some 1399) .nil .nil)) (.node (some 752)
  (.node (some 1206) (.node (some 2003) .nil .nil) .nil) (.node (some 1605) .nil .nil))) (.node
  (some 415) (.node (some 619) (.node (some 1122) (.node (some 1913) .nil .nil) .nil) (.node (some
  1502) .nil .nil)) (.node (some 916) (.node (some 1296) (.node (some 2095) .nil .nil) .nil)
  (.node (some 1708) .nil .nil))))) (.node (some 90) (.node (some 147) (.node (some 278) (.node
  (some 484) (.node (some 1000) (.node (some 1778) .nil .nil) .nil) (.node (some 1368) (.node
  (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1190) (.node (some 1982) .nil .nil)
  .nil) (.node (some 1572) .nil .nil))) (.node (some 387) (.node (some 594) (.node (some 1089)
  (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 883) (.node
  (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1675) .nil .nil)))) (.node (some
  211) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some 1844) .nil .nil) .nil)
  (.node (some 1409) .nil .nil)) (.node (some 806) (.node (some 1227) (.node (some 2048) .nil
  .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 438) (.node (some 673) (.node (some
  1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 950)
  (.node (some 1322) (.node (some 2108) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node
  (some 42) (.node (some 80) (.node (some 143) (.node (some 261) (.node (some 483) (.node (some
  993) (.node (some 1764) .nil .nil) .nil) (.node (some 1364) (.node (some 2131) .nil .nil) .nil))
  (.node (some 718) (.node (some 1176) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil
  .nil))) (.node (some 380) (.node (some 586) (.node (some 1088) (.node (some 1879) .nil .nil)
  .nil) (.node (some 1437) .nil .nil)) (.node (some 878) (.node (some 1262) (.node (some 2061)
  .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 204) (.node (some 313) (.node
  (some 535) (.node (some 1032) (.node (some 1812) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 784) (.node (some 1219) (.node (some 2017) .nil .nil) .nil) (.node (some 1609) .nil
  .nil))) (.node (some 429) (.node (some 651) (.node (some 1135) (.node (some 1922) .nil .nil)
  .nil) (.node (some 1521) .nil .nil)) (.node (some 938) (.node (some 1309) (.node (some 2101)
  .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 109) (.node (some 176) (.node
  (some 289) (.node (some 495) (.node (some 1017) (.node (some 1779) .nil .nil) .nil) (.node (some
  1394) .nil .nil)) (.node (some 736) (.node (some 1192) (.node (some 1997) .nil .nil) .nil)
  (.node (some 1602) .nil .nil))) (.node (some 397) (.node (some 605) (.node (some 1097) (.node
  (some 1907) .nil .nil) .nil) (.node (some 1470) .nil .nil)) (.node (some 893) (.node (some 1294)
  (.node (some 2087) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 243) (.node
  (some 347) (.node (some 552) (.node (some 1054) (.node (some 1850) .nil .nil) .nil) (.node (some
  1413) .nil .nil)) (.node (some 818) (.node (some 1237) (.node (some 2051) .nil .nil) .nil)
  (.node (some 1640) .nil .nil))) (.node (some 450) (.node (some 685) (.node (some 1154) (.node
  (some 1948) .nil .nil) .nil) (.node (some 1537) .nil .nil)) (.node (some 954) (.node (some 1331)
  (.node (some 2118) .nil .nil) .nil) (.node (some 1742) .nil .nil))))))) (.node (some 25) (.node
  (some 33) (.node (some 76) (.node (some 137) (.node (some 261) (.node (some 476) (.node (some
  993) (.node (some 1760) .nil .nil) .nil) (.node (some 1361) (.node (some 2127) .nil .nil) .nil))
  (.node (some 702) (.node (some 1173) (.node (some 1972) .nil .nil) .nil) (.node (some 1555) .nil
  .nil))) (.node (some 364) (.node (some 586) (.node (some 1071) (.node (some 1863) .nil .nil)
  .nil) (.node (some 1431) .nil .nil)) (.node (some 866) (.node (some 1248) (.node (some 2057)
  .nil .nil) .nil) (.node (some 1657) .nil .nil)))) (.node (some 194) (.node (some 299) (.node
  (some 533) (.node (some 1032) (.node (some 1796) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 768) (.node (some 1210) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil
  .nil))) (.node (some 429) (.node (some 635) (.node (some 1135) (.node (some 1918) .nil .nil)
  .nil) (.node (some 1518) .nil .nil)) (.node (some 932) (.node (some 1311) (.node (some 2101)
  .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 93) (.node (some 160) (.node
  (some 284) (.node (some 495) (.node (some 1001) (.node (some 1776) .nil .nil) .nil) (.node (some
  1381) .nil .nil)) (.node (some 735) (.node (some 1190) (.node (some 1999) .nil .nil) .nil)
  (.node (some 1588) .nil .nil))) (.node (some 397) (.node (some 602) (.node (some 1097) (.node
  (some 1900) .nil .nil) .nil) (.node (some 1454) .nil .nil)) (.node (some 893) (.node (some 1287)
  (.node (some 2071) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 227) (.node
  (some 341) (.node (some 548) (.node (some 1050) (.node (some 1846) .nil .nil) .nil) (.node (some
  1413) .nil .nil)) (.node (some 811) (.node (some 1233) (.node (some 2046) .nil .nil) .nil)
  (.node (some 1635) .nil .nil))) (.node (some 438) (.node (some 678) (.node (some 1143) (.node
  (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1322)
  (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 58) (.node
  (some 90) (.node (some 147) (.node (some 262) (.node (some 484) (.node (some 1000) (.node (some
  1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729)
  (.node (some 1180) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node
  (some 383) (.node (some 594) (.node (some 1086) (.node (some 1895) .nil .nil) .nil) (.node (some
  1449) .nil .nil)) (.node (some 878) (.node (some 1278) (.node (some 2065) .nil .nil) .nil)
  (.node (some 1671) .nil .nil)))) (.node (some 204) (.node (some 329) (.node (some 539) (.node
  (some 1036) (.node (some 1828) .nil .nil) .nil) (.node (some 1405) .nil .nil)) (.node (some 800)
  (.node (some 1219) (.node (some 2033) .nil .nil) .nil) (.node (some 1622) .nil .nil))) (.node
  (some 433) (.node (some 667) (.node (some 1139) (.node (some 1931) .nil .nil) .nil) (.node (some
  1525) .nil .nil)) (.node (some 942) (.node (some 1314) (.node (some 2106) .nil .nil) .nil)
  (.node (some 1725) .nil .nil))))) (.node (some 125) (.node (some 192) (.node (some 296) (.node
  (some 501) (.node (some 1018) (.node (some 1789) .nil .nil) .nil) (.node (some 1394) .nil .nil))
  (.node (some 736) (.node (some 1208) (.node (some 2000) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 399) (.node (some 605) (.node (some 1106) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1486) .nil .nil)) (.node (some 900) (.node (some 1294) (.node (some 2091)
  .nil .nil) .nil) (.node (some 1692) .nil .nil)))) (.node (some 247) (.node (some 351) (.node
  (some 568) (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some 1419) .nil .nil))
  (.node (some 834) (.node (some 1245) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil
  .nil))) (.node (some 466) (.node (some 690) (.node (some 1154) (.node (some 1964) .nil .nil)
  .nil) (.node (some 1551) .nil .nil)) (.node (some 967) (.node (some 1347) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1754) .nil .nil))))))))) (.node (some 11) (.node (some 19) (.node
  (some 19) (.node (some 33) (.node (some 70) (.node (some 137) (.node (some 251) (.node (some
  476) (.node (some 979) (.node (some 1752) .nil .nil) .nil) (.node (some 1359) (.node (some 2121)
  .nil .nil) .nil)) (.node (some 690) (.node (some 1154) (.node (some 1972) .nil .nil) .nil)
  (.node (some 1548) .nil .nil))) (.node (some 351) (.node (some 580) (.node (some 1060) (.node
  (some 1861) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 846) (.node (some 1248)
  (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node (some 190) (.node
  (some 299) (.node (some 513) (.node (some 1022) (.node (some 1789) .nil .nil) .nil) (.node (some
  1395) .nil .nil)) (.node (some 748) (.node (some 1204) (.node (some 2003) .nil .nil) .nil)
  (.node (some 1602) .nil .nil))) (.node (some 411) (.node (some 615) (.node (some 1118) (.node
  (some 1909) .nil .nil) .nil) (.node (some 1498) .nil .nil)) (.node (some 912) (.node (some 1294)
  (.node (some 2095) .nil .nil) .nil) (.node (some 1704) .nil .nil))))) (.node (some 90) (.node
  (some 147) (.node (some 274) (.node (some 484) (.node (some 1000) (.node (some 1773) .nil .nil)
  .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some
  1187) (.node (some 1979) .nil .nil) .nil) (.node (some 1568) .nil .nil))) (.node (some 387)
  (.node (some 594) (.node (some 1088) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil
  .nil)) (.node (some 879) (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some
  1673) .nil .nil)))) (.node (some 207) (.node (some 341) (.node (some 547) (.node (some 1048)
  (.node (some 1840) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 811) (.node
  (some 1223) (.node (some 2045) .nil .nil) .nil) (.node (some 1634) .nil .nil))) (.node (some
  438) (.node (some 678) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1532)
  .nil .nil)) (.node (some 946) (.node (some 1322) (.node (some 2108) .nil .nil) .nil) (.node
  (some 1731) .nil .nil)))))) (.node (some 38) (.node (some 80) (.node (some 139) (.node (some
  261) (.node (some 479) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1361)
  (.node (some 2131) .nil .nil) .nil)) (.node (some 714) (.node (some 1175) (.node (some 1977)
  .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 376) (.node (some 586) (.node
  (some 1083) (.node (some 1875) .nil .nil) .nil) (.node (some 1433) .nil .nil)) (.node (some 878)
  (.node (some 1258) (.node (some 2061) .nil .nil) .nil) (.node (some 1669) .nil .nil)))) (.node
  (some 204) (.node (some 309) (.node (some 535) (.node (some 1032) (.node (some 1808) .nil .nil)
  .nil) (.node (some 1400) .nil .nil)) (.node (some 780) (.node (some 1219) (.node (some 2013)
  .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some 426) (.node (some 647) (.node
  (some 1135) (.node (some 1922) .nil .nil) .nil) (.node (some 1520) .nil .nil)) (.node (some 942)
  (.node (some 1307) (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node
  (some 105) (.node (some 172) (.node (some 287) (.node (some 495) (.node (some 1013) (.node (some
  1778) .nil .nil) .nil) (.node (some 1394) .nil .nil)) (.node (some 736) (.node (some 1190)
  (.node (some 1995) .nil .nil) .nil) (.node (some 1600) .nil .nil))) (.node (some 397) (.node
  (some 605) (.node (some 1097) (.node (some 1907) .nil .nil) .nil) (.node (some 1466) .nil .nil))
  (.node (some 893) (.node (some 1291) (.node (some 2083) .nil .nil) .nil) (.node (some 1685) .nil
  .nil)))) (.node (some 239) (.node (some 343) (.node (some 548) (.node (some 1050) (.node (some
  1850) .nil .nil) .nil) (.node (some 1413) .nil .nil)) (.node (some 814) (.node (some 1237)
  (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 446) (.node
  (some 681) (.node (some 1152) (.node (some 1944) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 954) (.node (some 1327) (.node (some 2118) .nil .nil) .nil) (.node (some 1738) .nil
  .nil))))))) (.node (some 23) (.node (some 33) (.node (some 76) (.node (some 135) (.node (some
  257) (.node (some 476) (.node (some 993) (.node (some 1756) .nil .nil) .nil) (.node (some 1361)
  (.node (some 2127) .nil .nil) .nil)) (.node (some 698) (.node (some 1169) (.node (some 1972)
  .nil .nil) .nil) (.node (some 1551) .nil .nil))) (.node (some 360) (.node (some 586) (.node
  (some 1067) (.node (some 1861) .nil .nil) .nil) (.node (some 1429) .nil .nil)) (.node (some 862)
  (.node (some 1248) (.node (some 2061) .nil .nil) .nil) (.node (some 1653) .nil .nil)))) (.node
  (some 194) (.node (some 299) (.node (some 529) (.node (some 1031) (.node (some 1792) .nil .nil)
  .nil) (.node (some 1400) .nil .nil)) (.node (some 764) (.node (some 1208) (.node (some 2003)
  .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some 427) (.node (some 631) (.node
  (some 1134) (.node (some 1922) .nil .nil) .nil) (.node (some 1514) .nil .nil)) (.node (some 928)
  (.node (some 1308) (.node (some 2101) .nil .nil) .nil) (.node (some 1720) .nil .nil))))) (.node
  (some 90) (.node (some 156) (.node (some 289) (.node (some 495) (.node (some 1000) (.node (some
  1774) .nil .nil) .nil) (.node (some 1377) .nil .nil)) (.node (some 731) (.node (some 1190)
  (.node (some 1994) .nil .nil) .nil) (.node (some 1584) .nil .nil))) (.node (some 394) (.node
  (some 598) (.node (some 1097) (.node (some 1900) .nil .nil) .nil) (.node (some 1450) .nil .nil))
  (.node (some 893) (.node (some 1287) (.node (some 2067) .nil .nil) .nil) (.node (some 1685) .nil
  .nil)))) (.node (some 223) (.node (some 339) (.node (some 548) (.node (some 1047) (.node (some
  1846) .nil .nil) .nil) (.node (some 1413) .nil .nil)) (.node (some 809) (.node (some 1237)
  (.node (some 2044) .nil .nil) .nil) (.node (some 1633) .nil .nil))) (.node (some 438) (.node
  (some 676) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 954) (.node (some 1322) (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil
  .nil)))))) (.node (some 54) (.node (some 88) (.node (some 147) (.node (some 261) (.node (some
  484) (.node (some 996) (.node (some 1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2134)
  .nil .nil) .nil)) (.node (some 729) (.node (some 1180) (.node (some 1979) .nil .nil) .nil)
  (.node (some 1563) .nil .nil))) (.node (some 382) (.node (some 594) (.node (some 1084) (.node
  (some 1891) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 878) (.node (some 1274)
  (.node (some 2065) .nil .nil) .nil) (.node (some 1669) .nil .nil)))) (.node (some 204) (.node
  (some 325) (.node (some 539) (.node (some 1032) (.node (some 1824) .nil .nil) .nil) (.node (some
  1409) .nil .nil)) (.node (some 796) (.node (some 1219) (.node (some 2029) .nil .nil) .nil)
  (.node (some 1618) .nil .nil))) (.node (some 429) (.node (some 663) (.node (some 1135) (.node
  (some 1927) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 942) (.node (some 1311)
  (.node (some 2102) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 121) (.node
  (some 188) (.node (some 292) (.node (some 497) (.node (some 1018) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1392) .nil .nil)) (.node (some 736) (.node (some 1204) (.node (some 1999)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1102) (.node (some 1907) .nil .nil) .nil) (.node (some 1482) .nil .nil)) (.node (some 896)
  (.node (some 1294) (.node (some 2095) .nil .nil) .nil) (.node (some 1688) .nil .nil)))) (.node
  (some 251) (.node (some 351) (.node (some 564) (.node (some 1060) (.node (some 1858) .nil .nil)
  .nil) (.node (some 1415) .nil .nil)) (.node (some 830) (.node (some 1241) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node (some 462) (.node (some 690) (.node
  (some 1154) (.node (some 1960) .nil .nil) .nil) (.node (some 1549) .nil .nil)) (.node (some 963)
  (.node (some 1343) (.node (some 2118) .nil .nil) .nil) (.node (some 1754) .nil .nil))))))))
  (.node (some 23) (.node (some 23) (.node (some 33) (.node (some 78) (.node (some 133) (.node
  (some 251) (.node (some 476) (.node (some 987) (.node (some 1754) .nil .nil) .nil) (.node (some
  1361) (.node (some 2129) .nil .nil) .nil)) (.node (some 690) (.node (some 1161) (.node (some
  1972) .nil .nil) .nil) (.node (some 1551) .nil .nil))) (.node (some 352) (.node (some 586)
  (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some 1427) .nil .nil)) (.node
  (some 854) (.node (some 1248) (.node (some 2056) .nil .nil) .nil) (.node (some 1647) .nil
  .nil)))) (.node (some 194) (.node (some 299) (.node (some 521) (.node (some 1023) (.node (some
  1789) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 756) (.node (some 1208)
  (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some 419) (.node
  (some 623) (.node (some 1126) (.node (some 1917) .nil .nil) .nil) (.node (some 1506) .nil .nil))
  (.node (some 920) (.node (some 1300) (.node (some 2095) .nil .nil) .nil) (.node (some 1712) .nil
  .nil))))) (.node (some 90) (.node (some 148) (.node (some 282) (.node (some 488) (.node (some
  1000) (.node (some 1778) .nil .nil) .nil) (.node (some 1369) (.node (some 2134) .nil .nil)
  .nil)) (.node (some 729) (.node (some 1190) (.node (some 1986) .nil .nil) .nil) (.node (some
  1576) .nil .nil))) (.node (some 387) (.node (some 594) (.node (some 1093) (.node (some 1900)
  .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 887) (.node (some 1287) (.node
  (some 2065) .nil .nil) .nil) (.node (some 1679) .nil .nil)))) (.node (some 215) (.node (some
  337) (.node (some 548) (.node (some 1046) (.node (some 1848) .nil .nil) .nil) (.node (some 1409)
  .nil .nil)) (.node (some 807) (.node (some 1231) (.node (some 2043) .nil .nil) .nil) (.node
  (some 1632) .nil .nil))) (.node (some 438) (.node (some 674) (.node (some 1143) (.node (some
  1933) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1322)
  (.node (some 2109) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 46) (.node
  (some 80) (.node (some 147) (.node (some 261) (.node (some 484) (.node (some 993) (.node (some
  1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2131) .nil .nil) .nil)) (.node (some 722)
  (.node (some 1176) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node
  (some 384) (.node (some 589) (.node (some 1088) (.node (some 1883) .nil .nil) .nil) (.node (some
  1441) .nil .nil)) (.node (some 878) (.node (some 1266) (.node (some 2061) .nil .nil) .nil)
  (.node (some 1673) .nil .nil)))) (.node (some 204) (.node (some 317) (.node (some 536) (.node
  (some 1032) (.node (some 1816) .nil .nil) .nil) (.node (some 1404) .nil .nil)) (.node (some 788)
  (.node (some 1219) (.node (some 2021) .nil .nil) .nil) (.node (some 1610) .nil .nil))) (.node
  (some 429) (.node (some 655) (.node (some 1135) (.node (some 1922) .nil .nil) .nil) (.node (some
  1521) .nil .nil)) (.node (some 938) (.node (some 1311) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1724) .nil .nil))))) (.node (some 113) (.node (some 180) (.node (some 289) (.node
  (some 495) (.node (some 1022) (.node (some 1783) .nil .nil) .nil) (.node (some 1390) .nil .nil))
  (.node (some 736) (.node (some 1196) (.node (some 1999) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1097) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1474) .nil .nil)) (.node (some 893) (.node (some 1294) (.node (some 2091)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 247) (.node (some 351) (.node
  (some 556) (.node (some 1058) (.node (some 1850) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 822) (.node (some 1237) (.node (some 2052) .nil .nil) .nil) (.node (some 1644) .nil
  .nil))) (.node (some 454) (.node (some 689) (.node (some 1154) (.node (some 1952) .nil .nil)
  .nil) (.node (some 1541) .nil .nil)) (.node (some 955) (.node (some 1335) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1746) .nil .nil))))))) (.node (some 29) (.node (some 33) (.node
  (some 77) (.node (some 137) (.node (some 261) (.node (some 476) (.node (some 993) (.node (some
  1764) .nil .nil) .nil) (.node (some 1361) (.node (some 2128) .nil .nil) .nil)) (.node (some 706)
  (.node (some 1177) (.node (some 1972) .nil .nil) .nil) (.node (some 1559) .nil .nil))) (.node
  (some 368) (.node (some 586) (.node (some 1075) (.node (some 1867) .nil .nil) .nil) (.node (some
  1431) .nil .nil)) (.node (some 870) (.node (some 1250) (.node (some 2057) .nil .nil) .nil)
  (.node (some 1661) .nil .nil)))) (.node (some 198) (.node (some 301) (.node (some 537) (.node
  (some 1032) (.node (some 1800) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 772)
  (.node (some 1214) (.node (some 2005) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node
  (some 425) (.node (some 639) (.node (some 1135) (.node (some 1918) .nil .nil) .nil) (.node (some
  1522) .nil .nil)) (.node (some 936) (.node (some 1306) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1724) .nil .nil))))) (.node (some 97) (.node (some 164) (.node (some 285) (.node
  (some 495) (.node (some 1005) (.node (some 1778) .nil .nil) .nil) (.node (some 1385) .nil .nil))
  (.node (some 736) (.node (some 1190) (.node (some 1999) .nil .nil) .nil) (.node (some 1592) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1097) (.node (some 1900) .nil .nil)
  .nil) (.node (some 1458) .nil .nil)) (.node (some 893) (.node (some 1287) (.node (some 2075)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 231) (.node (some 341) (.node
  (some 548) (.node (some 1050) (.node (some 1847) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 811) (.node (some 1233) (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil
  .nil))) (.node (some 438) (.node (some 678) (.node (some 1144) (.node (some 1936) .nil .nil)
  .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1322) (.node (some 2112)
  .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 62) (.node (some 90) (.node
  (some 147) (.node (some 266) (.node (some 484) (.node (some 1000) (.node (some 1765) .nil .nil)
  .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some
  1180) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 383)
  (.node (some 594) (.node (some 1088) (.node (some 1899) .nil .nil) .nil) (.node (some 1449) .nil
  .nil)) (.node (some 878) (.node (some 1282) (.node (some 2065) .nil .nil) .nil) (.node (some
  1673) .nil .nil)))) (.node (some 204) (.node (some 333) (.node (some 539) (.node (some 1040)
  (.node (some 1832) .nil .nil) .nil) (.node (some 1405) .nil .nil)) (.node (some 804) (.node
  (some 1219) (.node (some 2037) .nil .nil) .nil) (.node (some 1626) .nil .nil))) (.node (some
  437) (.node (some 671) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1525)
  .nil .nil)) (.node (some 942) (.node (some 1318) (.node (some 2110) .nil .nil) .nil) (.node
  (some 1729) .nil .nil))))) (.node (some 129) (.node (some 194) (.node (some 299) (.node (some
  505) (.node (some 1020) (.node (some 1789) .nil .nil) .nil) (.node (some 1394) .nil .nil))
  (.node (some 740) (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 403) (.node (some 607) (.node (some 1110) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1490) .nil .nil)) (.node (some 904) (.node (some 1294) (.node (some 2091)
  .nil .nil) .nil) (.node (some 1696) .nil .nil)))) (.node (some 247) (.node (some 351) (.node
  (some 572) (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some 1423) .nil .nil))
  (.node (some 838) (.node (some 1248) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil
  .nil))) (.node (some 470) (.node (some 690) (.node (some 1154) (.node (some 1968) .nil .nil)
  .nil) (.node (some 1547) .nil .nil)) (.node (some 971) (.node (some 1351) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1750) .nil .nil)))))))))) (.node (some 5) (.node (some 9) (.node
  (some 17) (.node (some 19) (.node (some 33) (.node (some 68) (.node (some 135) (.node (some 251)
  (.node (some 476) (.node (some 977) (.node (some 1751) .nil .nil) .nil) (.node (some 1357)
  (.node (some 2119) .nil .nil) .nil)) (.node (some 690) (.node (some 1154) (.node (some 1972)
  .nil .nil) .nil) (.node (some 1547) .nil .nil))) (.node (some 351) (.node (some 578) (.node
  (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some 1429) .nil .nil)) (.node (some 844)
  (.node (some 1248) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node
  (some 190) (.node (some 299) (.node (some 511) (.node (some 1022) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1394) .nil .nil)) (.node (some 746) (.node (some 1204) (.node (some 2003)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 409) (.node (some 613) (.node
  (some 1116) (.node (some 1907) .nil .nil) .nil) (.node (some 1496) .nil .nil)) (.node (some 910)
  (.node (some 1294) (.node (some 2095) .nil .nil) .nil) (.node (some 1702) .nil .nil))))) (.node
  (some 90) (.node (some 147) (.node (some 272) (.node (some 484) (.node (some 1000) (.node (some
  1771) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729)
  (.node (some 1185) (.node (some 1979) .nil .nil) .nil) (.node (some 1566) .nil .nil))) (.node
  (some 387) (.node (some 594) (.node (some 1088) (.node (some 1900) .nil .nil) .nil) (.node (some
  1449) .nil .nil)) (.node (some 878) (.node (some 1287) (.node (some 2065) .nil .nil) .nil)
  (.node (some 1673) .nil .nil)))) (.node (some 205) (.node (some 339) (.node (some 545) (.node
  (some 1046) (.node (some 1838) .nil .nil) .nil) (.node (some 1407) .nil .nil)) (.node (some 811)
  (.node (some 1221) (.node (some 2043) .nil .nil) .nil) (.node (some 1632) .nil .nil))) (.node
  (some 438) (.node (some 678) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some
  1530) .nil .nil)) (.node (some 944) (.node (some 1322) (.node (some 2112) .nil .nil) .nil)
  (.node (some 1731) .nil .nil)))))) (.node (some 36) (.node (some 80) (.node (some 137) (.node
  (some 261) (.node (some 477) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some
  1361) (.node (some 2131) .nil .nil) .nil)) (.node (some 712) (.node (some 1180) (.node (some
  1975) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 374) (.node (some 586)
  (.node (some 1081) (.node (some 1873) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node
  (some 876) (.node (some 1256) (.node (some 2059) .nil .nil) .nil) (.node (some 1667) .nil
  .nil)))) (.node (some 204) (.node (some 307) (.node (some 539) (.node (some 1032) (.node (some
  1806) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 778) (.node (some 1219)
  (.node (some 2011) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some 425) (.node
  (some 645) (.node (some 1135) (.node (some 1920) .nil .nil) .nil) (.node (some 1525) .nil .nil))
  (.node (some 942) (.node (some 1307) (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil
  .nil))))) (.node (some 103) (.node (some 170) (.node (some 287) (.node (some 495) (.node (some
  1011) (.node (some 1778) .nil .nil) .nil) (.node (some 1391) .nil .nil)) (.node (some 736)
  (.node (some 1190) (.node (some 1995) .nil .nil) .nil) (.node (some 1598) .nil .nil))) (.node
  (some 397) (.node (some 605) (.node (some 1097) (.node (some 1906) .nil .nil) .nil) (.node (some
  1464) .nil .nil)) (.node (some 893) (.node (some 1289) (.node (some 2081) .nil .nil) .nil)
  (.node (some 1685) .nil .nil)))) (.node (some 237) (.node (some 341) (.node (some 548) (.node
  (some 1050) (.node (some 1850) .nil .nil) .nil) (.node (some 1413) .nil .nil)) (.node (some 812)
  (.node (some 1235) (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node
  (some 444) (.node (some 679) (.node (some 1150) (.node (some 1942) .nil .nil) .nil) (.node (some
  1535) .nil .nil)) (.node (some 954) (.node (some 1325) (.node (some 2118) .nil .nil) .nil)
  (.node (some 1736) .nil .nil))))))) (.node (some 23) (.node (some 33) (.node (some 80) (.node
  (some 134) (.node (some 255) (.node (some 476) (.node (some 993) (.node (some 1754) .nil .nil)
  .nil) (.node (some 1361) (.node (some 2131) .nil .nil) .nil)) (.node (some 696) (.node (some
  1167) (.node (some 1972) .nil .nil) .nil) (.node (some 1551) .nil .nil))) (.node (some 358)
  (.node (some 586) (.node (some 1065) (.node (some 1861) .nil .nil) .nil) (.node (some 1428) .nil
  .nil)) (.node (some 860) (.node (some 1248) (.node (some 2061) .nil .nil) .nil) (.node (some
  1651) .nil .nil)))) (.node (some 194) (.node (some 299) (.node (some 527) (.node (some 1029)
  (.node (some 1790) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 762) (.node
  (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some
  425) (.node (some 629) (.node (some 1132) (.node (some 1922) .nil .nil) .nil) (.node (some 1512)
  .nil .nil)) (.node (some 926) (.node (some 1306) (.node (some 2099) .nil .nil) .nil) (.node
  (some 1718) .nil .nil))))) (.node (some 90) (.node (some 154) (.node (some 289) (.node (some
  494) (.node (some 1000) (.node (some 1774) .nil .nil) .nil) (.node (some 1375) .nil .nil))
  (.node (some 729) (.node (some 1190) (.node (some 1992) .nil .nil) .nil) (.node (some 1582) .nil
  .nil))) (.node (some 392) (.node (some 596) (.node (some 1097) (.node (some 1900) .nil .nil)
  .nil) (.node (some 1449) .nil .nil)) (.node (some 893) (.node (some 1287) (.node (some 2065)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 221) (.node (some 338) (.node
  (some 548) (.node (some 1046) (.node (some 1850) .nil .nil) .nil) (.node (some 1412) .nil .nil))
  (.node (some 809) (.node (some 1237) (.node (some 2044) .nil .nil) .nil) (.node (some 1633) .nil
  .nil))) (.node (some 438) (.node (some 676) (.node (some 1143) (.node (some 1933) .nil .nil)
  .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1322) (.node (some 2112)
  .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 52) (.node (some 86) (.node
  (some 147) (.node (some 261) (.node (some 484) (.node (some 994) (.node (some 1764) .nil .nil)
  .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 728) (.node (some
  1180) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 387)
  (.node (some 594) (.node (some 1084) (.node (some 1889) .nil .nil) .nil) (.node (some 1447) .nil
  .nil)) (.node (some 878) (.node (some 1272) (.node (some 2064) .nil .nil) .nil) (.node (some
  1669) .nil .nil)))) (.node (some 204) (.node (some 323) (.node (some 539) (.node (some 1032)
  (.node (some 1822) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 794) (.node
  (some 1219) (.node (some 2027) .nil .nil) .nil) (.node (some 1616) .nil .nil))) (.node (some
  429) (.node (some 661) (.node (some 1135) (.node (some 1925) .nil .nil) .nil) (.node (some 1525)
  .nil .nil)) (.node (some 940) (.node (some 1311) (.node (some 2101) .nil .nil) .nil) (.node
  (some 1724) .nil .nil))))) (.node (some 119) (.node (some 186) (.node (some 290) (.node (some
  495) (.node (some 1017) (.node (some 1789) .nil .nil) .nil) (.node (some 1390) .nil .nil))
  (.node (some 736) (.node (some 1202) (.node (some 1999) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1100) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1480) .nil .nil)) (.node (some 894) (.node (some 1294) (.node (some 2095)
  .nil .nil) .nil) (.node (some 1686) .nil .nil)))) (.node (some 251) (.node (some 351) (.node
  (some 562) (.node (some 1060) (.node (some 1856) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 828) (.node (some 1239) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil
  .nil))) (.node (some 460) (.node (some 690) (.node (some 1154) (.node (some 1958) .nil .nil)
  .nil) (.node (some 1547) .nil .nil)) (.node (some 961) (.node (some 1341) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1752) .nil .nil)))))))) (.node (some 23) (.node (some 23) (.node
  (some 33) (.node (some 76) (.node (some 133) (.node (some 251) (.node (some 476) (.node (some
  985) (.node (some 1754) .nil .nil) .nil) (.node (some 1361) (.node (some 2127) .nil .nil) .nil))
  (.node (some 690) (.node (some 1159) (.node (some 1972) .nil .nil) .nil) (.node (some 1551) .nil
  .nil))) (.node (some 351) (.node (some 586) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1427) .nil .nil)) (.node (some 852) (.node (some 1248) (.node (some 2054)
  .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node (some 192) (.node (some 299) (.node
  (some 519) (.node (some 1022) (.node (some 1789) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 754) (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1607) .nil
  .nil))) (.node (some 417) (.node (some 621) (.node (some 1124) (.node (some 1915) .nil .nil)
  .nil) (.node (some 1504) .nil .nil)) (.node (some 918) (.node (some 1298) (.node (some 2095)
  .nil .nil) .nil) (.node (some 1710) .nil .nil))))) (.node (some 90) (.node (some 147) (.node
  (some 280) (.node (some 486) (.node (some 1000) (.node (some 1778) .nil .nil) .nil) (.node (some
  1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1190) (.node (some
  1984) .nil .nil) .nil) (.node (some 1574) .nil .nil))) (.node (some 387) (.node (some 594)
  (.node (some 1091) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node
  (some 885) (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1677) .nil
  .nil)))) (.node (some 213) (.node (some 337) (.node (some 548) (.node (some 1050) (.node (some
  1846) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 807) (.node (some 1229)
  (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 438) (.node
  (some 674) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 952) (.node (some 1322) (.node (some 2108) .nil .nil) .nil) (.node (some 1731) .nil
  .nil)))))) (.node (some 44) (.node (some 80) (.node (some 145) (.node (some 261) (.node (some
  484) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1366) (.node (some 2131)
  .nil .nil) .nil)) (.node (some 720) (.node (some 1176) (.node (some 1979) .nil .nil) .nil)
  (.node (some 1563) .nil .nil))) (.node (some 382) (.node (some 587) (.node (some 1088) (.node
  (some 1881) .nil .nil) .nil) (.node (some 1439) .nil .nil)) (.node (some 878) (.node (some 1264)
  (.node (some 2061) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 204) (.node
  (some 315) (.node (some 535) (.node (some 1032) (.node (some 1814) .nil .nil) .nil) (.node (some
  1402) .nil .nil)) (.node (some 786) (.node (some 1219) (.node (some 2019) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 429) (.node (some 653) (.node (some 1135) (.node
  (some 1922) .nil .nil) .nil) (.node (some 1521) .nil .nil)) (.node (some 938) (.node (some 1311)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 111) (.node
  (some 178) (.node (some 289) (.node (some 495) (.node (some 1019) (.node (some 1781) .nil .nil)
  .nil) (.node (some 1389) .nil .nil)) (.node (some 736) (.node (some 1194) (.node (some 1997)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1907) .nil .nil) .nil) (.node (some 1472) .nil .nil)) (.node (some 893)
  (.node (some 1294) (.node (some 2089) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 245) (.node (some 349) (.node (some 554) (.node (some 1056) (.node (some 1850) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 820) (.node (some 1237) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1642) .nil .nil))) (.node (some 452) (.node (some 687) (.node
  (some 1154) (.node (some 1950) .nil .nil) .nil) (.node (some 1539) .nil .nil)) (.node (some 954)
  (.node (some 1333) (.node (some 2118) .nil .nil) .nil) (.node (some 1744) .nil .nil)))))))
  (.node (some 27) (.node (some 33) (.node (some 76) (.node (some 137) (.node (some 261) (.node
  (some 476) (.node (some 993) (.node (some 1762) .nil .nil) .nil) (.node (some 1361) (.node (some
  2127) .nil .nil) .nil)) (.node (some 704) (.node (some 1175) (.node (some 1972) .nil .nil) .nil)
  (.node (some 1557) .nil .nil))) (.node (some 366) (.node (some 586) (.node (some 1073) (.node
  (some 1865) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 868) (.node (some 1248)
  (.node (some 2057) .nil .nil) .nil) (.node (some 1659) .nil .nil)))) (.node (some 196) (.node
  (some 299) (.node (some 535) (.node (some 1032) (.node (some 1798) .nil .nil) .nil) (.node (some
  1400) .nil .nil)) (.node (some 770) (.node (some 1212) (.node (some 2003) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 429) (.node (some 637) (.node (some 1135) (.node
  (some 1918) .nil .nil) .nil) (.node (some 1520) .nil .nil)) (.node (some 934) (.node (some 1311)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 95) (.node
  (some 162) (.node (some 285) (.node (some 495) (.node (some 1003) (.node (some 1776) .nil .nil)
  .nil) (.node (some 1383) .nil .nil)) (.node (some 736) (.node (some 1190) (.node (some 1999)
  .nil .nil) .nil) (.node (some 1590) .nil .nil))) (.node (some 397) (.node (some 604) (.node
  (some 1097) (.node (some 1900) .nil .nil) .nil) (.node (some 1456) .nil .nil)) (.node (some 893)
  (.node (some 1287) (.node (some 2073) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 229) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some 1846) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 811) (.node (some 1233) (.node (some 2048)
  .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 438) (.node (some 678) (.node
  (some 1143) (.node (some 1934) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954)
  (.node (some 1322) (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node
  (some 60) (.node (some 90) (.node (some 147) (.node (some 264) (.node (some 484) (.node (some
  1000) (.node (some 1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil)
  .nil)) (.node (some 729) (.node (some 1180) (.node (some 1979) .nil .nil) .nil) (.node (some
  1563) .nil .nil))) (.node (some 383) (.node (some 594) (.node (some 1086) (.node (some 1897)
  .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 878) (.node (some 1280) (.node
  (some 2065) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 204) (.node (some
  331) (.node (some 539) (.node (some 1038) (.node (some 1830) .nil .nil) .nil) (.node (some 1405)
  .nil .nil)) (.node (some 802) (.node (some 1219) (.node (some 2035) .nil .nil) .nil) (.node
  (some 1624) .nil .nil))) (.node (some 435) (.node (some 669) (.node (some 1141) (.node (some
  1933) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 942) (.node (some 1316)
  (.node (some 2108) .nil .nil) .nil) (.node (some 1727) .nil .nil))))) (.node (some 127) (.node
  (some 194) (.node (some 298) (.node (some 503) (.node (some 1018) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1394) .nil .nil)) (.node (some 738) (.node (some 1208) (.node (some 2002)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 401) (.node (some 605) (.node
  (some 1108) (.node (some 1907) .nil .nil) .nil) (.node (some 1488) .nil .nil)) (.node (some 902)
  (.node (some 1294) (.node (some 2091) .nil .nil) .nil) (.node (some 1694) .nil .nil)))) (.node
  (some 247) (.node (some 351) (.node (some 570) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1421) .nil .nil)) (.node (some 836) (.node (some 1247) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node (some 468) (.node (some 690) (.node
  (some 1154) (.node (some 1966) .nil .nil) .nil) (.node (some 1551) .nil .nil)) (.node (some 969)
  (.node (some 1349) (.node (some 2118) .nil .nil) .nil) (.node (some 1750) .nil .nil)))))))))
  (.node (some 13) (.node (some 21) (.node (some 20) (.node (some 33) (.node (some 72) (.node
  (some 137) (.node (some 251) (.node (some 476) (.node (some 981) (.node (some 1754) .nil .nil)
  .nil) (.node (some 1361) (.node (some 2123) .nil .nil) .nil)) (.node (some 690) (.node (some
  1155) (.node (some 1972) .nil .nil) .nil) (.node (some 1549) .nil .nil))) (.node (some 351)
  (.node (some 582) (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some 1431) .nil
  .nil)) (.node (some 848) (.node (some 1248) (.node (some 2052) .nil .nil) .nil) (.node (some
  1647) .nil .nil)))) (.node (some 190) (.node (some 299) (.node (some 515) (.node (some 1022)
  (.node (some 1789) .nil .nil) .nil) (.node (some 1397) .nil .nil)) (.node (some 750) (.node
  (some 1205) (.node (some 2003) .nil .nil) .nil) (.node (some 1603) .nil .nil))) (.node (some
  413) (.node (some 617) (.node (some 1120) (.node (some 1911) .nil .nil) .nil) (.node (some 1500)
  .nil .nil)) (.node (some 914) (.node (some 1294) (.node (some 2095) .nil .nil) .nil) (.node
  (some 1706) .nil .nil))))) (.node (some 90) (.node (some 147) (.node (some 276) (.node (some
  484) (.node (some 1000) (.node (some 1775) .nil .nil) .nil) (.node (some 1368) (.node (some
  2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1189) (.node (some 1980) .nil .nil) .nil)
  (.node (some 1570) .nil .nil))) (.node (some 387) (.node (some 594) (.node (some 1088) (.node
  (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 881) (.node (some 1287)
  (.node (some 2065) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 209) (.node
  (some 341) (.node (some 548) (.node (some 1050) (.node (some 1842) .nil .nil) .nil) (.node (some
  1409) .nil .nil)) (.node (some 811) (.node (some 1225) (.node (some 2048) .nil .nil) .nil)
  (.node (some 1637) .nil .nil))) (.node (some 438) (.node (some 678) (.node (some 1143) (.node
  (some 1933) .nil .nil) .nil) (.node (some 1534) .nil .nil)) (.node (some 948) (.node (some 1322)
  (.node (some 2108) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 40) (.node
  (some 80) (.node (some 141) (.node (some 261) (.node (some 481) (.node (some 993) (.node (some
  1764) .nil .nil) .nil) (.node (some 1362) (.node (some 2131) .nil .nil) .nil)) (.node (some 716)
  (.node (some 1176) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node
  (some 378) (.node (some 586) (.node (some 1085) (.node (some 1877) .nil .nil) .nil) (.node (some
  1435) .nil .nil)) (.node (some 878) (.node (some 1260) (.node (some 2061) .nil .nil) .nil)
  (.node (some 1671) .nil .nil)))) (.node (some 204) (.node (some 311) (.node (some 535) (.node
  (some 1032) (.node (some 1810) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 782)
  (.node (some 1219) (.node (some 2015) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node
  (some 427) (.node (some 649) (.node (some 1135) (.node (some 1922) .nil .nil) .nil) (.node (some
  1521) .nil .nil)) (.node (some 942) (.node (some 1309) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1724) .nil .nil))))) (.node (some 107) (.node (some 174) (.node (some 289) (.node
  (some 495) (.node (some 1015) (.node (some 1778) .nil .nil) .nil) (.node (some 1394) .nil .nil))
  (.node (some 736) (.node (some 1190) (.node (some 1995) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1097) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1468) .nil .nil)) (.node (some 893) (.node (some 1293) (.node (some 2085)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 241) (.node (some 345) (.node
  (some 550) (.node (some 1052) (.node (some 1850) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 816) (.node (some 1237) (.node (some 2049) .nil .nil) .nil) (.node (some 1638) .nil
  .nil))) (.node (some 448) (.node (some 683) (.node (some 1154) (.node (some 1946) .nil .nil)
  .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1329) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1740) .nil .nil))))))) (.node (some 23) (.node (some 33) (.node
  (some 76) (.node (some 137) (.node (some 259) (.node (some 476) (.node (some 993) (.node (some
  1758) .nil .nil) .nil) (.node (some 1361) (.node (some 2127) .nil .nil) .nil)) (.node (some 700)
  (.node (some 1171) (.node (some 1972) .nil .nil) .nil) (.node (some 1553) .nil .nil))) (.node
  (some 362) (.node (some 586) (.node (some 1069) (.node (some 1861) .nil .nil) .nil) (.node (some
  1431) .nil .nil)) (.node (some 864) (.node (some 1248) (.node (some 2056) .nil .nil) .nil)
  (.node (some 1655) .nil .nil)))) (.node (some 194) (.node (some 299) (.node (some 531) (.node
  (some 1032) (.node (some 1794) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 766)
  (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node
  (some 429) (.node (some 633) (.node (some 1135) (.node (some 1917) .nil .nil) .nil) (.node (some
  1516) .nil .nil)) (.node (some 930) (.node (some 1311) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1722) .nil .nil))))) (.node (some 91) (.node (some 158) (.node (some 289) (.node
  (some 495) (.node (some 1000) (.node (some 1774) .nil .nil) .nil) (.node (some 1379) .nil .nil))
  (.node (some 733) (.node (some 1190) (.node (some 1996) .nil .nil) .nil) (.node (some 1586) .nil
  .nil))) (.node (some 396) (.node (some 600) (.node (some 1097) (.node (some 1900) .nil .nil)
  .nil) (.node (some 1452) .nil .nil)) (.node (some 893) (.node (some 1287) (.node (some 2069)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 225) (.node (some 341) (.node
  (some 548) (.node (some 1048) (.node (some 1846) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 811) (.node (some 1237) (.node (some 2046) .nil .nil) .nil) (.node (some 1635) .nil
  .nil))) (.node (some 438) (.node (some 678) (.node (some 1143) (.node (some 1933) .nil .nil)
  .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1322) (.node (some 2112)
  .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 56) (.node (some 90) (.node
  (some 147) (.node (some 261) (.node (some 484) (.node (some 998) (.node (some 1764) .nil .nil)
  .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some
  1180) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 383)
  (.node (some 594) (.node (some 1084) (.node (some 1893) .nil .nil) .nil) (.node (some 1449) .nil
  .nil)) (.node (some 878) (.node (some 1276) (.node (some 2065) .nil .nil) .nil) (.node (some
  1670) .nil .nil)))) (.node (some 204) (.node (some 327) (.node (some 539) (.node (some 1034)
  (.node (some 1826) .nil .nil) .nil) (.node (some 1404) .nil .nil)) (.node (some 798) (.node
  (some 1219) (.node (some 2031) .nil .nil) .nil) (.node (some 1620) .nil .nil))) (.node (some
  431) (.node (some 665) (.node (some 1137) (.node (some 1929) .nil .nil) .nil) (.node (some 1525)
  .nil .nil)) (.node (some 942) (.node (some 1312) (.node (some 2104) .nil .nil) .nil) (.node
  (some 1724) .nil .nil))))) (.node (some 123) (.node (some 190) (.node (some 294) (.node (some
  499) (.node (some 1018) (.node (some 1789) .nil .nil) .nil) (.node (some 1392) .nil .nil))
  (.node (some 736) (.node (some 1206) (.node (some 1999) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1104) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1484) .nil .nil)) (.node (some 898) (.node (some 1294) (.node (some 2091)
  .nil .nil) .nil) (.node (some 1690) .nil .nil)))) (.node (some 247) (.node (some 351) (.node
  (some 566) (.node (some 1060) (.node (some 1860) .nil .nil) .nil) (.node (some 1417) .nil .nil))
  (.node (some 832) (.node (some 1243) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil
  .nil))) (.node (some 464) (.node (some 690) (.node (some 1154) (.node (some 1962) .nil .nil)
  .nil) (.node (some 1551) .nil .nil)) (.node (some 965) (.node (some 1345) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1754) .nil .nil)))))))) (.node (some 19) (.node (some 23) (.node
  (some 33) (.node (some 80) (.node (some 133) (.node (some 251) (.node (some 476) (.node (some
  989) (.node (some 1754) .nil .nil) .nil) (.node (some 1361) (.node (some 2131) .nil .nil) .nil))
  (.node (some 692) (.node (some 1163) (.node (some 1972) .nil .nil) .nil) (.node (some 1551) .nil
  .nil))) (.node (some 354) (.node (some 586) (.node (some 1061) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1427) .nil .nil)) (.node (some 856) (.node (some 1248) (.node (some 2058)
  .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node (some 194) (.node (some 299) (.node
  (some 523) (.node (some 1025) (.node (some 1789) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 758) (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil
  .nil))) (.node (some 421) (.node (some 625) (.node (some 1128) (.node (some 1919) .nil .nil)
  .nil) (.node (some 1508) .nil .nil)) (.node (some 922) (.node (some 1302) (.node (some 2095)
  .nil .nil) .nil) (.node (some 1714) .nil .nil))))) (.node (some 90) (.node (some 150) (.node
  (some 284) (.node (some 490) (.node (some 1000) (.node (some 1773) .nil .nil) .nil) (.node (some
  1371) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1190) (.node (some
  1988) .nil .nil) .nil) (.node (some 1578) .nil .nil))) (.node (some 388) (.node (some 594)
  (.node (some 1095) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node
  (some 889) (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1681) .nil
  .nil)))) (.node (some 217) (.node (some 337) (.node (some 548) (.node (some 1046) (.node (some
  1850) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 807) (.node (some 1233)
  (.node (some 2044) .nil .nil) .nil) (.node (some 1633) .nil .nil))) (.node (some 438) (.node
  (some 674) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 954) (.node (some 1322) (.node (some 2110) .nil .nil) .nil) (.node (some 1731) .nil
  .nil)))))) (.node (some 48) (.node (some 82) (.node (some 147) (.node (some 261) (.node (some
  484) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2133)
  .nil .nil) .nil)) (.node (some 724) (.node (some 1178) (.node (some 1979) .nil .nil) .nil)
  (.node (some 1563) .nil .nil))) (.node (some 387) (.node (some 591) (.node (some 1083) (.node
  (some 1885) .nil .nil) .nil) (.node (some 1443) .nil .nil)) (.node (some 878) (.node (some 1268)
  (.node (some 2061) .nil .nil) .nil) (.node (some 1669) .nil .nil)))) (.node (some 204) (.node
  (some 319) (.node (some 537) (.node (some 1032) (.node (some 1818) .nil .nil) .nil) (.node (some
  1406) .nil .nil)) (.node (some 790) (.node (some 1219) (.node (some 2023) .nil .nil) .nil)
  (.node (some 1612) .nil .nil))) (.node (some 429) (.node (some 657) (.node (some 1135) (.node
  (some 1922) .nil .nil) .nil) (.node (some 1523) .nil .nil)) (.node (some 938) (.node (some 1311)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 115) (.node
  (some 182) (.node (some 289) (.node (some 495) (.node (some 1022) (.node (some 1785) .nil .nil)
  .nil) (.node (some 1390) .nil .nil)) (.node (some 736) (.node (some 1198) (.node (some 1999)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1907) .nil .nil) .nil) (.node (some 1476) .nil .nil)) (.node (some 893)
  (.node (some 1294) (.node (some 2093) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 249) (.node (some 351) (.node (some 558) (.node (some 1060) (.node (some 1852) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 824) (.node (some 1237) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1646) .nil .nil))) (.node (some 456) (.node (some 690) (.node
  (some 1154) (.node (some 1954) .nil .nil) .nil) (.node (some 1543) .nil .nil)) (.node (some 957)
  (.node (some 1337) (.node (some 2118) .nil .nil) .nil) (.node (some 1748) .nil .nil)))))))
  (.node (some 31) (.node (some 33) (.node (some 78) (.node (some 137) (.node (some 261) (.node
  (some 476) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1361) (.node (some
  2129) .nil .nil) .nil)) (.node (some 708) (.node (some 1180) (.node (some 1972) .nil .nil) .nil)
  (.node (some 1561) .nil .nil))) (.node (some 370) (.node (some 586) (.node (some 1077) (.node
  (some 1869) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 872) (.node (some 1252)
  (.node (some 2057) .nil .nil) .nil) (.node (some 1663) .nil .nil)))) (.node (some 200) (.node
  (some 303) (.node (some 539) (.node (some 1032) (.node (some 1802) .nil .nil) .nil) (.node (some
  1400) .nil .nil)) (.node (some 774) (.node (some 1216) (.node (some 2007) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 425) (.node (some 641) (.node (some 1135) (.node
  (some 1918) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 938) (.node (some 1307)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 99) (.node
  (some 166) (.node (some 285) (.node (some 495) (.node (some 1007) (.node (some 1778) .nil .nil)
  .nil) (.node (some 1387) .nil .nil)) (.node (some 736) (.node (some 1190) (.node (some 1994)
  .nil .nil) .nil) (.node (some 1594) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1902) .nil .nil) .nil) (.node (some 1460) .nil .nil)) (.node (some 893)
  (.node (some 1287) (.node (some 2077) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 233) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some 1848) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 811) (.node (some 1233) (.node (some 2048)
  .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 440) (.node (some 678) (.node
  (some 1146) (.node (some 1938) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954)
  (.node (some 1322) (.node (some 2114) .nil .nil) .nil) (.node (some 1732) .nil .nil)))))) (.node
  (some 64) (.node (some 90) (.node (some 147) (.node (some 268) (.node (some 484) (.node (some
  1000) (.node (some 1767) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil)
  .nil)) (.node (some 729) (.node (some 1181) (.node (some 1979) .nil .nil) .nil) (.node (some
  1563) .nil .nil))) (.node (some 385) (.node (some 594) (.node (some 1088) (.node (some 1900)
  .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 878) (.node (some 1284) (.node
  (some 2065) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 204) (.node (some
  335) (.node (some 541) (.node (some 1042) (.node (some 1834) .nil .nil) .nil) (.node (some 1405)
  .nil .nil)) (.node (some 806) (.node (some 1219) (.node (some 2039) .nil .nil) .nil) (.node
  (some 1628) .nil .nil))) (.node (some 438) (.node (some 673) (.node (some 1143) (.node (some
  1933) .nil .nil) .nil) (.node (some 1526) .nil .nil)) (.node (some 942) (.node (some 1320)
  (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil .nil))))) (.node (some 131) (.node
  (some 194) (.node (some 299) (.node (some 507) (.node (some 1020) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1394) .nil .nil)) (.node (some 742) (.node (some 1204) (.node (some 2003)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 405) (.node (some 609) (.node
  (some 1112) (.node (some 1907) .nil .nil) .nil) (.node (some 1492) .nil .nil)) (.node (some 906)
  (.node (some 1294) (.node (some 2092) .nil .nil) .nil) (.node (some 1698) .nil .nil)))) (.node
  (some 248) (.node (some 351) (.node (some 574) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1425) .nil .nil)) (.node (some 840) (.node (some 1248) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node (some 472) (.node (some 690) (.node
  (some 1154) (.node (some 1970) .nil .nil) .nil) (.node (some 1547) .nil .nil)) (.node (some 973)
  (.node (some 1353) (.node (some 2118) .nil .nil) .nil) (.node (some 1750) .nil .nil)))))))))))
  (.node (some 2) (.node (some 4) (.node (some 8) (.node (some 16) (.node (some 19) (.node (some
  33) (.node (some 67) (.node (some 134) (.node (some 249) (.node (some 475) (.node (some 976)
  (.node (some 1750) .nil .nil) .nil) (.node (some 1356) (.node (some 2118) .nil .nil) .nil))
  (.node (some 690) (.node (some 1154) (.node (some 1972) .nil .nil) .nil) (.node (some 1547) .nil
  .nil))) (.node (some 351) (.node (some 577) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1428) .nil .nil)) (.node (some 843) (.node (some 1248) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node (some 190) (.node (some 299) (.node
  (some 510) (.node (some 1022) (.node (some 1789) .nil .nil) .nil) (.node (some 1394) .nil .nil))
  (.node (some 745) (.node (some 1204) (.node (some 2003) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 408) (.node (some 612) (.node (some 1115) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1495) .nil .nil)) (.node (some 909) (.node (some 1294) (.node (some 2093)
  .nil .nil) .nil) (.node (some 1701) .nil .nil))))) (.node (some 90) (.node (some 147) (.node
  (some 271) (.node (some 484) (.node (some 1000) (.node (some 1770) .nil .nil) .nil) (.node (some
  1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1184) (.node (some
  1979) .nil .nil) .nil) (.node (some 1565) .nil .nil))) (.node (some 387) (.node (some 594)
  (.node (some 1088) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node
  (some 878) (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1673) .nil
  .nil)))) (.node (some 204) (.node (some 338) (.node (some 544) (.node (some 1045) (.node (some
  1837) .nil .nil) .nil) (.node (some 1407) .nil .nil)) (.node (some 809) (.node (some 1220)
  (.node (some 2042) .nil .nil) .nil) (.node (some 1631) .nil .nil))) (.node (some 438) (.node
  (some 676) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1529) .nil .nil))
  (.node (some 943) (.node (some 1322) (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil
  .nil)))))) (.node (some 35) (.node (some 80) (.node (some 137) (.node (some 261) (.node (some
  476) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1361) (.node (some 2131)
  .nil .nil) .nil)) (.node (some 711) (.node (some 1180) (.node (some 1974) .nil .nil) .nil)
  (.node (some 1563) .nil .nil))) (.node (some 373) (.node (some 586) (.node (some 1080) (.node
  (some 1872) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 875) (.node (some 1255)
  (.node (some 2059) .nil .nil) .nil) (.node (some 1666) .nil .nil)))) (.node (some 203) (.node
  (some 306) (.node (some 539) (.node (some 1032) (.node (some 1805) .nil .nil) .nil) (.node (some
  1400) .nil .nil)) (.node (some 777) (.node (some 1219) (.node (some 2010) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 425) (.node (some 644) (.node (some 1135) (.node
  (some 1920) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 942) (.node (some 1307)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 102) (.node
  (some 169) (.node (some 286) (.node (some 495) (.node (some 1010) (.node (some 1778) .nil .nil)
  .nil) (.node (some 1390) .nil .nil)) (.node (some 736) (.node (some 1190) (.node (some 1995)
  .nil .nil) .nil) (.node (some 1597) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1905) .nil .nil) .nil) (.node (some 1463) .nil .nil)) (.node (some 893)
  (.node (some 1288) (.node (some 2080) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 236) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some 1850) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 811) (.node (some 1235) (.node (some 2048)
  .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 443) (.node (some 678) (.node
  (some 1149) (.node (some 1941) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954)
  (.node (some 1324) (.node (some 2117) .nil .nil) .nil) (.node (some 1735) .nil .nil)))))))
  (.node (some 23) (.node (some 33) (.node (some 80) (.node (some 133) (.node (some 254) (.node
  (some 476) (.node (some 992) (.node (some 1754) .nil .nil) .nil) (.node (some 1361) (.node (some
  2131) .nil .nil) .nil)) (.node (some 695) (.node (some 1166) (.node (some 1972) .nil .nil) .nil)
  (.node (some 1551) .nil .nil))) (.node (some 357) (.node (some 586) (.node (some 1064) (.node
  (some 1861) .nil .nil) .nil) (.node (some 1427) .nil .nil)) (.node (some 859) (.node (some 1248)
  (.node (some 2061) .nil .nil) .nil) (.node (some 1650) .nil .nil)))) (.node (some 194) (.node
  (some 299) (.node (some 526) (.node (some 1028) (.node (some 1789) .nil .nil) .nil) (.node (some
  1400) .nil .nil)) (.node (some 761) (.node (some 1208) (.node (some 2003) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 424) (.node (some 628) (.node (some 1131) (.node
  (some 1922) .nil .nil) .nil) (.node (some 1511) .nil .nil)) (.node (some 925) (.node (some 1305)
  (.node (some 2098) .nil .nil) .nil) (.node (some 1717) .nil .nil))))) (.node (some 90) (.node
  (some 153) (.node (some 287) (.node (some 493) (.node (some 1000) (.node (some 1774) .nil .nil)
  .nil) (.node (some 1374) .nil .nil)) (.node (some 729) (.node (some 1190) (.node (some 1991)
  .nil .nil) .nil) (.node (some 1581) .nil .nil))) (.node (some 391) (.node (some 595) (.node
  (some 1097) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 892)
  (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1684) .nil .nil)))) (.node
  (some 220) (.node (some 337) (.node (some 548) (.node (some 1046) (.node (some 1850) .nil .nil)
  .nil) (.node (some 1411) .nil .nil)) (.node (some 808) (.node (some 1237) (.node (some 2044)
  .nil .nil) .nil) (.node (some 1633) .nil .nil))) (.node (some 438) (.node (some 675) (.node
  (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954)
  (.node (some 1322) (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node
  (some 51) (.node (some 85) (.node (some 147) (.node (some 261) (.node (some 484) (.node (some
  993) (.node (some 1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil))
  (.node (some 727) (.node (some 1180) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil
  .nil))) (.node (some 387) (.node (some 594) (.node (some 1084) (.node (some 1888) .nil .nil)
  .nil) (.node (some 1446) .nil .nil)) (.node (some 878) (.node (some 1271) (.node (some 2063)
  .nil .nil) .nil) (.node (some 1669) .nil .nil)))) (.node (some 204) (.node (some 322) (.node
  (some 539) (.node (some 1032) (.node (some 1821) .nil .nil) .nil) (.node (some 1409) .nil .nil))
  (.node (some 793) (.node (some 1219) (.node (some 2026) .nil .nil) .nil) (.node (some 1615) .nil
  .nil))) (.node (some 429) (.node (some 660) (.node (some 1135) (.node (some 1924) .nil .nil)
  .nil) (.node (some 1525) .nil .nil)) (.node (some 940) (.node (some 1311) (.node (some 2101)
  .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 118) (.node (some 185) (.node
  (some 289) (.node (some 495) (.node (some 1022) (.node (some 1788) .nil .nil) .nil) (.node (some
  1390) .nil .nil)) (.node (some 736) (.node (some 1201) (.node (some 1999) .nil .nil) .nil)
  (.node (some 1602) .nil .nil))) (.node (some 397) (.node (some 605) (.node (some 1099) (.node
  (some 1907) .nil .nil) .nil) (.node (some 1479) .nil .nil)) (.node (some 893) (.node (some 1294)
  (.node (some 2095) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 251) (.node
  (some 351) (.node (some 561) (.node (some 1060) (.node (some 1855) .nil .nil) .nil) (.node (some
  1413) .nil .nil)) (.node (some 827) (.node (some 1238) (.node (some 2052) .nil .nil) .nil)
  (.node (some 1647) .nil .nil))) (.node (some 459) (.node (some 690) (.node (some 1154) (.node
  (some 1957) .nil .nil) .nil) (.node (some 1546) .nil .nil)) (.node (some 960) (.node (some 1340)
  (.node (some 2118) .nil .nil) .nil) (.node (some 1751) .nil .nil)))))))) (.node (some 23) (.node
  (some 21) (.node (some 33) (.node (some 75) (.node (some 132) (.node (some 251) (.node (some
  476) (.node (some 984) (.node (some 1754) .nil .nil) .nil) (.node (some 1361) (.node (some 2126)
  .nil .nil) .nil)) (.node (some 690) (.node (some 1158) (.node (some 1972) .nil .nil) .nil)
  (.node (some 1551) .nil .nil))) (.node (some 351) (.node (some 585) (.node (some 1060) (.node
  (some 1861) .nil .nil) .nil) (.node (some 1426) .nil .nil)) (.node (some 851) (.node (some 1248)
  (.node (some 2053) .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node (some 192) (.node
  (some 299) (.node (some 518) (.node (some 1022) (.node (some 1789) .nil .nil) .nil) (.node (some
  1400) .nil .nil)) (.node (some 753) (.node (some 1206) (.node (some 2003) .nil .nil) .nil)
  (.node (some 1606) .nil .nil))) (.node (some 416) (.node (some 620) (.node (some 1123) (.node
  (some 1914) .nil .nil) .nil) (.node (some 1503) .nil .nil)) (.node (some 917) (.node (some 1297)
  (.node (some 2095) .nil .nil) .nil) (.node (some 1709) .nil .nil))))) (.node (some 90) (.node
  (some 147) (.node (some 279) (.node (some 485) (.node (some 1000) (.node (some 1778) .nil .nil)
  .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some
  1190) (.node (some 1983) .nil .nil) .nil) (.node (some 1573) .nil .nil))) (.node (some 387)
  (.node (some 594) (.node (some 1090) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil
  .nil)) (.node (some 884) (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some
  1676) .nil .nil)))) (.node (some 212) (.node (some 336) (.node (some 548) (.node (some 1050)
  (.node (some 1845) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 807) (.node
  (some 1228) (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some
  438) (.node (some 674) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535)
  .nil .nil)) (.node (some 951) (.node (some 1322) (.node (some 2108) .nil .nil) .nil) (.node
  (some 1731) .nil .nil)))))) (.node (some 43) (.node (some 80) (.node (some 144) (.node (some
  261) (.node (some 484) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1365)
  (.node (some 2131) .nil .nil) .nil)) (.node (some 719) (.node (some 1176) (.node (some 1979)
  .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 381) (.node (some 586) (.node
  (some 1088) (.node (some 1880) .nil .nil) .nil) (.node (some 1438) .nil .nil)) (.node (some 878)
  (.node (some 1263) (.node (some 2061) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node
  (some 204) (.node (some 314) (.node (some 535) (.node (some 1032) (.node (some 1813) .nil .nil)
  .nil) (.node (some 1401) .nil .nil)) (.node (some 785) (.node (some 1219) (.node (some 2018)
  .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some 429) (.node (some 652) (.node
  (some 1135) (.node (some 1922) .nil .nil) .nil) (.node (some 1521) .nil .nil)) (.node (some 938)
  (.node (some 1311) (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node
  (some 110) (.node (some 177) (.node (some 289) (.node (some 495) (.node (some 1018) (.node (some
  1780) .nil .nil) .nil) (.node (some 1394) .nil .nil)) (.node (some 736) (.node (some 1193)
  (.node (some 1997) .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 397) (.node
  (some 605) (.node (some 1097) (.node (some 1907) .nil .nil) .nil) (.node (some 1471) .nil .nil))
  (.node (some 893) (.node (some 1294) (.node (some 2088) .nil .nil) .nil) (.node (some 1685) .nil
  .nil)))) (.node (some 244) (.node (some 348) (.node (some 553) (.node (some 1055) (.node (some
  1850) .nil .nil) .nil) (.node (some 1413) .nil .nil)) (.node (some 819) (.node (some 1237)
  (.node (some 2052) .nil .nil) .nil) (.node (some 1641) .nil .nil))) (.node (some 451) (.node
  (some 686) (.node (some 1154) (.node (some 1949) .nil .nil) .nil) (.node (some 1538) .nil .nil))
  (.node (some 954) (.node (some 1332) (.node (some 2118) .nil .nil) .nil) (.node (some 1743) .nil
  .nil))))))) (.node (some 26) (.node (some 33) (.node (some 76) (.node (some 137) (.node (some
  261) (.node (some 476) (.node (some 993) (.node (some 1761) .nil .nil) .nil) (.node (some 1361)
  (.node (some 2127) .nil .nil) .nil)) (.node (some 703) (.node (some 1174) (.node (some 1972)
  .nil .nil) .nil) (.node (some 1556) .nil .nil))) (.node (some 365) (.node (some 586) (.node
  (some 1072) (.node (some 1864) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 867)
  (.node (some 1248) (.node (some 2057) .nil .nil) .nil) (.node (some 1658) .nil .nil)))) (.node
  (some 195) (.node (some 299) (.node (some 534) (.node (some 1032) (.node (some 1797) .nil .nil)
  .nil) (.node (some 1400) .nil .nil)) (.node (some 769) (.node (some 1211) (.node (some 2003)
  .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node (some 429) (.node (some 636) (.node
  (some 1135) (.node (some 1918) .nil .nil) .nil) (.node (some 1519) .nil .nil)) (.node (some 933)
  (.node (some 1311) (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node
  (some 94) (.node (some 161) (.node (some 285) (.node (some 495) (.node (some 1002) (.node (some
  1776) .nil .nil) .nil) (.node (some 1382) .nil .nil)) (.node (some 736) (.node (some 1190)
  (.node (some 1999) .nil .nil) .nil) (.node (some 1589) .nil .nil))) (.node (some 397) (.node
  (some 603) (.node (some 1097) (.node (some 1900) .nil .nil) .nil) (.node (some 1455) .nil .nil))
  (.node (some 893) (.node (some 1287) (.node (some 2072) .nil .nil) .nil) (.node (some 1685) .nil
  .nil)))) (.node (some 228) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some
  1846) .nil .nil) .nil) (.node (some 1413) .nil .nil)) (.node (some 811) (.node (some 1233)
  (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 438) (.node
  (some 678) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 954) (.node (some 1322) (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil
  .nil)))))) (.node (some 59) (.node (some 90) (.node (some 147) (.node (some 263) (.node (some
  484) (.node (some 1000) (.node (some 1764) .nil .nil) .nil) (.node (some 1368) (.node (some
  2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1180) (.node (some 1979) .nil .nil) .nil)
  (.node (some 1563) .nil .nil))) (.node (some 383) (.node (some 594) (.node (some 1086) (.node
  (some 1896) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 878) (.node (some 1279)
  (.node (some 2065) .nil .nil) .nil) (.node (some 1671) .nil .nil)))) (.node (some 204) (.node
  (some 330) (.node (some 539) (.node (some 1037) (.node (some 1829) .nil .nil) .nil) (.node (some
  1405) .nil .nil)) (.node (some 801) (.node (some 1219) (.node (some 2034) .nil .nil) .nil)
  (.node (some 1623) .nil .nil))) (.node (some 434) (.node (some 668) (.node (some 1140) (.node
  (some 1932) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 942) (.node (some 1315)
  (.node (some 2107) .nil .nil) .nil) (.node (some 1726) .nil .nil))))) (.node (some 126) (.node
  (some 194) (.node (some 297) (.node (some 502) (.node (some 1018) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1394) .nil .nil)) (.node (some 737) (.node (some 1208) (.node (some 2001)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 400) (.node (some 605) (.node
  (some 1107) (.node (some 1907) .nil .nil) .nil) (.node (some 1487) .nil .nil)) (.node (some 901)
  (.node (some 1294) (.node (some 2091) .nil .nil) .nil) (.node (some 1693) .nil .nil)))) (.node
  (some 247) (.node (some 351) (.node (some 569) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1420) .nil .nil)) (.node (some 835) (.node (some 1246) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node (some 467) (.node (some 690) (.node
  (some 1154) (.node (some 1965) .nil .nil) .nil) (.node (some 1551) .nil .nil)) (.node (some 968)
  (.node (some 1348) (.node (some 2118) .nil .nil) .nil) (.node (some 1749) .nil .nil)))))))))
  (.node (some 12) (.node (some 20) (.node (some 19) (.node (some 33) (.node (some 71) (.node
  (some 137) (.node (some 251) (.node (some 476) (.node (some 980) (.node (some 1752) .nil .nil)
  .nil) (.node (some 1360) (.node (some 2122) .nil .nil) .nil)) (.node (some 690) (.node (some
  1154) (.node (some 1972) .nil .nil) .nil) (.node (some 1549) .nil .nil))) (.node (some 351)
  (.node (some 581) (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some 1431) .nil
  .nil)) (.node (some 847) (.node (some 1248) (.node (some 2052) .nil .nil) .nil) (.node (some
  1647) .nil .nil)))) (.node (some 190) (.node (some 299) (.node (some 514) (.node (some 1022)
  (.node (some 1789) .nil .nil) .nil) (.node (some 1396) .nil .nil)) (.node (some 749) (.node
  (some 1204) (.node (some 2003) .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some
  412) (.node (some 616) (.node (some 1119) (.node (some 1910) .nil .nil) .nil) (.node (some 1499)
  .nil .nil)) (.node (some 913) (.node (some 1294) (.node (some 2095) .nil .nil) .nil) (.node
  (some 1705) .nil .nil))))) (.node (some 90) (.node (some 147) (.node (some 275) (.node (some
  484) (.node (some 1000) (.node (some 1774) .nil .nil) .nil) (.node (some 1368) (.node (some
  2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1188) (.node (some 1979) .nil .nil) .nil)
  (.node (some 1569) .nil .nil))) (.node (some 387) (.node (some 594) (.node (some 1088) (.node
  (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 880) (.node (some 1287)
  (.node (some 2065) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 208) (.node
  (some 341) (.node (some 548) (.node (some 1050) (.node (some 1841) .nil .nil) .nil) (.node (some
  1409) .nil .nil)) (.node (some 811) (.node (some 1224) (.node (some 2046) .nil .nil) .nil)
  (.node (some 1635) .nil .nil))) (.node (some 438) (.node (some 678) (.node (some 1143) (.node
  (some 1933) .nil .nil) .nil) (.node (some 1533) .nil .nil)) (.node (some 947) (.node (some 1322)
  (.node (some 2108) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 39) (.node
  (some 80) (.node (some 140) (.node (some 261) (.node (some 480) (.node (some 993) (.node (some
  1764) .nil .nil) .nil) (.node (some 1361) (.node (some 2131) .nil .nil) .nil)) (.node (some 715)
  (.node (some 1176) (.node (some 1978) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node
  (some 377) (.node (some 586) (.node (some 1084) (.node (some 1876) .nil .nil) .nil) (.node (some
  1434) .nil .nil)) (.node (some 878) (.node (some 1259) (.node (some 2061) .nil .nil) .nil)
  (.node (some 1670) .nil .nil)))) (.node (some 204) (.node (some 310) (.node (some 535) (.node
  (some 1032) (.node (some 1809) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 781)
  (.node (some 1219) (.node (some 2014) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node
  (some 427) (.node (some 648) (.node (some 1135) (.node (some 1922) .nil .nil) .nil) (.node (some
  1521) .nil .nil)) (.node (some 942) (.node (some 1308) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1724) .nil .nil))))) (.node (some 106) (.node (some 173) (.node (some 289) (.node
  (some 495) (.node (some 1014) (.node (some 1778) .nil .nil) .nil) (.node (some 1394) .nil .nil))
  (.node (some 736) (.node (some 1190) (.node (some 1995) .nil .nil) .nil) (.node (some 1601) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1097) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1467) .nil .nil)) (.node (some 893) (.node (some 1292) (.node (some 2084)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 240) (.node (some 344) (.node
  (some 549) (.node (some 1051) (.node (some 1850) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 815) (.node (some 1237) (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil
  .nil))) (.node (some 447) (.node (some 682) (.node (some 1153) (.node (some 1945) .nil .nil)
  .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1328) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1739) .nil .nil))))))) (.node (some 23) (.node (some 33) (.node
  (some 76) (.node (some 135) (.node (some 258) (.node (some 476) (.node (some 993) (.node (some
  1757) .nil .nil) .nil) (.node (some 1361) (.node (some 2127) .nil .nil) .nil)) (.node (some 699)
  (.node (some 1170) (.node (some 1972) .nil .nil) .nil) (.node (some 1552) .nil .nil))) (.node
  (some 361) (.node (some 586) (.node (some 1068) (.node (some 1861) .nil .nil) .nil) (.node (some
  1429) .nil .nil)) (.node (some 863) (.node (some 1248) (.node (some 2061) .nil .nil) .nil)
  (.node (some 1654) .nil .nil)))) (.node (some 194) (.node (some 299) (.node (some 530) (.node
  (some 1032) (.node (some 1793) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 765)
  (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node
  (some 429) (.node (some 632) (.node (some 1135) (.node (some 1922) .nil .nil) .nil) (.node (some
  1515) .nil .nil)) (.node (some 929) (.node (some 1309) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1721) .nil .nil))))) (.node (some 90) (.node (some 157) (.node (some 289) (.node
  (some 495) (.node (some 1000) (.node (some 1774) .nil .nil) .nil) (.node (some 1378) .nil .nil))
  (.node (some 732) (.node (some 1190) (.node (some 1995) .nil .nil) .nil) (.node (some 1585) .nil
  .nil))) (.node (some 395) (.node (some 599) (.node (some 1097) (.node (some 1900) .nil .nil)
  .nil) (.node (some 1451) .nil .nil)) (.node (some 893) (.node (some 1287) (.node (some 2068)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 224) (.node (some 339) (.node
  (some 548) (.node (some 1048) (.node (some 1846) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 811) (.node (some 1237) (.node (some 2045) .nil .nil) .nil) (.node (some 1634) .nil
  .nil))) (.node (some 438) (.node (some 678) (.node (some 1143) (.node (some 1933) .nil .nil)
  .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1322) (.node (some 2112)
  .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 55) (.node (some 89) (.node
  (some 147) (.node (some 261) (.node (some 484) (.node (some 997) (.node (some 1764) .nil .nil)
  .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some
  1180) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 383)
  (.node (some 594) (.node (some 1084) (.node (some 1892) .nil .nil) .nil) (.node (some 1449) .nil
  .nil)) (.node (some 878) (.node (some 1275) (.node (some 2065) .nil .nil) .nil) (.node (some
  1669) .nil .nil)))) (.node (some 204) (.node (some 326) (.node (some 539) (.node (some 1033)
  (.node (some 1825) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 797) (.node
  (some 1219) (.node (some 2030) .nil .nil) .nil) (.node (some 1619) .nil .nil))) (.node (some
  430) (.node (some 664) (.node (some 1136) (.node (some 1928) .nil .nil) .nil) (.node (some 1525)
  .nil .nil)) (.node (some 942) (.node (some 1311) (.node (some 2103) .nil .nil) .nil) (.node
  (some 1724) .nil .nil))))) (.node (some 122) (.node (some 189) (.node (some 293) (.node (some
  498) (.node (some 1018) (.node (some 1789) .nil .nil) .nil) (.node (some 1392) .nil .nil))
  (.node (some 736) (.node (some 1205) (.node (some 1999) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1103) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1483) .nil .nil)) (.node (some 897) (.node (some 1294) (.node (some 2090)
  .nil .nil) .nil) (.node (some 1689) .nil .nil)))) (.node (some 246) (.node (some 351) (.node
  (some 565) (.node (some 1060) (.node (some 1859) .nil .nil) .nil) (.node (some 1416) .nil .nil))
  (.node (some 831) (.node (some 1242) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil
  .nil))) (.node (some 463) (.node (some 690) (.node (some 1154) (.node (some 1961) .nil .nil)
  .nil) (.node (some 1551) .nil .nil)) (.node (some 964) (.node (some 1344) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1754) .nil .nil)))))))) (.node (some 18) (.node (some 23) (.node
  (some 33) (.node (some 80) (.node (some 133) (.node (some 251) (.node (some 476) (.node (some
  988) (.node (some 1754) .nil .nil) .nil) (.node (some 1361) (.node (some 2131) .nil .nil) .nil))
  (.node (some 691) (.node (some 1162) (.node (some 1972) .nil .nil) .nil) (.node (some 1551) .nil
  .nil))) (.node (some 353) (.node (some 586) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1427) .nil .nil)) (.node (some 855) (.node (some 1248) (.node (some 2057)
  .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node (some 194) (.node (some 299) (.node
  (some 522) (.node (some 1024) (.node (some 1789) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 757) (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil
  .nil))) (.node (some 420) (.node (some 624) (.node (some 1127) (.node (some 1918) .nil .nil)
  .nil) (.node (some 1507) .nil .nil)) (.node (some 921) (.node (some 1301) (.node (some 2095)
  .nil .nil) .nil) (.node (some 1713) .nil .nil))))) (.node (some 90) (.node (some 149) (.node
  (some 283) (.node (some 489) (.node (some 1000) (.node (some 1778) .nil .nil) .nil) (.node (some
  1370) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1190) (.node (some
  1987) .nil .nil) .nil) (.node (some 1577) .nil .nil))) (.node (some 387) (.node (some 594)
  (.node (some 1094) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node
  (some 888) (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1680) .nil
  .nil)))) (.node (some 216) (.node (some 337) (.node (some 548) (.node (some 1046) (.node (some
  1850) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 807) (.node (some 1232)
  (.node (some 2044) .nil .nil) .nil) (.node (some 1633) .nil .nil))) (.node (some 438) (.node
  (some 674) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 954) (.node (some 1322) (.node (some 2110) .nil .nil) .nil) (.node (some 1731) .nil
  .nil)))))) (.node (some 47) (.node (some 81) (.node (some 147) (.node (some 261) (.node (some
  484) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2132)
  .nil .nil) .nil)) (.node (some 723) (.node (some 1177) (.node (some 1979) .nil .nil) .nil)
  (.node (some 1563) .nil .nil))) (.node (some 385) (.node (some 590) (.node (some 1088) (.node
  (some 1884) .nil .nil) .nil) (.node (some 1442) .nil .nil)) (.node (some 878) (.node (some 1267)
  (.node (some 2061) .nil .nil) .nil) (.node (some 1668) .nil .nil)))) (.node (some 204) (.node
  (some 318) (.node (some 537) (.node (some 1032) (.node (some 1817) .nil .nil) .nil) (.node (some
  1405) .nil .nil)) (.node (some 789) (.node (some 1219) (.node (some 2022) .nil .nil) .nil)
  (.node (some 1611) .nil .nil))) (.node (some 429) (.node (some 656) (.node (some 1135) (.node
  (some 1922) .nil .nil) .nil) (.node (some 1522) .nil .nil)) (.node (some 938) (.node (some 1311)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 114) (.node
  (some 181) (.node (some 289) (.node (some 495) (.node (some 1022) (.node (some 1784) .nil .nil)
  .nil) (.node (some 1390) .nil .nil)) (.node (some 736) (.node (some 1197) (.node (some 1999)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1907) .nil .nil) .nil) (.node (some 1475) .nil .nil)) (.node (some 893)
  (.node (some 1294) (.node (some 2092) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 248) (.node (some 351) (.node (some 557) (.node (some 1059) (.node (some 1851) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 823) (.node (some 1237) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1645) .nil .nil))) (.node (some 455) (.node (some 690) (.node
  (some 1154) (.node (some 1953) .nil .nil) .nil) (.node (some 1542) .nil .nil)) (.node (some 956)
  (.node (some 1336) (.node (some 2118) .nil .nil) .nil) (.node (some 1747) .nil .nil)))))))
  (.node (some 30) (.node (some 33) (.node (some 78) (.node (some 137) (.node (some 261) (.node
  (some 476) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1361) (.node (some
  2129) .nil .nil) .nil)) (.node (some 707) (.node (some 1178) (.node (some 1972) .nil .nil) .nil)
  (.node (some 1560) .nil .nil))) (.node (some 369) (.node (some 586) (.node (some 1076) (.node
  (some 1868) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 871) (.node (some 1251)
  (.node (some 2057) .nil .nil) .nil) (.node (some 1662) .nil .nil)))) (.node (some 199) (.node
  (some 302) (.node (some 539) (.node (some 1032) (.node (some 1801) .nil .nil) .nil) (.node (some
  1400) .nil .nil)) (.node (some 773) (.node (some 1215) (.node (some 2006) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 425) (.node (some 640) (.node (some 1135) (.node
  (some 1918) .nil .nil) .nil) (.node (some 1523) .nil .nil)) (.node (some 937) (.node (some 1307)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 98) (.node
  (some 165) (.node (some 285) (.node (some 495) (.node (some 1006) (.node (some 1778) .nil .nil)
  .nil) (.node (some 1386) .nil .nil)) (.node (some 736) (.node (some 1190) (.node (some 1999)
  .nil .nil) .nil) (.node (some 1593) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1901) .nil .nil) .nil) (.node (some 1459) .nil .nil)) (.node (some 893)
  (.node (some 1287) (.node (some 2076) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 232) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some 1848) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 811) (.node (some 1233) (.node (some 2048)
  .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 439) (.node (some 678) (.node
  (some 1145) (.node (some 1937) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954)
  (.node (some 1322) (.node (some 2113) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node
  (some 63) (.node (some 90) (.node (some 147) (.node (some 267) (.node (some 484) (.node (some
  1000) (.node (some 1766) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil)
  .nil)) (.node (some 729) (.node (some 1180) (.node (some 1979) .nil .nil) .nil) (.node (some
  1563) .nil .nil))) (.node (some 384) (.node (some 594) (.node (some 1088) (.node (some 1900)
  .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 878) (.node (some 1283) (.node
  (some 2065) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 204) (.node (some
  334) (.node (some 540) (.node (some 1041) (.node (some 1833) .nil .nil) .nil) (.node (some 1405)
  .nil .nil)) (.node (some 805) (.node (some 1219) (.node (some 2038) .nil .nil) .nil) (.node
  (some 1627) .nil .nil))) (.node (some 438) (.node (some 672) (.node (some 1143) (.node (some
  1933) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 942) (.node (some 1319)
  (.node (some 2112) .nil .nil) .nil) (.node (some 1730) .nil .nil))))) (.node (some 130) (.node
  (some 194) (.node (some 299) (.node (some 506) (.node (some 1020) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1394) .nil .nil)) (.node (some 741) (.node (some 1203) (.node (some 2003)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 404) (.node (some 608) (.node
  (some 1111) (.node (some 1907) .nil .nil) .nil) (.node (some 1491) .nil .nil)) (.node (some 905)
  (.node (some 1294) (.node (some 2091) .nil .nil) .nil) (.node (some 1697) .nil .nil)))) (.node
  (some 247) (.node (some 351) (.node (some 573) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1424) .nil .nil)) (.node (some 839) (.node (some 1248) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node (some 471) (.node (some 690) (.node
  (some 1154) (.node (some 1969) .nil .nil) .nil) (.node (some 1547) .nil .nil)) (.node (some 972)
  (.node (some 1352) (.node (some 2118) .nil .nil) .nil) (.node (some 1750) .nil .nil))))))))))
  (.node (some 6) (.node (some 10) (.node (some 18) (.node (some 19) (.node (some 33) (.node (some
  69) (.node (some 137) (.node (some 251) (.node (some 476) (.node (some 978) (.node (some 1752)
  .nil .nil) .nil) (.node (some 1358) (.node (some 2120) .nil .nil) .nil)) (.node (some 690)
  (.node (some 1154) (.node (some 1972) .nil .nil) .nil) (.node (some 1547) .nil .nil))) (.node
  (some 351) (.node (some 579) (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some
  1431) .nil .nil)) (.node (some 845) (.node (some 1248) (.node (some 2052) .nil .nil) .nil)
  (.node (some 1647) .nil .nil)))) (.node (some 190) (.node (some 299) (.node (some 512) (.node
  (some 1022) (.node (some 1789) .nil .nil) .nil) (.node (some 1394) .nil .nil)) (.node (some 747)
  (.node (some 1204) (.node (some 2003) .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node
  (some 410) (.node (some 614) (.node (some 1117) (.node (some 1908) .nil .nil) .nil) (.node (some
  1497) .nil .nil)) (.node (some 911) (.node (some 1294) (.node (some 2095) .nil .nil) .nil)
  (.node (some 1703) .nil .nil))))) (.node (some 90) (.node (some 147) (.node (some 273) (.node
  (some 484) (.node (some 1000) (.node (some 1772) .nil .nil) .nil) (.node (some 1368) (.node
  (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1186) (.node (some 1979) .nil .nil)
  .nil) (.node (some 1567) .nil .nil))) (.node (some 387) (.node (some 594) (.node (some 1088)
  (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 878) (.node
  (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some
  206) (.node (some 341) (.node (some 546) (.node (some 1047) (.node (some 1839) .nil .nil) .nil)
  (.node (some 1409) .nil .nil)) (.node (some 811) (.node (some 1222) (.node (some 2044) .nil
  .nil) .nil) (.node (some 1633) .nil .nil))) (.node (some 438) (.node (some 678) (.node (some
  1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1531) .nil .nil)) (.node (some 945)
  (.node (some 1322) (.node (some 2107) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node
  (some 37) (.node (some 80) (.node (some 138) (.node (some 261) (.node (some 478) (.node (some
  993) (.node (some 1764) .nil .nil) .nil) (.node (some 1361) (.node (some 2131) .nil .nil) .nil))
  (.node (some 713) (.node (some 1180) (.node (some 1976) .nil .nil) .nil) (.node (some 1563) .nil
  .nil))) (.node (some 375) (.node (some 586) (.node (some 1082) (.node (some 1874) .nil .nil)
  .nil) (.node (some 1432) .nil .nil)) (.node (some 877) (.node (some 1257) (.node (some 2061)
  .nil .nil) .nil) (.node (some 1668) .nil .nil)))) (.node (some 204) (.node (some 308) (.node
  (some 534) (.node (some 1032) (.node (some 1807) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 779) (.node (some 1219) (.node (some 2012) .nil .nil) .nil) (.node (some 1609) .nil
  .nil))) (.node (some 425) (.node (some 646) (.node (some 1135) (.node (some 1922) .nil .nil)
  .nil) (.node (some 1525) .nil .nil)) (.node (some 942) (.node (some 1307) (.node (some 2101)
  .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 104) (.node (some 171) (.node
  (some 287) (.node (some 495) (.node (some 1012) (.node (some 1778) .nil .nil) .nil) (.node (some
  1392) .nil .nil)) (.node (some 736) (.node (some 1190) (.node (some 1995) .nil .nil) .nil)
  (.node (some 1599) .nil .nil))) (.node (some 397) (.node (some 605) (.node (some 1097) (.node
  (some 1907) .nil .nil) .nil) (.node (some 1465) .nil .nil)) (.node (some 893) (.node (some 1290)
  (.node (some 2082) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 238) (.node
  (some 342) (.node (some 548) (.node (some 1050) (.node (some 1850) .nil .nil) .nil) (.node (some
  1413) .nil .nil)) (.node (some 813) (.node (some 1235) (.node (some 2048) .nil .nil) .nil)
  (.node (some 1637) .nil .nil))) (.node (some 445) (.node (some 680) (.node (some 1151) (.node
  (some 1943) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1326)
  (.node (some 2118) .nil .nil) .nil) (.node (some 1737) .nil .nil))))))) (.node (some 23) (.node
  (some 33) (.node (some 75) (.node (some 135) (.node (some 256) (.node (some 476) (.node (some
  993) (.node (some 1755) .nil .nil) .nil) (.node (some 1361) (.node (some 2126) .nil .nil) .nil))
  (.node (some 697) (.node (some 1168) (.node (some 1972) .nil .nil) .nil) (.node (some 1551) .nil
  .nil))) (.node (some 359) (.node (some 586) (.node (some 1066) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1429) .nil .nil)) (.node (some 861) (.node (some 1248) (.node (some 2061)
  .nil .nil) .nil) (.node (some 1652) .nil .nil)))) (.node (some 194) (.node (some 299) (.node
  (some 528) (.node (some 1030) (.node (some 1791) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 763) (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil
  .nil))) (.node (some 426) (.node (some 630) (.node (some 1133) (.node (some 1922) .nil .nil)
  .nil) (.node (some 1513) .nil .nil)) (.node (some 927) (.node (some 1307) (.node (some 2100)
  .nil .nil) .nil) (.node (some 1719) .nil .nil))))) (.node (some 90) (.node (some 155) (.node
  (some 289) (.node (some 495) (.node (some 1000) (.node (some 1774) .nil .nil) .nil) (.node (some
  1376) .nil .nil)) (.node (some 730) (.node (some 1190) (.node (some 1993) .nil .nil) .nil)
  (.node (some 1583) .nil .nil))) (.node (some 393) (.node (some 597) (.node (some 1097) (.node
  (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 893) (.node (some 1287)
  (.node (some 2066) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 222) (.node
  (some 339) (.node (some 548) (.node (some 1046) (.node (some 1845) .nil .nil) .nil) (.node (some
  1413) .nil .nil)) (.node (some 809) (.node (some 1237) (.node (some 2044) .nil .nil) .nil)
  (.node (some 1633) .nil .nil))) (.node (some 438) (.node (some 676) (.node (some 1143) (.node
  (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1322)
  (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 53) (.node
  (some 87) (.node (some 147) (.node (some 261) (.node (some 484) (.node (some 995) (.node (some
  1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729)
  (.node (some 1180) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node
  (some 387) (.node (some 594) (.node (some 1084) (.node (some 1890) .nil .nil) .nil) (.node (some
  1448) .nil .nil)) (.node (some 878) (.node (some 1273) (.node (some 2065) .nil .nil) .nil)
  (.node (some 1669) .nil .nil)))) (.node (some 204) (.node (some 324) (.node (some 539) (.node
  (some 1032) (.node (some 1823) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 795)
  (.node (some 1219) (.node (some 2028) .nil .nil) .nil) (.node (some 1617) .nil .nil))) (.node
  (some 429) (.node (some 662) (.node (some 1135) (.node (some 1926) .nil .nil) .nil) (.node (some
  1525) .nil .nil)) (.node (some 940) (.node (some 1311) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1724) .nil .nil))))) (.node (some 120) (.node (some 187) (.node (some 291) (.node
  (some 496) (.node (some 1018) (.node (some 1789) .nil .nil) .nil) (.node (some 1391) .nil .nil))
  (.node (some 736) (.node (some 1203) (.node (some 1999) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1101) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1481) .nil .nil)) (.node (some 895) (.node (some 1294) (.node (some 2095)
  .nil .nil) .nil) (.node (some 1687) .nil .nil)))) (.node (some 251) (.node (some 351) (.node
  (some 563) (.node (some 1060) (.node (some 1857) .nil .nil) .nil) (.node (some 1414) .nil .nil))
  (.node (some 829) (.node (some 1240) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil
  .nil))) (.node (some 461) (.node (some 690) (.node (some 1154) (.node (some 1959) .nil .nil)
  .nil) (.node (some 1548) .nil .nil)) (.node (some 962) (.node (some 1342) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1754) .nil .nil)))))))) (.node (some 23) (.node (some 23) (.node
  (some 33) (.node (some 77) (.node (some 133) (.node (some 251) (.node (some 476) (.node (some
  986) (.node (some 1754) .nil .nil) .nil) (.node (some 1361) (.node (some 2128) .nil .nil) .nil))
  (.node (some 690) (.node (some 1160) (.node (some 1972) .nil .nil) .nil) (.node (some 1551) .nil
  .nil))) (.node (some 351) (.node (some 586) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1427) .nil .nil)) (.node (some 853) (.node (some 1248) (.node (some 2055)
  .nil .nil) .nil) (.node (some 1647) .nil .nil)))) (.node (some 192) (.node (some 299) (.node
  (some 520) (.node (some 1022) (.node (some 1789) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 755) (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1608) .nil
  .nil))) (.node (some 418) (.node (some 622) (.node (some 1125) (.node (some 1916) .nil .nil)
  .nil) (.node (some 1505) .nil .nil)) (.node (some 919) (.node (some 1299) (.node (some 2095)
  .nil .nil) .nil) (.node (some 1711) .nil .nil))))) (.node (some 90) (.node (some 147) (.node
  (some 281) (.node (some 487) (.node (some 1000) (.node (some 1778) .nil .nil) .nil) (.node (some
  1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1190) (.node (some
  1985) .nil .nil) .nil) (.node (some 1575) .nil .nil))) (.node (some 387) (.node (some 594)
  (.node (some 1092) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node
  (some 886) (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1678) .nil
  .nil)))) (.node (some 214) (.node (some 337) (.node (some 548) (.node (some 1045) (.node (some
  1847) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 807) (.node (some 1230)
  (.node (some 2048) .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 438) (.node
  (some 674) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 953) (.node (some 1322) (.node (some 2108) .nil .nil) .nil) (.node (some 1731) .nil
  .nil)))))) (.node (some 45) (.node (some 80) (.node (some 146) (.node (some 261) (.node (some
  484) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1367) (.node (some 2131)
  .nil .nil) .nil)) (.node (some 721) (.node (some 1176) (.node (some 1979) .nil .nil) .nil)
  (.node (some 1563) .nil .nil))) (.node (some 383) (.node (some 588) (.node (some 1088) (.node
  (some 1882) .nil .nil) .nil) (.node (some 1440) .nil .nil)) (.node (some 878) (.node (some 1265)
  (.node (some 2061) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 204) (.node
  (some 316) (.node (some 535) (.node (some 1032) (.node (some 1815) .nil .nil) .nil) (.node (some
  1403) .nil .nil)) (.node (some 787) (.node (some 1219) (.node (some 2020) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 429) (.node (some 654) (.node (some 1135) (.node
  (some 1922) .nil .nil) .nil) (.node (some 1521) .nil .nil)) (.node (some 938) (.node (some 1311)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 112) (.node
  (some 179) (.node (some 289) (.node (some 495) (.node (some 1020) (.node (some 1782) .nil .nil)
  .nil) (.node (some 1390) .nil .nil)) (.node (some 736) (.node (some 1195) (.node (some 1999)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1907) .nil .nil) .nil) (.node (some 1473) .nil .nil)) (.node (some 893)
  (.node (some 1294) (.node (some 2090) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 246) (.node (some 350) (.node (some 555) (.node (some 1057) (.node (some 1850) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 821) (.node (some 1237) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1643) .nil .nil))) (.node (some 453) (.node (some 688) (.node
  (some 1154) (.node (some 1951) .nil .nil) .nil) (.node (some 1540) .nil .nil)) (.node (some 954)
  (.node (some 1334) (.node (some 2118) .nil .nil) .nil) (.node (some 1745) .nil .nil)))))))
  (.node (some 28) (.node (some 33) (.node (some 76) (.node (some 137) (.node (some 261) (.node
  (some 476) (.node (some 993) (.node (some 1763) .nil .nil) .nil) (.node (some 1361) (.node (some
  2127) .nil .nil) .nil)) (.node (some 705) (.node (some 1176) (.node (some 1972) .nil .nil) .nil)
  (.node (some 1558) .nil .nil))) (.node (some 367) (.node (some 586) (.node (some 1074) (.node
  (some 1866) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 869) (.node (some 1249)
  (.node (some 2057) .nil .nil) .nil) (.node (some 1660) .nil .nil)))) (.node (some 197) (.node
  (some 300) (.node (some 536) (.node (some 1032) (.node (some 1799) .nil .nil) .nil) (.node (some
  1400) .nil .nil)) (.node (some 771) (.node (some 1213) (.node (some 2004) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 424) (.node (some 638) (.node (some 1135) (.node
  (some 1918) .nil .nil) .nil) (.node (some 1521) .nil .nil)) (.node (some 935) (.node (some 1311)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 96) (.node
  (some 163) (.node (some 285) (.node (some 495) (.node (some 1004) (.node (some 1778) .nil .nil)
  .nil) (.node (some 1384) .nil .nil)) (.node (some 736) (.node (some 1190) (.node (some 1999)
  .nil .nil) .nil) (.node (some 1591) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1900) .nil .nil) .nil) (.node (some 1457) .nil .nil)) (.node (some 893)
  (.node (some 1287) (.node (some 2074) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 230) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some 1846) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 811) (.node (some 1233) (.node (some 2048)
  .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 438) (.node (some 678) (.node
  (some 1143) (.node (some 1935) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954)
  (.node (some 1322) (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node
  (some 61) (.node (some 90) (.node (some 147) (.node (some 265) (.node (some 484) (.node (some
  1000) (.node (some 1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil)
  .nil)) (.node (some 729) (.node (some 1180) (.node (some 1979) .nil .nil) .nil) (.node (some
  1563) .nil .nil))) (.node (some 383) (.node (some 594) (.node (some 1088) (.node (some 1898)
  .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 878) (.node (some 1281) (.node
  (some 2065) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 204) (.node (some
  332) (.node (some 539) (.node (some 1039) (.node (some 1831) .nil .nil) .nil) (.node (some 1405)
  .nil .nil)) (.node (some 803) (.node (some 1219) (.node (some 2036) .nil .nil) .nil) (.node
  (some 1625) .nil .nil))) (.node (some 436) (.node (some 670) (.node (some 1142) (.node (some
  1933) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 942) (.node (some 1317)
  (.node (some 2109) .nil .nil) .nil) (.node (some 1728) .nil .nil))))) (.node (some 128) (.node
  (some 194) (.node (some 299) (.node (some 504) (.node (some 1019) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1394) .nil .nil)) (.node (some 739) (.node (some 1208) (.node (some 2003)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 402) (.node (some 606) (.node
  (some 1109) (.node (some 1907) .nil .nil) .nil) (.node (some 1489) .nil .nil)) (.node (some 903)
  (.node (some 1294) (.node (some 2091) .nil .nil) .nil) (.node (some 1695) .nil .nil)))) (.node
  (some 247) (.node (some 351) (.node (some 571) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1422) .nil .nil)) (.node (some 837) (.node (some 1248) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node (some 469) (.node (some 690) (.node
  (some 1154) (.node (some 1967) .nil .nil) .nil) (.node (some 1546) .nil .nil)) (.node (some 970)
  (.node (some 1350) (.node (some 2118) .nil .nil) .nil) (.node (some 1750) .nil .nil)))))))))
  (.node (some 14) (.node (some 23) (.node (some 21) (.node (some 33) (.node (some 73) (.node
  (some 137) (.node (some 251) (.node (some 476) (.node (some 982) (.node (some 1754) .nil .nil)
  .nil) (.node (some 1361) (.node (some 2124) .nil .nil) .nil)) (.node (some 690) (.node (some
  1156) (.node (some 1972) .nil .nil) .nil) (.node (some 1549) .nil .nil))) (.node (some 351)
  (.node (some 583) (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some 1431) .nil
  .nil)) (.node (some 849) (.node (some 1248) (.node (some 2052) .nil .nil) .nil) (.node (some
  1647) .nil .nil)))) (.node (some 190) (.node (some 299) (.node (some 516) (.node (some 1022)
  (.node (some 1789) .nil .nil) .nil) (.node (some 1398) .nil .nil)) (.node (some 751) (.node
  (some 1206) (.node (some 2003) .nil .nil) .nil) (.node (some 1604) .nil .nil))) (.node (some
  414) (.node (some 618) (.node (some 1121) (.node (some 1912) .nil .nil) .nil) (.node (some 1501)
  .nil .nil)) (.node (some 915) (.node (some 1295) (.node (some 2095) .nil .nil) .nil) (.node
  (some 1707) .nil .nil))))) (.node (some 90) (.node (some 147) (.node (some 277) (.node (some
  484) (.node (some 1000) (.node (some 1776) .nil .nil) .nil) (.node (some 1368) (.node (some
  2134) .nil .nil) .nil)) (.node (some 729) (.node (some 1190) (.node (some 1981) .nil .nil) .nil)
  (.node (some 1571) .nil .nil))) (.node (some 387) (.node (some 594) (.node (some 1088) (.node
  (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 882) (.node (some 1287)
  (.node (some 2065) .nil .nil) .nil) (.node (some 1674) .nil .nil)))) (.node (some 210) (.node
  (some 341) (.node (some 548) (.node (some 1050) (.node (some 1843) .nil .nil) .nil) (.node (some
  1409) .nil .nil)) (.node (some 811) (.node (some 1226) (.node (some 2048) .nil .nil) .nil)
  (.node (some 1637) .nil .nil))) (.node (some 438) (.node (some 678) (.node (some 1143) (.node
  (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 949) (.node (some 1322)
  (.node (some 2108) .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 41) (.node
  (some 80) (.node (some 142) (.node (some 261) (.node (some 482) (.node (some 993) (.node (some
  1764) .nil .nil) .nil) (.node (some 1363) (.node (some 2131) .nil .nil) .nil)) (.node (some 717)
  (.node (some 1176) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node
  (some 379) (.node (some 586) (.node (some 1086) (.node (some 1878) .nil .nil) .nil) (.node (some
  1436) .nil .nil)) (.node (some 878) (.node (some 1261) (.node (some 2061) .nil .nil) .nil)
  (.node (some 1673) .nil .nil)))) (.node (some 204) (.node (some 312) (.node (some 535) (.node
  (some 1032) (.node (some 1811) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 783)
  (.node (some 1219) (.node (some 2016) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node
  (some 427) (.node (some 650) (.node (some 1135) (.node (some 1922) .nil .nil) .nil) (.node (some
  1521) .nil .nil)) (.node (some 937) (.node (some 1309) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1724) .nil .nil))))) (.node (some 108) (.node (some 175) (.node (some 289) (.node
  (some 495) (.node (some 1016) (.node (some 1778) .nil .nil) .nil) (.node (some 1394) .nil .nil))
  (.node (some 736) (.node (some 1191) (.node (some 1996) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 397) (.node (some 605) (.node (some 1097) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1469) .nil .nil)) (.node (some 893) (.node (some 1294) (.node (some 2086)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 242) (.node (some 346) (.node
  (some 551) (.node (some 1053) (.node (some 1850) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 817) (.node (some 1237) (.node (some 2050) .nil .nil) .nil) (.node (some 1639) .nil
  .nil))) (.node (some 449) (.node (some 684) (.node (some 1154) (.node (some 1947) .nil .nil)
  .nil) (.node (some 1536) .nil .nil)) (.node (some 954) (.node (some 1330) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1741) .nil .nil))))))) (.node (some 24) (.node (some 33) (.node
  (some 76) (.node (some 137) (.node (some 260) (.node (some 476) (.node (some 993) (.node (some
  1759) .nil .nil) .nil) (.node (some 1361) (.node (some 2127) .nil .nil) .nil)) (.node (some 701)
  (.node (some 1172) (.node (some 1972) .nil .nil) .nil) (.node (some 1554) .nil .nil))) (.node
  (some 363) (.node (some 586) (.node (some 1070) (.node (some 1862) .nil .nil) .nil) (.node (some
  1431) .nil .nil)) (.node (some 865) (.node (some 1248) (.node (some 2057) .nil .nil) .nil)
  (.node (some 1656) .nil .nil)))) (.node (some 194) (.node (some 299) (.node (some 532) (.node
  (some 1032) (.node (some 1795) .nil .nil) .nil) (.node (some 1400) .nil .nil)) (.node (some 767)
  (.node (some 1209) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil .nil))) (.node
  (some 429) (.node (some 634) (.node (some 1135) (.node (some 1918) .nil .nil) .nil) (.node (some
  1517) .nil .nil)) (.node (some 931) (.node (some 1311) (.node (some 2101) .nil .nil) .nil)
  (.node (some 1723) .nil .nil))))) (.node (some 92) (.node (some 159) (.node (some 289) (.node
  (some 495) (.node (some 1000) (.node (some 1775) .nil .nil) .nil) (.node (some 1380) .nil .nil))
  (.node (some 734) (.node (some 1190) (.node (some 1997) .nil .nil) .nil) (.node (some 1587) .nil
  .nil))) (.node (some 397) (.node (some 601) (.node (some 1097) (.node (some 1900) .nil .nil)
  .nil) (.node (some 1453) .nil .nil)) (.node (some 893) (.node (some 1287) (.node (some 2070)
  .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node (some 226) (.node (some 341) (.node
  (some 548) (.node (some 1048) (.node (some 1846) .nil .nil) .nil) (.node (some 1413) .nil .nil))
  (.node (some 811) (.node (some 1232) (.node (some 2046) .nil .nil) .nil) (.node (some 1635) .nil
  .nil))) (.node (some 438) (.node (some 678) (.node (some 1143) (.node (some 1933) .nil .nil)
  .nil) (.node (some 1535) .nil .nil)) (.node (some 954) (.node (some 1322) (.node (some 2112)
  .nil .nil) .nil) (.node (some 1731) .nil .nil)))))) (.node (some 57) (.node (some 90) (.node
  (some 147) (.node (some 261) (.node (some 484) (.node (some 999) (.node (some 1764) .nil .nil)
  .nil) (.node (some 1368) (.node (some 2134) .nil .nil) .nil)) (.node (some 729) (.node (some
  1180) (.node (some 1979) .nil .nil) .nil) (.node (some 1563) .nil .nil))) (.node (some 383)
  (.node (some 594) (.node (some 1085) (.node (some 1894) .nil .nil) .nil) (.node (some 1449) .nil
  .nil)) (.node (some 878) (.node (some 1277) (.node (some 2065) .nil .nil) .nil) (.node (some
  1671) .nil .nil)))) (.node (some 204) (.node (some 328) (.node (some 539) (.node (some 1035)
  (.node (some 1827) .nil .nil) .nil) (.node (some 1405) .nil .nil)) (.node (some 799) (.node
  (some 1219) (.node (some 2032) .nil .nil) .nil) (.node (some 1621) .nil .nil))) (.node (some
  432) (.node (some 666) (.node (some 1138) (.node (some 1930) .nil .nil) .nil) (.node (some 1525)
  .nil .nil)) (.node (some 942) (.node (some 1313) (.node (some 2105) .nil .nil) .nil) (.node
  (some 1724) .nil .nil))))) (.node (some 124) (.node (some 191) (.node (some 295) (.node (some
  500) (.node (some 1018) (.node (some 1789) .nil .nil) .nil) (.node (some 1394) .nil .nil))
  (.node (some 736) (.node (some 1208) (.node (some 1999) .nil .nil) .nil) (.node (some 1602) .nil
  .nil))) (.node (some 398) (.node (some 605) (.node (some 1105) (.node (some 1907) .nil .nil)
  .nil) (.node (some 1485) .nil .nil)) (.node (some 899) (.node (some 1294) (.node (some 2091)
  .nil .nil) .nil) (.node (some 1691) .nil .nil)))) (.node (some 247) (.node (some 351) (.node
  (some 567) (.node (some 1060) (.node (some 1861) .nil .nil) .nil) (.node (some 1418) .nil .nil))
  (.node (some 833) (.node (some 1244) (.node (some 2052) .nil .nil) .nil) (.node (some 1647) .nil
  .nil))) (.node (some 465) (.node (some 690) (.node (some 1154) (.node (some 1963) .nil .nil)
  .nil) (.node (some 1551) .nil .nil)) (.node (some 966) (.node (some 1346) (.node (some 2118)
  .nil .nil) .nil) (.node (some 1754) .nil .nil)))))))) (.node (some 19) (.node (some 23) (.node
  (some 33) (.node (some 80) (.node (some 133) (.node (some 252) (.node (some 476) (.node (some
  990) (.node (some 1754) .nil .nil) .nil) (.node (some 1361) (.node (some 2131) .nil .nil) .nil))
  (.node (some 693) (.node (some 1164) (.node (some 1972) .nil .nil) .nil) (.node (some 1551) .nil
  .nil))) (.node (some 355) (.node (some 586) (.node (some 1062) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1427) .nil .nil)) (.node (some 857) (.node (some 1248) (.node (some 2059)
  .nil .nil) .nil) (.node (some 1648) .nil .nil)))) (.node (some 194) (.node (some 299) (.node
  (some 524) (.node (some 1026) (.node (some 1789) .nil .nil) .nil) (.node (some 1400) .nil .nil))
  (.node (some 759) (.node (some 1208) (.node (some 2003) .nil .nil) .nil) (.node (some 1609) .nil
  .nil))) (.node (some 422) (.node (some 626) (.node (some 1129) (.node (some 1920) .nil .nil)
  .nil) (.node (some 1509) .nil .nil)) (.node (some 923) (.node (some 1303) (.node (some 2096)
  .nil .nil) .nil) (.node (some 1715) .nil .nil))))) (.node (some 90) (.node (some 151) (.node
  (some 285) (.node (some 491) (.node (some 1000) (.node (some 1774) .nil .nil) .nil) (.node (some
  1372) (.node (some 2135) .nil .nil) .nil)) (.node (some 729) (.node (some 1190) (.node (some
  1989) .nil .nil) .nil) (.node (some 1579) .nil .nil))) (.node (some 389) (.node (some 594)
  (.node (some 1096) (.node (some 1900) .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node
  (some 890) (.node (some 1287) (.node (some 2065) .nil .nil) .nil) (.node (some 1682) .nil
  .nil)))) (.node (some 218) (.node (some 337) (.node (some 548) (.node (some 1046) (.node (some
  1850) .nil .nil) .nil) (.node (some 1409) .nil .nil)) (.node (some 807) (.node (some 1234)
  (.node (some 2044) .nil .nil) .nil) (.node (some 1633) .nil .nil))) (.node (some 438) (.node
  (some 674) (.node (some 1143) (.node (some 1933) .nil .nil) .nil) (.node (some 1535) .nil .nil))
  (.node (some 954) (.node (some 1322) (.node (some 2110) .nil .nil) .nil) (.node (some 1731) .nil
  .nil)))))) (.node (some 49) (.node (some 83) (.node (some 147) (.node (some 261) (.node (some
  484) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1368) (.node (some 2134)
  .nil .nil) .nil)) (.node (some 725) (.node (some 1178) (.node (some 1979) .nil .nil) .nil)
  (.node (some 1563) .nil .nil))) (.node (some 387) (.node (some 592) (.node (some 1084) (.node
  (some 1886) .nil .nil) .nil) (.node (some 1444) .nil .nil)) (.node (some 878) (.node (some 1269)
  (.node (some 2061) .nil .nil) .nil) (.node (some 1669) .nil .nil)))) (.node (some 204) (.node
  (some 320) (.node (some 537) (.node (some 1032) (.node (some 1819) .nil .nil) .nil) (.node (some
  1407) .nil .nil)) (.node (some 791) (.node (some 1219) (.node (some 2024) .nil .nil) .nil)
  (.node (some 1613) .nil .nil))) (.node (some 429) (.node (some 658) (.node (some 1135) (.node
  (some 1922) .nil .nil) .nil) (.node (some 1523) .nil .nil)) (.node (some 938) (.node (some 1311)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 116) (.node
  (some 183) (.node (some 289) (.node (some 495) (.node (some 1022) (.node (some 1786) .nil .nil)
  .nil) (.node (some 1390) .nil .nil)) (.node (some 736) (.node (some 1199) (.node (some 1999)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1907) .nil .nil) .nil) (.node (some 1477) .nil .nil)) (.node (some 893)
  (.node (some 1294) (.node (some 2095) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 251) (.node (some 351) (.node (some 559) (.node (some 1060) (.node (some 1853) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 825) (.node (some 1237) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node (some 457) (.node (some 690) (.node
  (some 1154) (.node (some 1955) .nil .nil) .nil) (.node (some 1544) .nil .nil)) (.node (some 958)
  (.node (some 1338) (.node (some 2118) .nil .nil) .nil) (.node (some 1749) .nil .nil)))))))
  (.node (some 32) (.node (some 33) (.node (some 78) (.node (some 137) (.node (some 261) (.node
  (some 476) (.node (some 993) (.node (some 1764) .nil .nil) .nil) (.node (some 1361) (.node (some
  2129) .nil .nil) .nil)) (.node (some 709) (.node (some 1180) (.node (some 1972) .nil .nil) .nil)
  (.node (some 1562) .nil .nil))) (.node (some 371) (.node (some 586) (.node (some 1078) (.node
  (some 1870) .nil .nil) .nil) (.node (some 1431) .nil .nil)) (.node (some 873) (.node (some 1253)
  (.node (some 2058) .nil .nil) .nil) (.node (some 1664) .nil .nil)))) (.node (some 201) (.node
  (some 304) (.node (some 539) (.node (some 1032) (.node (some 1803) .nil .nil) .nil) (.node (some
  1400) .nil .nil)) (.node (some 775) (.node (some 1217) (.node (some 2008) .nil .nil) .nil)
  (.node (some 1609) .nil .nil))) (.node (some 425) (.node (some 642) (.node (some 1135) (.node
  (some 1919) .nil .nil) .nil) (.node (some 1525) .nil .nil)) (.node (some 939) (.node (some 1307)
  (.node (some 2101) .nil .nil) .nil) (.node (some 1724) .nil .nil))))) (.node (some 100) (.node
  (some 167) (.node (some 285) (.node (some 495) (.node (some 1008) (.node (some 1778) .nil .nil)
  .nil) (.node (some 1388) .nil .nil)) (.node (some 736) (.node (some 1190) (.node (some 1995)
  .nil .nil) .nil) (.node (some 1595) .nil .nil))) (.node (some 397) (.node (some 605) (.node
  (some 1097) (.node (some 1903) .nil .nil) .nil) (.node (some 1461) .nil .nil)) (.node (some 893)
  (.node (some 1287) (.node (some 2078) .nil .nil) .nil) (.node (some 1685) .nil .nil)))) (.node
  (some 234) (.node (some 341) (.node (some 548) (.node (some 1050) (.node (some 1848) .nil .nil)
  .nil) (.node (some 1413) .nil .nil)) (.node (some 811) (.node (some 1233) (.node (some 2048)
  .nil .nil) .nil) (.node (some 1637) .nil .nil))) (.node (some 441) (.node (some 678) (.node
  (some 1147) (.node (some 1939) .nil .nil) .nil) (.node (some 1535) .nil .nil)) (.node (some 954)
  (.node (some 1322) (.node (some 2115) .nil .nil) .nil) (.node (some 1733) .nil .nil)))))) (.node
  (some 65) (.node (some 90) (.node (some 147) (.node (some 269) (.node (some 484) (.node (some
  1000) (.node (some 1768) .nil .nil) .nil) (.node (some 1368) (.node (some 2134) .nil .nil)
  .nil)) (.node (some 729) (.node (some 1182) (.node (some 1979) .nil .nil) .nil) (.node (some
  1563) .nil .nil))) (.node (some 385) (.node (some 594) (.node (some 1088) (.node (some 1900)
  .nil .nil) .nil) (.node (some 1449) .nil .nil)) (.node (some 878) (.node (some 1285) (.node
  (some 2065) .nil .nil) .nil) (.node (some 1673) .nil .nil)))) (.node (some 204) (.node (some
  336) (.node (some 542) (.node (some 1043) (.node (some 1835) .nil .nil) .nil) (.node (some 1406)
  .nil .nil)) (.node (some 807) (.node (some 1219) (.node (some 2040) .nil .nil) .nil) (.node
  (some 1629) .nil .nil))) (.node (some 438) (.node (some 674) (.node (some 1143) (.node (some
  1933) .nil .nil) .nil) (.node (some 1527) .nil .nil)) (.node (some 942) (.node (some 1321)
  (.node (some 2112) .nil .nil) .nil) (.node (some 1731) .nil .nil))))) (.node (some 132) (.node
  (some 189) (.node (some 299) (.node (some 508) (.node (some 1022) (.node (some 1789) .nil .nil)
  .nil) (.node (some 1394) .nil .nil)) (.node (some 743) (.node (some 1204) (.node (some 2003)
  .nil .nil) .nil) (.node (some 1602) .nil .nil))) (.node (some 406) (.node (some 610) (.node
  (some 1113) (.node (some 1907) .nil .nil) .nil) (.node (some 1493) .nil .nil)) (.node (some 907)
  (.node (some 1294) (.node (some 2093) .nil .nil) .nil) (.node (some 1699) .nil .nil)))) (.node
  (some 249) (.node (some 351) (.node (some 575) (.node (some 1060) (.node (some 1861) .nil .nil)
  .nil) (.node (some 1426) .nil .nil)) (.node (some 841) (.node (some 1248) (.node (some 2052)
  .nil .nil) .nil) (.node (some 1647) .nil .nil))) (.node (some 473) (.node (some 690) (.node
  (some 1154) (.node (some 1971) .nil .nil) .nil) (.node (some 1547) .nil .nil)) (.node (some 974)
  (.node (some 1354) (.node (some 2118) .nil .nil) .nil) (.node (some 1750) .nil .nil))))))))))))

set_option maxRecDepth 100000 in
theorem rcT_ok : rcT.holds 0 phiTable = true := by decide +kernel

theorem phiTable_length : phiTable.length = 5200 := by decide +kernel

/-- `rc` with its pc map read from the trie: the same map (`rc_eq`),
for the kernel's evaluation only. -/
def rcF : RMap :=
  { keepW := rc.keepW, keepL := rc.keepL, φ := fun p => (rcT.idx 5200 p).getD 2137 }

theorem rc_eq : rc = rcF := by
  show RMap.mk rc.keepW rc.keepL rc.φ = _
  unfold rcF
  congr 1
  funext p
  rw [Tr.idx_eq rcT_ok phiTable_length]
  rfl

theorem phi0 : rc.φ 0 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem respects_ok : respects rc CallsFdg.prog = true := by
  rw [CallsFdg.prog_eq]; decide +kernel

/-- `simOK`'s test at one concrete pc, over the literals. -/
def simAt (p : Nat) : Bool :=
  match progRL[p]? with
  | some ins => stutterOK rc p ins || matchOK rc CallsFdg.progL p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_simAt (lo n : Nat)
    (h : seqAll (fun p ins => stutterOK rc p ins || matchOK rc CallsFdg.progL p ins) lo
      ((progRL.drop lo).take n) = true) : (List.range' lo n).all simAt = true :=
  all_range'_seq (L := progRL)
    (f := fun p ins => stutterOK rc p ins || matchOK rc CallsFdg.progL p ins)
    (fun p a hc => by simp only [simAt, hc]) (fun p hc => by simp only [simAt, hc]) h

/-- A chunk: down the list, the pc map read from its trie. -/
macro "sim_chunk" : tactic =>
  `(tactic| (refine all_simAt _ _ ?_; simp only [rc_eq]; decide +kernel))

set_option maxRecDepth 100000 in
theorem sim_chunk0 : (List.range' 0 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk1 : (List.range' 100 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk2 : (List.range' 200 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk3 : (List.range' 300 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk4 : (List.range' 400 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk5 : (List.range' 500 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk6 : (List.range' 600 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk7 : (List.range' 700 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk8 : (List.range' 800 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk9 : (List.range' 900 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk10 : (List.range' 1000 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk11 : (List.range' 1100 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk12 : (List.range' 1200 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk13 : (List.range' 1300 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk14 : (List.range' 1400 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk15 : (List.range' 1500 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk16 : (List.range' 1600 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk17 : (List.range' 1700 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk18 : (List.range' 1800 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk19 : (List.range' 1900 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk20 : (List.range' 2000 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk21 : (List.range' 2100 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk22 : (List.range' 2200 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk23 : (List.range' 2300 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk24 : (List.range' 2400 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk25 : (List.range' 2500 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk26 : (List.range' 2600 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk27 : (List.range' 2700 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk28 : (List.range' 2800 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk29 : (List.range' 2900 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk30 : (List.range' 3000 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk31 : (List.range' 3100 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk32 : (List.range' 3200 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk33 : (List.range' 3300 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk34 : (List.range' 3400 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk35 : (List.range' 3500 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk36 : (List.range' 3600 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk37 : (List.range' 3700 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk38 : (List.range' 3800 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk39 : (List.range' 3900 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk40 : (List.range' 4000 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk41 : (List.range' 4100 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk42 : (List.range' 4200 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk43 : (List.range' 4300 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk44 : (List.range' 4400 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk45 : (List.range' 4500 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk46 : (List.range' 4600 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk47 : (List.range' 4700 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk48 : (List.range' 4800 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk49 : (List.range' 4900 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk50 : (List.range' 5000 100).all simAt = true := by sim_chunk
set_option maxRecDepth 100000 in
theorem sim_chunk51 : (List.range' 5100 100).all simAt = true := by sim_chunk

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rc progR CallsFdg.prog = true := by
  rw [progR_eq, CallsFdg.prog_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 5200 := by
    have := List.mem_range.1 hp
    rw [progRL_length] at this
    exact this
  show simAt p = true
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 sim_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 sim_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 sim_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 sim_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 sim_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 sim_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 sim_chunk6 p (hmem 600 100 (by omega) (by omega))
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 sim_chunk7 p (hmem 700 100 (by omega) (by omega))
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 sim_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 sim_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 sim_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 sim_chunk11 p (hmem 1100 100 (by omega) (by omega))
  by_cases h12 : p < 1300
  · exact List.all_eq_true.1 sim_chunk12 p (hmem 1200 100 (by omega) (by omega))
  by_cases h13 : p < 1400
  · exact List.all_eq_true.1 sim_chunk13 p (hmem 1300 100 (by omega) (by omega))
  by_cases h14 : p < 1500
  · exact List.all_eq_true.1 sim_chunk14 p (hmem 1400 100 (by omega) (by omega))
  by_cases h15 : p < 1600
  · exact List.all_eq_true.1 sim_chunk15 p (hmem 1500 100 (by omega) (by omega))
  by_cases h16 : p < 1700
  · exact List.all_eq_true.1 sim_chunk16 p (hmem 1600 100 (by omega) (by omega))
  by_cases h17 : p < 1800
  · exact List.all_eq_true.1 sim_chunk17 p (hmem 1700 100 (by omega) (by omega))
  by_cases h18 : p < 1900
  · exact List.all_eq_true.1 sim_chunk18 p (hmem 1800 100 (by omega) (by omega))
  by_cases h19 : p < 2000
  · exact List.all_eq_true.1 sim_chunk19 p (hmem 1900 100 (by omega) (by omega))
  by_cases h20 : p < 2100
  · exact List.all_eq_true.1 sim_chunk20 p (hmem 2000 100 (by omega) (by omega))
  by_cases h21 : p < 2200
  · exact List.all_eq_true.1 sim_chunk21 p (hmem 2100 100 (by omega) (by omega))
  by_cases h22 : p < 2300
  · exact List.all_eq_true.1 sim_chunk22 p (hmem 2200 100 (by omega) (by omega))
  by_cases h23 : p < 2400
  · exact List.all_eq_true.1 sim_chunk23 p (hmem 2300 100 (by omega) (by omega))
  by_cases h24 : p < 2500
  · exact List.all_eq_true.1 sim_chunk24 p (hmem 2400 100 (by omega) (by omega))
  by_cases h25 : p < 2600
  · exact List.all_eq_true.1 sim_chunk25 p (hmem 2500 100 (by omega) (by omega))
  by_cases h26 : p < 2700
  · exact List.all_eq_true.1 sim_chunk26 p (hmem 2600 100 (by omega) (by omega))
  by_cases h27 : p < 2800
  · exact List.all_eq_true.1 sim_chunk27 p (hmem 2700 100 (by omega) (by omega))
  by_cases h28 : p < 2900
  · exact List.all_eq_true.1 sim_chunk28 p (hmem 2800 100 (by omega) (by omega))
  by_cases h29 : p < 3000
  · exact List.all_eq_true.1 sim_chunk29 p (hmem 2900 100 (by omega) (by omega))
  by_cases h30 : p < 3100
  · exact List.all_eq_true.1 sim_chunk30 p (hmem 3000 100 (by omega) (by omega))
  by_cases h31 : p < 3200
  · exact List.all_eq_true.1 sim_chunk31 p (hmem 3100 100 (by omega) (by omega))
  by_cases h32 : p < 3300
  · exact List.all_eq_true.1 sim_chunk32 p (hmem 3200 100 (by omega) (by omega))
  by_cases h33 : p < 3400
  · exact List.all_eq_true.1 sim_chunk33 p (hmem 3300 100 (by omega) (by omega))
  by_cases h34 : p < 3500
  · exact List.all_eq_true.1 sim_chunk34 p (hmem 3400 100 (by omega) (by omega))
  by_cases h35 : p < 3600
  · exact List.all_eq_true.1 sim_chunk35 p (hmem 3500 100 (by omega) (by omega))
  by_cases h36 : p < 3700
  · exact List.all_eq_true.1 sim_chunk36 p (hmem 3600 100 (by omega) (by omega))
  by_cases h37 : p < 3800
  · exact List.all_eq_true.1 sim_chunk37 p (hmem 3700 100 (by omega) (by omega))
  by_cases h38 : p < 3900
  · exact List.all_eq_true.1 sim_chunk38 p (hmem 3800 100 (by omega) (by omega))
  by_cases h39 : p < 4000
  · exact List.all_eq_true.1 sim_chunk39 p (hmem 3900 100 (by omega) (by omega))
  by_cases h40 : p < 4100
  · exact List.all_eq_true.1 sim_chunk40 p (hmem 4000 100 (by omega) (by omega))
  by_cases h41 : p < 4200
  · exact List.all_eq_true.1 sim_chunk41 p (hmem 4100 100 (by omega) (by omega))
  by_cases h42 : p < 4300
  · exact List.all_eq_true.1 sim_chunk42 p (hmem 4200 100 (by omega) (by omega))
  by_cases h43 : p < 4400
  · exact List.all_eq_true.1 sim_chunk43 p (hmem 4300 100 (by omega) (by omega))
  by_cases h44 : p < 4500
  · exact List.all_eq_true.1 sim_chunk44 p (hmem 4400 100 (by omega) (by omega))
  by_cases h45 : p < 4600
  · exact List.all_eq_true.1 sim_chunk45 p (hmem 4500 100 (by omega) (by omega))
  by_cases h46 : p < 4700
  · exact List.all_eq_true.1 sim_chunk46 p (hmem 4600 100 (by omega) (by omega))
  by_cases h47 : p < 4800
  · exact List.all_eq_true.1 sim_chunk47 p (hmem 4700 100 (by omega) (by omega))
  by_cases h48 : p < 4900
  · exact List.all_eq_true.1 sim_chunk48 p (hmem 4800 100 (by omega) (by omega))
  by_cases h49 : p < 5000
  · exact List.all_eq_true.1 sim_chunk49 p (hmem 4900 100 (by omega) (by omega))
  by_cases h50 : p < 5100
  · exact List.all_eq_true.1 sim_chunk50 p (hmem 5000 100 (by omega) (by omega))
  exact List.all_eq_true.1 sim_chunk51 p (hmem 5100 100 (by omega) (by omega))

end Files.CallsFdgC
