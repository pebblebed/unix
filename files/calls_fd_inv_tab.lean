-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fd_tab

/-!
# files/calls_fd_inv_tab.lean

The joined program of files/calls_fd.lean with the adaptive lock's
real bodies (PLAN.md, grain c18), and its refinement to the same
program over the lock's specification, by files/fd_inv.lean's
method (HACKING.md, recipe 9).

`progR` is files/calls_fd.lean's `test` over `acquire` and
`release`, the bodies concurrency/adaptive.lean proves and the C
calls; files/calls_fd.lean's `prog` is the same test over
`absAcquire` and `absRelease`. The two statements have one shape,
so the pc map is files/fd_inv.lean's `phiOf` walking them, each lock
body mapped by concurrency/adaptive_spec.lean's tables and every other
instruction one to one; it is printed here as a literal (`phiR`, the
`#guard` keeps the two together). The projection `rc` keeps every
word and every local but the lock's private ones
(adaptive_spec.lean's `privateWords` and `privateLocals`), none of
which the joined program's own text names.

Both programs are literals (`progR_eq` here, files/calls_fd_tab.lean's
`prog_eq`), and `simOK` is checked a hundred pcs at a time, each its
own kernel evaluation (HACKING.md, "Traps": the compiled program
unfolded at every pc passes 6 GB). It was run by evaluation before
anything was stated of it, and passed at every pc as first written:
the lock's real bodies stutter or match at the seventeen sections in
the arms as at fd.lean's own.
-/

set_option warningAsError true

namespace Files.CallsFdC
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The joined program with the lock's real bodies, as the C has it. -/
def progR : List Instr := compile (CallsFd.test acquire release) 0

set_option maxRecDepth 100000 in
/-- The same, as a literal. -/
def progRL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 4107,   -- 2
      .choose "again" (.lit 2),   -- 3
      .br (.ne (.var "again") (.lit 0)) 1422,   -- 4
      .choose "kind" (.lit 5),   -- 5
      .br (.eq (.var "kind") (.lit 0)) 664,   -- 6
      .assign "op" (.lit 6),   -- 7
      .br (.ne (.var "tab") (.lit 0)) 663,   -- 8
      .assign "fdt" (.var "tab"),   -- 9
      .choose "fd" (.lit 1025),   -- 10
      .choose "which" (.lit 6),   -- 11
      .br (.eq (.var "which") (.lit 0)) 126,   -- 12
      .assign "f" (.sym "NULL" 0),   -- 13
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 91,   -- 14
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
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 54
      .br (.ne (.var "f") (.sym "NULL" 0)) 58,   -- 55
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 56
      .jmp 58,   -- 57
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 58
      .load "w" (Ref.at "waiters" (.var "l")),   -- 59
      .br (.eq (.var "w") (.lit 0)) 63,   -- 60
      .jmp 90,   -- 61
      .jmp 63,   -- 62
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 63
      .prim "preempt_disable",   -- 64
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 65
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 66
      .br (.ne (.var "sv") (.var "tk")) 71,   -- 67
      .prim "pause",   -- 68
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 69
      .jmp 67,   -- 70
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 71
      .br (.eq (.var "cnt") (.lit 0)) 75,   -- 72
      .assign "more" (.lit 0),   -- 73
      .jmp 85,   -- 74
      .choose "t" (.lit 5),   -- 75
      .load "m" (Ref.at "onts" (.var "t")),   -- 76
      .br (.ne (.var "m") (.var "l")) 81,   -- 77
      .choose "t" (.lit 5),   -- 78
      .load "m" (Ref.at "onts" (.var "t")),   -- 79
      .jmp 77,   -- 80
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 81
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 82
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 83
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 84
      .br (.eq (.var "more") (.lit 0)) 88,   -- 85
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 86
      .jmp 88,   -- 87
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 88
      .prim "preempt_enable",   -- 89
      .jmp 91,   -- 90
      .assign "pf" (.var "f"),   -- 91
      .br (.eq (.var "f") (.sym "NULL" 0)) 95,   -- 92
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 93
      .jmp 125,   -- 94
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 95
      .br (.ne (.var "pa") (.lit 0)) 99,   -- 96
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 97
      .jmp 115,   -- 98
      .load "cok" (Ref.at "achk" (.var "f")),   -- 99
      .br (.eq (.var "cok") (.lit 0)) 103,   -- 100
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 101
      .jmp 115,   -- 102
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 103
      .br (.ne (.var "ps") (.lit 0)) 107,   -- 104
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 105
      .jmp 107,   -- 106
      .assign "acqU" (.var "acq"),   -- 107
      .assign "relU" (.var "rel"),   -- 108
      .assign "used" (.add (.var "used") (.lit 1)),   -- 109
      .load "cr" (Ref.at "ause" (.var "f")),   -- 110
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 111
      .br (.ne (.var "ps") (.lit 0)) 115,   -- 112
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 113
      .jmp 115,   -- 114
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 115
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 116
      .br (.ne (.var "sn") (.var "ov")) 121,   -- 117
      .assign "ov" (.var "sn"),   -- 118
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 119
      .jmp 117,   -- 120
      .assign "pf" (.lit 0),   -- 121
      .assign "g_" (.lit 0),   -- 122
      .assign "g_" (.lit 0),   -- 123
      .assign "g_" (.lit 0),   -- 124
      .jmp 662,   -- 125
      .br (.eq (.var "which") (.lit 1)) 240,   -- 126
      .assign "f" (.sym "NULL" 0),   -- 127
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 205,   -- 128
      .assign "l" (.var "fdt"),   -- 129
      .assign "me" .cpu,   -- 130
      .load "self" (Ref.at "current" (.var "me")),   -- 131
      .br .tt 168,   -- 132
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 133
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 137,   -- 134
      .jmp 168,   -- 135
      .jmp 137,   -- 136
      .load "st" (Ref.at "state" (.var "old")),   -- 137
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 141,   -- 138
      .prim "pause",   -- 139
      .jmp 167,   -- 140
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 141
      .prim "preempt_disable",   -- 142
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 143
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 144
      .br (.ne (.var "sv") (.var "tk")) 149,   -- 145
      .prim "pause",   -- 146
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 147
      .jmp 145,   -- 148
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 149
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 150
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 156,   -- 151
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 152
      .prim "preempt_enable",   -- 153
      .jmp 168,   -- 154
      .jmp 167,   -- 155
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 156
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 157
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 158
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 159
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 160
      .load "st2" (Ref.at "state" (.var "self")),   -- 161
      .br (.eq (.var "st2") (.lit 0)) 166,   -- 162
      .prim "pause",   -- 163
      .load "st2" (Ref.at "state" (.var "self")),   -- 164
      .jmp 162,   -- 165
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 166
      .jmp 132,   -- 167
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 168
      .br (.ne (.var "f") (.sym "NULL" 0)) 172,   -- 169
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 170
      .jmp 172,   -- 171
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 172
      .load "w" (Ref.at "waiters" (.var "l")),   -- 173
      .br (.eq (.var "w") (.lit 0)) 177,   -- 174
      .jmp 204,   -- 175
      .jmp 177,   -- 176
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 177
      .prim "preempt_disable",   -- 178
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 179
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 180
      .br (.ne (.var "sv") (.var "tk")) 185,   -- 181
      .prim "pause",   -- 182
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 183
      .jmp 181,   -- 184
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 185
      .br (.eq (.var "cnt") (.lit 0)) 189,   -- 186
      .assign "more" (.lit 0),   -- 187
      .jmp 199,   -- 188
      .choose "t" (.lit 5),   -- 189
      .load "m" (Ref.at "onts" (.var "t")),   -- 190
      .br (.ne (.var "m") (.var "l")) 195,   -- 191
      .choose "t" (.lit 5),   -- 192
      .load "m" (Ref.at "onts" (.var "t")),   -- 193
      .jmp 191,   -- 194
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 195
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 196
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 197
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 198
      .br (.eq (.var "more") (.lit 0)) 202,   -- 199
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 200
      .jmp 202,   -- 201
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 202
      .prim "preempt_enable",   -- 203
      .jmp 205,   -- 204
      .assign "pf" (.var "f"),   -- 205
      .br (.eq (.var "f") (.sym "NULL" 0)) 209,   -- 206
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 207
      .jmp 239,   -- 208
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 209
      .br (.ne (.var "pa") (.lit 0)) 213,   -- 210
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 211
      .jmp 229,   -- 212
      .load "cok" (Ref.at "achk" (.var "f")),   -- 213
      .br (.eq (.var "cok") (.lit 0)) 217,   -- 214
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 215
      .jmp 229,   -- 216
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 217
      .br (.ne (.var "ps") (.lit 0)) 221,   -- 218
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 219
      .jmp 221,   -- 220
      .assign "acqU" (.var "acq"),   -- 221
      .assign "relU" (.var "rel"),   -- 222
      .assign "used" (.add (.var "used") (.lit 1)),   -- 223
      .load "cr" (Ref.at "ause" (.var "f")),   -- 224
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 225
      .br (.ne (.var "ps") (.lit 0)) 229,   -- 226
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 227
      .jmp 229,   -- 228
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 229
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 230
      .br (.ne (.var "sn") (.var "ov")) 235,   -- 231
      .assign "ov" (.var "sn"),   -- 232
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 233
      .jmp 231,   -- 234
      .assign "pf" (.lit 0),   -- 235
      .assign "g_" (.lit 0),   -- 236
      .assign "g_" (.lit 0),   -- 237
      .assign "g_" (.lit 0),   -- 238
      .jmp 662,   -- 239
      .br (.eq (.var "which") (.lit 2)) 354,   -- 240
      .assign "f" (.sym "NULL" 0),   -- 241
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 319,   -- 242
      .assign "l" (.var "fdt"),   -- 243
      .assign "me" .cpu,   -- 244
      .load "self" (Ref.at "current" (.var "me")),   -- 245
      .br .tt 282,   -- 246
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 247
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 251,   -- 248
      .jmp 282,   -- 249
      .jmp 251,   -- 250
      .load "st" (Ref.at "state" (.var "old")),   -- 251
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 255,   -- 252
      .prim "pause",   -- 253
      .jmp 281,   -- 254
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 255
      .prim "preempt_disable",   -- 256
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 257
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 258
      .br (.ne (.var "sv") (.var "tk")) 263,   -- 259
      .prim "pause",   -- 260
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 261
      .jmp 259,   -- 262
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 263
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 264
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 270,   -- 265
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 266
      .prim "preempt_enable",   -- 267
      .jmp 282,   -- 268
      .jmp 281,   -- 269
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 270
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 271
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 272
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 273
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 274
      .load "st2" (Ref.at "state" (.var "self")),   -- 275
      .br (.eq (.var "st2") (.lit 0)) 280,   -- 276
      .prim "pause",   -- 277
      .load "st2" (Ref.at "state" (.var "self")),   -- 278
      .jmp 276,   -- 279
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 280
      .jmp 246,   -- 281
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 282
      .br (.ne (.var "f") (.sym "NULL" 0)) 286,   -- 283
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 284
      .jmp 286,   -- 285
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 286
      .load "w" (Ref.at "waiters" (.var "l")),   -- 287
      .br (.eq (.var "w") (.lit 0)) 291,   -- 288
      .jmp 318,   -- 289
      .jmp 291,   -- 290
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 291
      .prim "preempt_disable",   -- 292
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 293
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 294
      .br (.ne (.var "sv") (.var "tk")) 299,   -- 295
      .prim "pause",   -- 296
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 297
      .jmp 295,   -- 298
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 299
      .br (.eq (.var "cnt") (.lit 0)) 303,   -- 300
      .assign "more" (.lit 0),   -- 301
      .jmp 313,   -- 302
      .choose "t" (.lit 5),   -- 303
      .load "m" (Ref.at "onts" (.var "t")),   -- 304
      .br (.ne (.var "m") (.var "l")) 309,   -- 305
      .choose "t" (.lit 5),   -- 306
      .load "m" (Ref.at "onts" (.var "t")),   -- 307
      .jmp 305,   -- 308
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 309
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 310
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 311
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 312
      .br (.eq (.var "more") (.lit 0)) 316,   -- 313
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 314
      .jmp 316,   -- 315
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 316
      .prim "preempt_enable",   -- 317
      .jmp 319,   -- 318
      .assign "pf" (.var "f"),   -- 319
      .br (.eq (.var "f") (.sym "NULL" 0)) 323,   -- 320
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 321
      .jmp 353,   -- 322
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 323
      .br (.ne (.var "pa") (.lit 0)) 327,   -- 324
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 325
      .jmp 343,   -- 326
      .load "cok" (Ref.at "achk" (.var "f")),   -- 327
      .br (.eq (.var "cok") (.lit 0)) 331,   -- 328
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 329
      .jmp 343,   -- 330
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 331
      .br (.ne (.var "ps") (.lit 0)) 335,   -- 332
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 333
      .jmp 335,   -- 334
      .assign "acqU" (.var "acq"),   -- 335
      .assign "relU" (.var "rel"),   -- 336
      .assign "used" (.add (.var "used") (.lit 1)),   -- 337
      .load "cr" (Ref.at "ause" (.var "f")),   -- 338
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 339
      .br (.ne (.var "ps") (.lit 0)) 343,   -- 340
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 341
      .jmp 343,   -- 342
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 343
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 344
      .br (.ne (.var "sn") (.var "ov")) 349,   -- 345
      .assign "ov" (.var "sn"),   -- 346
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 347
      .jmp 345,   -- 348
      .assign "pf" (.lit 0),   -- 349
      .assign "g_" (.lit 0),   -- 350
      .assign "g_" (.lit 0),   -- 351
      .assign "g_" (.lit 0),   -- 352
      .jmp 662,   -- 353
      .br (.eq (.var "which") (.lit 3)) 468,   -- 354
      .assign "f" (.sym "NULL" 0),   -- 355
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 433,   -- 356
      .assign "l" (.var "fdt"),   -- 357
      .assign "me" .cpu,   -- 358
      .load "self" (Ref.at "current" (.var "me")),   -- 359
      .br .tt 396,   -- 360
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 361
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 365,   -- 362
      .jmp 396,   -- 363
      .jmp 365,   -- 364
      .load "st" (Ref.at "state" (.var "old")),   -- 365
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 369,   -- 366
      .prim "pause",   -- 367
      .jmp 395,   -- 368
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 369
      .prim "preempt_disable",   -- 370
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 371
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 372
      .br (.ne (.var "sv") (.var "tk")) 377,   -- 373
      .prim "pause",   -- 374
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 375
      .jmp 373,   -- 376
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 377
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 378
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 384,   -- 379
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 380
      .prim "preempt_enable",   -- 381
      .jmp 396,   -- 382
      .jmp 395,   -- 383
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 384
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 385
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 386
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 387
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 388
      .load "st2" (Ref.at "state" (.var "self")),   -- 389
      .br (.eq (.var "st2") (.lit 0)) 394,   -- 390
      .prim "pause",   -- 391
      .load "st2" (Ref.at "state" (.var "self")),   -- 392
      .jmp 390,   -- 393
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 394
      .jmp 360,   -- 395
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 396
      .br (.ne (.var "f") (.sym "NULL" 0)) 400,   -- 397
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 398
      .jmp 400,   -- 399
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 400
      .load "w" (Ref.at "waiters" (.var "l")),   -- 401
      .br (.eq (.var "w") (.lit 0)) 405,   -- 402
      .jmp 432,   -- 403
      .jmp 405,   -- 404
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 405
      .prim "preempt_disable",   -- 406
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 407
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 408
      .br (.ne (.var "sv") (.var "tk")) 413,   -- 409
      .prim "pause",   -- 410
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 411
      .jmp 409,   -- 412
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 413
      .br (.eq (.var "cnt") (.lit 0)) 417,   -- 414
      .assign "more" (.lit 0),   -- 415
      .jmp 427,   -- 416
      .choose "t" (.lit 5),   -- 417
      .load "m" (Ref.at "onts" (.var "t")),   -- 418
      .br (.ne (.var "m") (.var "l")) 423,   -- 419
      .choose "t" (.lit 5),   -- 420
      .load "m" (Ref.at "onts" (.var "t")),   -- 421
      .jmp 419,   -- 422
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 423
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 424
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 425
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 426
      .br (.eq (.var "more") (.lit 0)) 430,   -- 427
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 428
      .jmp 430,   -- 429
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 430
      .prim "preempt_enable",   -- 431
      .jmp 433,   -- 432
      .assign "pf" (.var "f"),   -- 433
      .br (.eq (.var "f") (.sym "NULL" 0)) 437,   -- 434
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 435
      .jmp 467,   -- 436
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 437
      .br (.ne (.var "pa") (.lit 0)) 441,   -- 438
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 439
      .jmp 457,   -- 440
      .load "cok" (Ref.at "achk" (.var "f")),   -- 441
      .br (.eq (.var "cok") (.lit 0)) 445,   -- 442
      .assign "cr" (.sym "ERR(ESPIPE)" 18446744073709551587),   -- 443
      .jmp 457,   -- 444
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 445
      .br (.ne (.var "ps") (.lit 0)) 449,   -- 446
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 447
      .jmp 449,   -- 448
      .assign "acqU" (.var "acq"),   -- 449
      .assign "relU" (.var "rel"),   -- 450
      .assign "used" (.add (.var "used") (.lit 1)),   -- 451
      .load "cr" (Ref.at "ause" (.var "f")),   -- 452
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 453
      .br (.ne (.var "ps") (.lit 0)) 457,   -- 454
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 455
      .jmp 457,   -- 456
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 457
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 458
      .br (.ne (.var "sn") (.var "ov")) 463,   -- 459
      .assign "ov" (.var "sn"),   -- 460
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 461
      .jmp 459,   -- 462
      .assign "pf" (.lit 0),   -- 463
      .assign "g_" (.lit 0),   -- 464
      .assign "g_" (.lit 0),   -- 465
      .assign "g_" (.lit 0),   -- 466
      .jmp 662,   -- 467
      .br (.eq (.var "which") (.lit 4)) 564,   -- 468
      .assign "f" (.sym "NULL" 0),   -- 469
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 547,   -- 470
      .assign "l" (.var "fdt"),   -- 471
      .assign "me" .cpu,   -- 472
      .load "self" (Ref.at "current" (.var "me")),   -- 473
      .br .tt 510,   -- 474
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 475
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 479,   -- 476
      .jmp 510,   -- 477
      .jmp 479,   -- 478
      .load "st" (Ref.at "state" (.var "old")),   -- 479
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 483,   -- 480
      .prim "pause",   -- 481
      .jmp 509,   -- 482
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 483
      .prim "preempt_disable",   -- 484
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 485
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 486
      .br (.ne (.var "sv") (.var "tk")) 491,   -- 487
      .prim "pause",   -- 488
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 489
      .jmp 487,   -- 490
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 491
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 492
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 498,   -- 493
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 494
      .prim "preempt_enable",   -- 495
      .jmp 510,   -- 496
      .jmp 509,   -- 497
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 498
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 499
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 500
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 501
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 502
      .load "st2" (Ref.at "state" (.var "self")),   -- 503
      .br (.eq (.var "st2") (.lit 0)) 508,   -- 504
      .prim "pause",   -- 505
      .load "st2" (Ref.at "state" (.var "self")),   -- 506
      .jmp 504,   -- 507
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 508
      .jmp 474,   -- 509
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 510
      .br (.ne (.var "f") (.sym "NULL" 0)) 514,   -- 511
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 512
      .jmp 514,   -- 513
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 514
      .load "w" (Ref.at "waiters" (.var "l")),   -- 515
      .br (.eq (.var "w") (.lit 0)) 519,   -- 516
      .jmp 546,   -- 517
      .jmp 519,   -- 518
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 519
      .prim "preempt_disable",   -- 520
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 521
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 522
      .br (.ne (.var "sv") (.var "tk")) 527,   -- 523
      .prim "pause",   -- 524
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 525
      .jmp 523,   -- 526
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 527
      .br (.eq (.var "cnt") (.lit 0)) 531,   -- 528
      .assign "more" (.lit 0),   -- 529
      .jmp 541,   -- 530
      .choose "t" (.lit 5),   -- 531
      .load "m" (Ref.at "onts" (.var "t")),   -- 532
      .br (.ne (.var "m") (.var "l")) 537,   -- 533
      .choose "t" (.lit 5),   -- 534
      .load "m" (Ref.at "onts" (.var "t")),   -- 535
      .jmp 533,   -- 536
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 537
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 538
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 539
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 540
      .br (.eq (.var "more") (.lit 0)) 544,   -- 541
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 542
      .jmp 544,   -- 543
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 544
      .prim "preempt_enable",   -- 545
      .jmp 547,   -- 546
      .assign "pf" (.var "f"),   -- 547
      .br (.eq (.var "f") (.sym "NULL" 0)) 551,   -- 548
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 549
      .jmp 563,   -- 550
      .assign "used" (.add (.var "used") (.lit 1)),   -- 551
      .load "cr" (Ref.at "ause" (.var "f")),   -- 552
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 553
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 554
      .br (.ne (.var "sn") (.var "ov")) 559,   -- 555
      .assign "ov" (.var "sn"),   -- 556
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 557
      .jmp 555,   -- 558
      .assign "pf" (.lit 0),   -- 559
      .assign "g_" (.lit 0),   -- 560
      .assign "g_" (.lit 0),   -- 561
      .assign "g_" (.lit 0),   -- 562
      .jmp 662,   -- 563
      .assign "f" (.sym "NULL" 0),   -- 564
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 642,   -- 565
      .assign "l" (.var "fdt"),   -- 566
      .assign "me" .cpu,   -- 567
      .load "self" (Ref.at "current" (.var "me")),   -- 568
      .br .tt 605,   -- 569
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 570
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 574,   -- 571
      .jmp 605,   -- 572
      .jmp 574,   -- 573
      .load "st" (Ref.at "state" (.var "old")),   -- 574
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 578,   -- 575
      .prim "pause",   -- 576
      .jmp 604,   -- 577
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 578
      .prim "preempt_disable",   -- 579
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 580
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 581
      .br (.ne (.var "sv") (.var "tk")) 586,   -- 582
      .prim "pause",   -- 583
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 584
      .jmp 582,   -- 585
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 586
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 587
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 593,   -- 588
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 589
      .prim "preempt_enable",   -- 590
      .jmp 605,   -- 591
      .jmp 604,   -- 592
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 593
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 594
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 595
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 596
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 597
      .load "st2" (Ref.at "state" (.var "self")),   -- 598
      .br (.eq (.var "st2") (.lit 0)) 603,   -- 599
      .prim "pause",   -- 600
      .load "st2" (Ref.at "state" (.var "self")),   -- 601
      .jmp 599,   -- 602
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 603
      .jmp 569,   -- 604
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 605
      .br (.ne (.var "f") (.sym "NULL" 0)) 609,   -- 606
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 607
      .jmp 609,   -- 608
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 609
      .load "w" (Ref.at "waiters" (.var "l")),   -- 610
      .br (.eq (.var "w") (.lit 0)) 614,   -- 611
      .jmp 641,   -- 612
      .jmp 614,   -- 613
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 614
      .prim "preempt_disable",   -- 615
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 616
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 617
      .br (.ne (.var "sv") (.var "tk")) 622,   -- 618
      .prim "pause",   -- 619
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 620
      .jmp 618,   -- 621
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 622
      .br (.eq (.var "cnt") (.lit 0)) 626,   -- 623
      .assign "more" (.lit 0),   -- 624
      .jmp 636,   -- 625
      .choose "t" (.lit 5),   -- 626
      .load "m" (Ref.at "onts" (.var "t")),   -- 627
      .br (.ne (.var "m") (.var "l")) 632,   -- 628
      .choose "t" (.lit 5),   -- 629
      .load "m" (Ref.at "onts" (.var "t")),   -- 630
      .jmp 628,   -- 631
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 632
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 633
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 634
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 635
      .br (.eq (.var "more") (.lit 0)) 639,   -- 636
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 637
      .jmp 639,   -- 638
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 639
      .prim "preempt_enable",   -- 640
      .jmp 642,   -- 641
      .assign "pf" (.var "f"),   -- 642
      .br (.eq (.var "f") (.sym "NULL" 0)) 646,   -- 643
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 644
      .jmp 662,   -- 645
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 646
      .br (.ne (.var "pa") (.lit 0)) 650,   -- 647
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 648
      .jmp 652,   -- 649
      .assign "used" (.add (.var "used") (.lit 1)),   -- 650
      .load "cr" (Ref.at "ause" (.var "f")),   -- 651
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 652
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 653
      .br (.ne (.var "sn") (.var "ov")) 658,   -- 654
      .assign "ov" (.var "sn"),   -- 655
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 656
      .jmp 654,   -- 657
      .assign "pf" (.lit 0),   -- 658
      .assign "g_" (.lit 0),   -- 659
      .assign "g_" (.lit 0),   -- 660
      .assign "g_" (.lit 0),   -- 661
      .jmp 663,   -- 662
      .jmp 1420,   -- 663
      .br (.eq (.var "kind") (.lit 1)) 763,   -- 664
      .assign "op" (.lit 7),   -- 665
      .br (.ne (.var "tab") (.lit 0)) 762,   -- 666
      .assign "fdt" (.var "tab"),   -- 667
      .choose "fd" (.lit 1025),   -- 668
      .assign "fdt" (.var "tab"),   -- 669
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 673,   -- 670
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 671
      .jmp 761,   -- 672
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 673
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 759,   -- 674
      .assign "l" (.var "fdt"),   -- 675
      .assign "me" .cpu,   -- 676
      .load "self" (Ref.at "current" (.var "me")),   -- 677
      .br .tt 714,   -- 678
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 679
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 683,   -- 680
      .jmp 714,   -- 681
      .jmp 683,   -- 682
      .load "st" (Ref.at "state" (.var "old")),   -- 683
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 687,   -- 684
      .prim "pause",   -- 685
      .jmp 713,   -- 686
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 687
      .prim "preempt_disable",   -- 688
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 689
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 690
      .br (.ne (.var "sv") (.var "tk")) 695,   -- 691
      .prim "pause",   -- 692
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 693
      .jmp 691,   -- 694
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 695
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 696
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 702,   -- 697
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 698
      .prim "preempt_enable",   -- 699
      .jmp 714,   -- 700
      .jmp 713,   -- 701
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 702
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 703
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 704
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 705
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 706
      .load "st2" (Ref.at "state" (.var "self")),   -- 707
      .br (.eq (.var "st2") (.lit 0)) 712,   -- 708
      .prim "pause",   -- 709
      .load "st2" (Ref.at "state" (.var "self")),   -- 710
      .jmp 708,   -- 711
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 712
      .jmp 678,   -- 713
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 714
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 715
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 716
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 717
      .load "w" (Ref.at "waiters" (.var "l")),   -- 718
      .br (.eq (.var "w") (.lit 0)) 722,   -- 719
      .jmp 749,   -- 720
      .jmp 722,   -- 721
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 722
      .prim "preempt_disable",   -- 723
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 724
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 725
      .br (.ne (.var "sv") (.var "tk")) 730,   -- 726
      .prim "pause",   -- 727
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 728
      .jmp 726,   -- 729
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 730
      .br (.eq (.var "cnt") (.lit 0)) 734,   -- 731
      .assign "more" (.lit 0),   -- 732
      .jmp 744,   -- 733
      .choose "t" (.lit 5),   -- 734
      .load "m" (Ref.at "onts" (.var "t")),   -- 735
      .br (.ne (.var "m") (.var "l")) 740,   -- 736
      .choose "t" (.lit 5),   -- 737
      .load "m" (Ref.at "onts" (.var "t")),   -- 738
      .jmp 736,   -- 739
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 740
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 741
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 742
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 743
      .br (.eq (.var "more") (.lit 0)) 747,   -- 744
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 745
      .jmp 747,   -- 746
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 747
      .prim "preempt_enable",   -- 748
      .br (.ne (.var "f") (.sym "NULL" 0)) 758,   -- 749
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 750
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 751
      .br (.ne (.var "sn") (.var "ov")) 756,   -- 752
      .assign "ov" (.var "sn"),   -- 753
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 754
      .jmp 752,   -- 755
      .assign "r" (.lit 0),   -- 756
      .jmp 758,   -- 757
      .jmp 759,   -- 758
      .assign "cr" (.var "r"),   -- 759
      .assign "g_" (.lit 0),   -- 760
      .jmp 762,   -- 761
      .jmp 1420,   -- 762
      .br (.eq (.var "kind") (.lit 2)) 1041,   -- 763
      .choose "xo" (.lit 1025),   -- 764
      .choose "xn" (.lit 1025),   -- 765
      .br (.ne (.var "tab") (.lit 0)) 1040,   -- 766
      .assign "dt" (.var "tab"),   -- 767
      .br (.eq (.var "dt") (.sym "NULL" 0)) 771,   -- 768
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 769
      .jmp 1039,   -- 770
      .br (.eq (.var "xo") (.var "xn")) 869,   -- 771
      .assign "op" (.lit 6),   -- 772
      .assign "fdt" (.var "tab"),   -- 773
      .assign "fd" (.var "xo"),   -- 774
      .assign "f" (.sym "NULL" 0),   -- 775
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 853,   -- 776
      .assign "l" (.var "fdt"),   -- 777
      .assign "me" .cpu,   -- 778
      .load "self" (Ref.at "current" (.var "me")),   -- 779
      .br .tt 816,   -- 780
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 781
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 785,   -- 782
      .jmp 816,   -- 783
      .jmp 785,   -- 784
      .load "st" (Ref.at "state" (.var "old")),   -- 785
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 789,   -- 786
      .prim "pause",   -- 787
      .jmp 815,   -- 788
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 789
      .prim "preempt_disable",   -- 790
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 791
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 792
      .br (.ne (.var "sv") (.var "tk")) 797,   -- 793
      .prim "pause",   -- 794
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 795
      .jmp 793,   -- 796
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 797
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 798
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 804,   -- 799
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 800
      .prim "preempt_enable",   -- 801
      .jmp 816,   -- 802
      .jmp 815,   -- 803
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 804
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 805
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 806
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 807
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 808
      .load "st2" (Ref.at "state" (.var "self")),   -- 809
      .br (.eq (.var "st2") (.lit 0)) 814,   -- 810
      .prim "pause",   -- 811
      .load "st2" (Ref.at "state" (.var "self")),   -- 812
      .jmp 810,   -- 813
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 814
      .jmp 780,   -- 815
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 816
      .br (.ne (.var "f") (.sym "NULL" 0)) 820,   -- 817
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 818
      .jmp 820,   -- 819
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 820
      .load "w" (Ref.at "waiters" (.var "l")),   -- 821
      .br (.eq (.var "w") (.lit 0)) 825,   -- 822
      .jmp 852,   -- 823
      .jmp 825,   -- 824
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 825
      .prim "preempt_disable",   -- 826
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 827
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 828
      .br (.ne (.var "sv") (.var "tk")) 833,   -- 829
      .prim "pause",   -- 830
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 831
      .jmp 829,   -- 832
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 833
      .br (.eq (.var "cnt") (.lit 0)) 837,   -- 834
      .assign "more" (.lit 0),   -- 835
      .jmp 847,   -- 836
      .choose "t" (.lit 5),   -- 837
      .load "m" (Ref.at "onts" (.var "t")),   -- 838
      .br (.ne (.var "m") (.var "l")) 843,   -- 839
      .choose "t" (.lit 5),   -- 840
      .load "m" (Ref.at "onts" (.var "t")),   -- 841
      .jmp 839,   -- 842
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 843
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 844
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 845
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 846
      .br (.eq (.var "more") (.lit 0)) 850,   -- 847
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 848
      .jmp 850,   -- 849
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 850
      .prim "preempt_enable",   -- 851
      .jmp 853,   -- 852
      .assign "pf" (.var "f"),   -- 853
      .br (.eq (.var "f") (.sym "NULL" 0)) 857,   -- 854
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 855
      .jmp 868,   -- 856
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 857
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 858
      .br (.ne (.var "sn") (.var "ov")) 863,   -- 859
      .assign "ov" (.var "sn"),   -- 860
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 861
      .jmp 859,   -- 862
      .assign "pf" (.lit 0),   -- 863
      .assign "g_" (.lit 0),   -- 864
      .assign "g_" (.lit 0),   -- 865
      .assign "g_" (.lit 0),   -- 866
      .assign "cr" (.var "xn"),   -- 867
      .jmp 1039,   -- 868
      .assign "op" (.lit 8),   -- 869
      .assign "fdt" (.var "tab"),   -- 870
      .assign "oldfd" (.var "xo"),   -- 871
      .assign "newfd" (.var "xn"),   -- 872
      .choose "cloexec" (.lit 2),   -- 873
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 874
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 1037,   -- 875
      .assign "l" (.var "fdt"),   -- 876
      .assign "me" .cpu,   -- 877
      .load "self" (Ref.at "current" (.var "me")),   -- 878
      .br .tt 915,   -- 879
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 880
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 884,   -- 881
      .jmp 915,   -- 882
      .jmp 884,   -- 883
      .load "st" (Ref.at "state" (.var "old")),   -- 884
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 888,   -- 885
      .prim "pause",   -- 886
      .jmp 914,   -- 887
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 888
      .prim "preempt_disable",   -- 889
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 890
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 891
      .br (.ne (.var "sv") (.var "tk")) 896,   -- 892
      .prim "pause",   -- 893
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 894
      .jmp 892,   -- 895
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 896
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 897
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 903,   -- 898
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 899
      .prim "preempt_enable",   -- 900
      .jmp 915,   -- 901
      .jmp 914,   -- 902
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 903
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 904
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 905
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 906
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 907
      .load "st2" (Ref.at "state" (.var "self")),   -- 908
      .br (.eq (.var "st2") (.lit 0)) 913,   -- 909
      .prim "pause",   -- 910
      .load "st2" (Ref.at "state" (.var "self")),   -- 911
      .jmp 909,   -- 912
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 913
      .jmp 879,   -- 914
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 915
      .br (.eq (.var "f") (.sym "NULL" 0)) 951,   -- 916
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 917
      .load "w" (Ref.at "waiters" (.var "l")),   -- 918
      .br (.eq (.var "w") (.lit 0)) 922,   -- 919
      .jmp 949,   -- 920
      .jmp 922,   -- 921
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 922
      .prim "preempt_disable",   -- 923
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 924
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 925
      .br (.ne (.var "sv") (.var "tk")) 930,   -- 926
      .prim "pause",   -- 927
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 928
      .jmp 926,   -- 929
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 930
      .br (.eq (.var "cnt") (.lit 0)) 934,   -- 931
      .assign "more" (.lit 0),   -- 932
      .jmp 944,   -- 933
      .choose "t" (.lit 5),   -- 934
      .load "m" (Ref.at "onts" (.var "t")),   -- 935
      .br (.ne (.var "m") (.var "l")) 940,   -- 936
      .choose "t" (.lit 5),   -- 937
      .load "m" (Ref.at "onts" (.var "t")),   -- 938
      .jmp 936,   -- 939
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 940
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 941
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 942
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 943
      .br (.eq (.var "more") (.lit 0)) 947,   -- 944
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 945
      .jmp 947,   -- 946
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 947
      .prim "preempt_enable",   -- 948
      .jmp 1037,   -- 949
      .jmp 951,   -- 950
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 951
      .br (.ne (.var "rv") (.lit 0)) 988,   -- 952
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 953
      .load "w" (Ref.at "waiters" (.var "l")),   -- 954
      .br (.eq (.var "w") (.lit 0)) 958,   -- 955
      .jmp 985,   -- 956
      .jmp 958,   -- 957
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 958
      .prim "preempt_disable",   -- 959
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 960
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 961
      .br (.ne (.var "sv") (.var "tk")) 966,   -- 962
      .prim "pause",   -- 963
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 964
      .jmp 962,   -- 965
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 966
      .br (.eq (.var "cnt") (.lit 0)) 970,   -- 967
      .assign "more" (.lit 0),   -- 968
      .jmp 980,   -- 969
      .choose "t" (.lit 5),   -- 970
      .load "m" (Ref.at "onts" (.var "t")),   -- 971
      .br (.ne (.var "m") (.var "l")) 976,   -- 972
      .choose "t" (.lit 5),   -- 973
      .load "m" (Ref.at "onts" (.var "t")),   -- 974
      .jmp 972,   -- 975
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 976
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 977
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 978
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 979
      .br (.eq (.var "more") (.lit 0)) 983,   -- 980
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 981
      .jmp 983,   -- 982
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 983
      .prim "preempt_enable",   -- 984
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 985
      .jmp 1037,   -- 986
      .jmp 988,   -- 987
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 988
      .br (.ne (.var "of") (.var "f")) 993,   -- 989
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 990
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 991
      .jmp 994,   -- 992
      .assign "of" (.sym "NULL" 0),   -- 993
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 994
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 995
      .load "w" (Ref.at "waiters" (.var "l")),   -- 996
      .br (.eq (.var "w") (.lit 0)) 1000,   -- 997
      .jmp 1027,   -- 998
      .jmp 1000,   -- 999
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1000
      .prim "preempt_disable",   -- 1001
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1002
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1003
      .br (.ne (.var "sv") (.var "tk")) 1008,   -- 1004
      .prim "pause",   -- 1005
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1006
      .jmp 1004,   -- 1007
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1008
      .br (.eq (.var "cnt") (.lit 0)) 1012,   -- 1009
      .assign "more" (.lit 0),   -- 1010
      .jmp 1022,   -- 1011
      .choose "t" (.lit 5),   -- 1012
      .load "m" (Ref.at "onts" (.var "t")),   -- 1013
      .br (.ne (.var "m") (.var "l")) 1018,   -- 1014
      .choose "t" (.lit 5),   -- 1015
      .load "m" (Ref.at "onts" (.var "t")),   -- 1016
      .jmp 1014,   -- 1017
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1018
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1019
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1020
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1021
      .br (.eq (.var "more") (.lit 0)) 1025,   -- 1022
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1023
      .jmp 1025,   -- 1024
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1025
      .prim "preempt_enable",   -- 1026
      .br (.ne (.var "of") (.sym "NULL" 0)) 1035,   -- 1027
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 1028
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1029
      .br (.ne (.var "sn") (.var "ov")) 1034,   -- 1030
      .assign "ov" (.var "sn"),   -- 1031
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1032
      .jmp 1030,   -- 1033
      .jmp 1035,   -- 1034
      .assign "r" (.var "newfd"),   -- 1035
      .jmp 1037,   -- 1036
      .assign "cr" (.var "r"),   -- 1037
      .assign "g_" (.lit 0),   -- 1038
      .jmp 1040,   -- 1039
      .jmp 1420,   -- 1040
      .br (.eq (.var "kind") (.lit 3)) 1228,   -- 1041
      .choose "xo" (.lit 1025),   -- 1042
      .choose "xn" (.lit 1025),   -- 1043
      .choose "flags" (.lit 524289),   -- 1044
      .br (.ne (.var "tab") (.lit 0)) 1227,   -- 1045
      .assign "dt" (.var "tab"),   -- 1046
      .br (.eq (.var "dt") (.sym "NULL" 0)) 1050,   -- 1047
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1048
      .jmp 1226,   -- 1049
      .br (.eq (.var "xo") (.var "xn")) 1053,   -- 1050
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1051
      .jmp 1226,   -- 1052
      .br (.and (.ne (.var "flags") (.lit 0)) (.ne (.var "flags") (.sym "O_CLOEXEC" 524288))) 1056,   -- 1053
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1054
      .jmp 1226,   -- 1055
      .assign "op" (.lit 8),   -- 1056
      .assign "fdt" (.var "tab"),   -- 1057
      .assign "oldfd" (.var "xo"),   -- 1058
      .assign "newfd" (.var "xn"),   -- 1059
      .choose "cloexec" (.lit 2),   -- 1060
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1061
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 1224,   -- 1062
      .assign "l" (.var "fdt"),   -- 1063
      .assign "me" .cpu,   -- 1064
      .load "self" (Ref.at "current" (.var "me")),   -- 1065
      .br .tt 1102,   -- 1066
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1067
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1071,   -- 1068
      .jmp 1102,   -- 1069
      .jmp 1071,   -- 1070
      .load "st" (Ref.at "state" (.var "old")),   -- 1071
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1075,   -- 1072
      .prim "pause",   -- 1073
      .jmp 1101,   -- 1074
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1075
      .prim "preempt_disable",   -- 1076
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1077
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1078
      .br (.ne (.var "sv") (.var "tk")) 1083,   -- 1079
      .prim "pause",   -- 1080
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1081
      .jmp 1079,   -- 1082
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1083
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1084
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1090,   -- 1085
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1086
      .prim "preempt_enable",   -- 1087
      .jmp 1102,   -- 1088
      .jmp 1101,   -- 1089
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1090
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1091
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1092
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1093
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1094
      .load "st2" (Ref.at "state" (.var "self")),   -- 1095
      .br (.eq (.var "st2") (.lit 0)) 1100,   -- 1096
      .prim "pause",   -- 1097
      .load "st2" (Ref.at "state" (.var "self")),   -- 1098
      .jmp 1096,   -- 1099
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1100
      .jmp 1066,   -- 1101
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 1102
      .br (.eq (.var "f") (.sym "NULL" 0)) 1138,   -- 1103
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1104
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1105
      .br (.eq (.var "w") (.lit 0)) 1109,   -- 1106
      .jmp 1136,   -- 1107
      .jmp 1109,   -- 1108
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1109
      .prim "preempt_disable",   -- 1110
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1111
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1112
      .br (.ne (.var "sv") (.var "tk")) 1117,   -- 1113
      .prim "pause",   -- 1114
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1115
      .jmp 1113,   -- 1116
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1117
      .br (.eq (.var "cnt") (.lit 0)) 1121,   -- 1118
      .assign "more" (.lit 0),   -- 1119
      .jmp 1131,   -- 1120
      .choose "t" (.lit 5),   -- 1121
      .load "m" (Ref.at "onts" (.var "t")),   -- 1122
      .br (.ne (.var "m") (.var "l")) 1127,   -- 1123
      .choose "t" (.lit 5),   -- 1124
      .load "m" (Ref.at "onts" (.var "t")),   -- 1125
      .jmp 1123,   -- 1126
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1127
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1128
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1129
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1130
      .br (.eq (.var "more") (.lit 0)) 1134,   -- 1131
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1132
      .jmp 1134,   -- 1133
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1134
      .prim "preempt_enable",   -- 1135
      .jmp 1224,   -- 1136
      .jmp 1138,   -- 1137
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1138
      .br (.ne (.var "rv") (.lit 0)) 1175,   -- 1139
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1140
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1141
      .br (.eq (.var "w") (.lit 0)) 1145,   -- 1142
      .jmp 1172,   -- 1143
      .jmp 1145,   -- 1144
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1145
      .prim "preempt_disable",   -- 1146
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1147
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1148
      .br (.ne (.var "sv") (.var "tk")) 1153,   -- 1149
      .prim "pause",   -- 1150
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1151
      .jmp 1149,   -- 1152
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1153
      .br (.eq (.var "cnt") (.lit 0)) 1157,   -- 1154
      .assign "more" (.lit 0),   -- 1155
      .jmp 1167,   -- 1156
      .choose "t" (.lit 5),   -- 1157
      .load "m" (Ref.at "onts" (.var "t")),   -- 1158
      .br (.ne (.var "m") (.var "l")) 1163,   -- 1159
      .choose "t" (.lit 5),   -- 1160
      .load "m" (Ref.at "onts" (.var "t")),   -- 1161
      .jmp 1159,   -- 1162
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1163
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1164
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1165
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1166
      .br (.eq (.var "more") (.lit 0)) 1170,   -- 1167
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1168
      .jmp 1170,   -- 1169
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1170
      .prim "preempt_enable",   -- 1171
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 1172
      .jmp 1224,   -- 1173
      .jmp 1175,   -- 1174
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1175
      .br (.ne (.var "of") (.var "f")) 1180,   -- 1176
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1177
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 1178
      .jmp 1181,   -- 1179
      .assign "of" (.sym "NULL" 0),   -- 1180
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 1181
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1182
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1183
      .br (.eq (.var "w") (.lit 0)) 1187,   -- 1184
      .jmp 1214,   -- 1185
      .jmp 1187,   -- 1186
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1187
      .prim "preempt_disable",   -- 1188
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1189
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1190
      .br (.ne (.var "sv") (.var "tk")) 1195,   -- 1191
      .prim "pause",   -- 1192
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1193
      .jmp 1191,   -- 1194
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1195
      .br (.eq (.var "cnt") (.lit 0)) 1199,   -- 1196
      .assign "more" (.lit 0),   -- 1197
      .jmp 1209,   -- 1198
      .choose "t" (.lit 5),   -- 1199
      .load "m" (Ref.at "onts" (.var "t")),   -- 1200
      .br (.ne (.var "m") (.var "l")) 1205,   -- 1201
      .choose "t" (.lit 5),   -- 1202
      .load "m" (Ref.at "onts" (.var "t")),   -- 1203
      .jmp 1201,   -- 1204
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1205
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1206
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1207
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1208
      .br (.eq (.var "more") (.lit 0)) 1212,   -- 1209
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1210
      .jmp 1212,   -- 1211
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1212
      .prim "preempt_enable",   -- 1213
      .br (.ne (.var "of") (.sym "NULL" 0)) 1222,   -- 1214
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 1215
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1216
      .br (.ne (.var "sn") (.var "ov")) 1221,   -- 1217
      .assign "ov" (.var "sn"),   -- 1218
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1219
      .jmp 1217,   -- 1220
      .jmp 1222,   -- 1221
      .assign "r" (.var "newfd"),   -- 1222
      .jmp 1224,   -- 1223
      .assign "cr" (.var "r"),   -- 1224
      .assign "g_" (.lit 0),   -- 1225
      .jmp 1227,   -- 1226
      .jmp 1420,   -- 1227
      .br (.ne (.var "tab") (.lit 0)) 1420,   -- 1228
      .prim "(void)mode",   -- 1229
      .assign "ot" (.var "tab"),   -- 1230
      .br (.eq (.var "ot") (.sym "NULL" 0)) 1234,   -- 1231
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 1232
      .jmp 1419,   -- 1233
      .choose "v" (.lit 2),   -- 1234
      .choose "cr" (.lit 18446744073709551616),   -- 1235
      .br (.ne (.var "v") (.sym "NULL" 0)) 1413,   -- 1236
      .choose "cok" (.lit 2),   -- 1237
      .br (.ne (.var "cok") (.lit 0)) 1243,   -- 1238
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1239
      .assign "vputv" (.var "v"),   -- 1240
      .assign "cr" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 1241
      .jmp 1412,   -- 1242
      .choose "cok" (.lit 2),   -- 1243
      .br (.ne (.var "cok") (.lit 0)) 1249,   -- 1244
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1245
      .assign "vputv" (.var "v"),   -- 1246
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1247
      .jmp 1412,   -- 1248
      .choose "cok" (.lit 2),   -- 1249
      .br (.ne (.var "cok") (.lit 0)) 1255,   -- 1250
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1251
      .assign "vputv" (.var "v"),   -- 1252
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 1253
      .jmp 1412,   -- 1254
      .choose "cok" (.lit 2),   -- 1255
      .br (.ne (.var "cok") (.lit 0)) 1261,   -- 1256
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1257
      .assign "vputv" (.var "v"),   -- 1258
      .assign "cr" (.sym "ERR(EISDIR)" 18446744073709551595),   -- 1259
      .jmp 1412,   -- 1260
      .assign "ff" (.sym "NULL" 0),   -- 1261
      .assign "op" (.lit 5),   -- 1262
      .choose "nf" (.lit 3),   -- 1263
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1264
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1265
      .assign "cr" (.mul (.sym "ERR(ENFILE)" 18446744073709551593) (.sub (.lit 1) (.sub (.lit 1) (.var "ok")))),   -- 1266
      .br (.eq (.var "ok") (.lit 0)) 1270,   -- 1267
      .assign "ff" (.var "nf"),   -- 1268
      .jmp 1270,   -- 1269
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 1270
      .assign "vputv" (.var "v"),   -- 1271
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 1412,   -- 1272
      .assign "fdt" (.var "tab"),   -- 1273
      .assign "f" (.var "nf"),   -- 1274
      .choose "cloexec" (.lit 2),   -- 1275
      .choose "minfd" (.lit 1025),   -- 1276
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1277
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1395,   -- 1278
      .assign "l" (.var "fdt"),   -- 1279
      .assign "me" .cpu,   -- 1280
      .load "self" (Ref.at "current" (.var "me")),   -- 1281
      .br .tt 1318,   -- 1282
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1283
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1287,   -- 1284
      .jmp 1318,   -- 1285
      .jmp 1287,   -- 1286
      .load "st" (Ref.at "state" (.var "old")),   -- 1287
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1291,   -- 1288
      .prim "pause",   -- 1289
      .jmp 1317,   -- 1290
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1291
      .prim "preempt_disable",   -- 1292
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1293
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1294
      .br (.ne (.var "sv") (.var "tk")) 1299,   -- 1295
      .prim "pause",   -- 1296
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1297
      .jmp 1295,   -- 1298
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1299
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1300
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1306,   -- 1301
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1302
      .prim "preempt_enable",   -- 1303
      .jmp 1318,   -- 1304
      .jmp 1317,   -- 1305
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1306
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1307
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1308
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1309
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1310
      .load "st2" (Ref.at "state" (.var "self")),   -- 1311
      .br (.eq (.var "st2") (.lit 0)) 1316,   -- 1312
      .prim "pause",   -- 1313
      .load "st2" (Ref.at "state" (.var "self")),   -- 1314
      .jmp 1312,   -- 1315
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1316
      .jmp 1282,   -- 1317
      .assign "i" (.var "minfd"),   -- 1318
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1362,   -- 1319
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1320
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1321
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1360,   -- 1322
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1323
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1324
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1325
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1326
      .br (.eq (.var "w") (.lit 0)) 1330,   -- 1327
      .jmp 1357,   -- 1328
      .jmp 1330,   -- 1329
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1330
      .prim "preempt_disable",   -- 1331
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1332
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1333
      .br (.ne (.var "sv") (.var "tk")) 1338,   -- 1334
      .prim "pause",   -- 1335
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1336
      .jmp 1334,   -- 1337
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1338
      .br (.eq (.var "cnt") (.lit 0)) 1342,   -- 1339
      .assign "more" (.lit 0),   -- 1340
      .jmp 1352,   -- 1341
      .choose "t" (.lit 5),   -- 1342
      .load "m" (Ref.at "onts" (.var "t")),   -- 1343
      .br (.ne (.var "m") (.var "l")) 1348,   -- 1344
      .choose "t" (.lit 5),   -- 1345
      .load "m" (Ref.at "onts" (.var "t")),   -- 1346
      .jmp 1344,   -- 1347
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1348
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1349
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1350
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1351
      .br (.eq (.var "more") (.lit 0)) 1355,   -- 1352
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1353
      .jmp 1355,   -- 1354
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1355
      .prim "preempt_enable",   -- 1356
      .assign "r" (.var "i"),   -- 1357
      .jmp 1396,   -- 1358
      .jmp 1360,   -- 1359
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1360
      .jmp 1319,   -- 1361
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1362
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1363
      .br (.eq (.var "w") (.lit 0)) 1367,   -- 1364
      .jmp 1394,   -- 1365
      .jmp 1367,   -- 1366
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1367
      .prim "preempt_disable",   -- 1368
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1369
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1370
      .br (.ne (.var "sv") (.var "tk")) 1375,   -- 1371
      .prim "pause",   -- 1372
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1373
      .jmp 1371,   -- 1374
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1375
      .br (.eq (.var "cnt") (.lit 0)) 1379,   -- 1376
      .assign "more" (.lit 0),   -- 1377
      .jmp 1389,   -- 1378
      .choose "t" (.lit 5),   -- 1379
      .load "m" (Ref.at "onts" (.var "t")),   -- 1380
      .br (.ne (.var "m") (.var "l")) 1385,   -- 1381
      .choose "t" (.lit 5),   -- 1382
      .load "m" (Ref.at "onts" (.var "t")),   -- 1383
      .jmp 1381,   -- 1384
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1385
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1386
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1387
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1388
      .br (.eq (.var "more") (.lit 0)) 1392,   -- 1389
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1390
      .jmp 1392,   -- 1391
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1392
      .prim "preempt_enable",   -- 1393
      .jmp 1396,   -- 1394
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1395
      .assign "cr" (.var "r"),   -- 1396
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1411,   -- 1397
      .assign "pf" (.var "f"),   -- 1398
      .assign "g_" (.lit 0),   -- 1399
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1400
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1401
      .br (.ne (.var "sn") (.var "ov")) 1406,   -- 1402
      .assign "ov" (.var "sn"),   -- 1403
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1404
      .jmp 1402,   -- 1405
      .assign "pf" (.lit 0),   -- 1406
      .assign "g_" (.lit 0),   -- 1407
      .assign "g_" (.lit 0),   -- 1408
      .assign "g_" (.lit 0),   -- 1409
      .jmp 1411,   -- 1410
      .jmp 1412,   -- 1411
      .jmp 1419,   -- 1412
      .br (.eq (.var "cr") (.sym "ERR(ENOENT)" 18446744073709551614)) 1419,   -- 1413
      .choose "cok" (.lit 2),   -- 1414
      .br (.ne (.var "cok") (.lit 0)) 1418,   -- 1415
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 1416
      .jmp 1418,   -- 1417
      .jmp 1419,   -- 1418
      .jmp 1420,   -- 1419
      .choose "again" (.lit 2),   -- 1420
      .jmp 4,   -- 1421
      .choose "op" (.lit 13),   -- 1422
      .br (.eq (.var "op") (.lit 0)) 1436,   -- 1423
      .br (.eq (.var "tab") (.lit 0)) 1435,   -- 1424
      .choose "nt" (.lit 4),   -- 1425
      .br (.ne (.var "nt") (.lit 0)) 1433,   -- 1426
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 1427
      .br (.eq (.var "ok") (.lit 0)) 1431,   -- 1428
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 1429
      .jmp 1432,   -- 1430
      .assign "nt" (.lit 0),   -- 1431
      .jmp 1433,   -- 1432
      .assign "tab" (.var "nt"),   -- 1433
      .jmp 1435,   -- 1434
      .jmp 2725,   -- 1435
      .br (.eq (.var "op") (.lit 1)) 1540,   -- 1436
      .br (.ne (.var "tab") (.lit 0)) 1539,   -- 1437
      .assign "src" (.var "tab"),   -- 1438
      .choose "nt" (.lit 4),   -- 1439
      .br (.ne (.var "nt") (.lit 0)) 1447,   -- 1440
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 1441
      .br (.eq (.var "ok") (.lit 0)) 1445,   -- 1442
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 1443
      .jmp 1446,   -- 1444
      .assign "nt" (.lit 0),   -- 1445
      .jmp 1447,   -- 1446
      .br (.eq (.var "nt") (.sym "NULL" 0)) 1450,   -- 1447
      .jmp 1532,   -- 1448
      .jmp 1450,   -- 1449
      .assign "l" (.var "src"),   -- 1450
      .assign "me" .cpu,   -- 1451
      .load "self" (Ref.at "current" (.var "me")),   -- 1452
      .br .tt 1489,   -- 1453
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1454
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1458,   -- 1455
      .jmp 1489,   -- 1456
      .jmp 1458,   -- 1457
      .load "st" (Ref.at "state" (.var "old")),   -- 1458
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1462,   -- 1459
      .prim "pause",   -- 1460
      .jmp 1488,   -- 1461
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1462
      .prim "preempt_disable",   -- 1463
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1464
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1465
      .br (.ne (.var "sv") (.var "tk")) 1470,   -- 1466
      .prim "pause",   -- 1467
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1468
      .jmp 1466,   -- 1469
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1470
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1471
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1477,   -- 1472
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1473
      .prim "preempt_enable",   -- 1474
      .jmp 1489,   -- 1475
      .jmp 1488,   -- 1476
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1477
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1478
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1479
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1480
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1481
      .load "st2" (Ref.at "state" (.var "self")),   -- 1482
      .br (.eq (.var "st2") (.lit 0)) 1487,   -- 1483
      .prim "pause",   -- 1484
      .load "st2" (Ref.at "state" (.var "self")),   -- 1485
      .jmp 1483,   -- 1486
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1487
      .jmp 1453,   -- 1488
      .assign "i" (.lit 0),   -- 1489
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1500,   -- 1490
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1491
      .br (.ne (.var "f") (.sym "NULL" 0)) 1496,   -- 1492
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1493
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1494
      .jmp 1496,   -- 1495
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1496
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 1497
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1498
      .jmp 1490,   -- 1499
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1500
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1501
      .br (.eq (.var "w") (.lit 0)) 1505,   -- 1502
      .jmp 1532,   -- 1503
      .jmp 1505,   -- 1504
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1505
      .prim "preempt_disable",   -- 1506
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1507
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1508
      .br (.ne (.var "sv") (.var "tk")) 1513,   -- 1509
      .prim "pause",   -- 1510
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1511
      .jmp 1509,   -- 1512
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1513
      .br (.eq (.var "cnt") (.lit 0)) 1517,   -- 1514
      .assign "more" (.lit 0),   -- 1515
      .jmp 1527,   -- 1516
      .choose "t" (.lit 5),   -- 1517
      .load "m" (Ref.at "onts" (.var "t")),   -- 1518
      .br (.ne (.var "m") (.var "l")) 1523,   -- 1519
      .choose "t" (.lit 5),   -- 1520
      .load "m" (Ref.at "onts" (.var "t")),   -- 1521
      .jmp 1519,   -- 1522
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1523
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1524
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1525
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1526
      .br (.eq (.var "more") (.lit 0)) 1530,   -- 1527
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1528
      .jmp 1530,   -- 1529
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1530
      .prim "preempt_enable",   -- 1531
      .br (.ne (.var "nt") (.lit 0)) 1538,   -- 1532
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 1533
      .br (.ne (.var "bx") (.lit 0)) 1537,   -- 1534
      .assign "pt" (.var "nt"),   -- 1535
      .jmp 1537,   -- 1536
      .jmp 1538,   -- 1537
      .jmp 1539,   -- 1538
      .jmp 2725,   -- 1539
      .br (.eq (.var "op") (.lit 2)) 1550,   -- 1540
      .br (.ne (.var "tab") (.lit 0)) 1549,   -- 1541
      .assign "fdt" (.var "tab"),   -- 1542
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 1543
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 1544
      .br (.ne (.var "bx") (.lit 0)) 1548,   -- 1545
      .assign "pt" (.var "tab"),   -- 1546
      .jmp 1548,   -- 1547
      .jmp 1549,   -- 1548
      .jmp 2725,   -- 1549
      .br (.eq (.var "op") (.lit 3)) 1555,   -- 1550
      .br (.eq (.var "tab") (.lit 0)) 1554,   -- 1551
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 1552
      .jmp 1554,   -- 1553
      .jmp 2725,   -- 1554
      .br (.eq (.var "op") (.lit 4)) 1561,   -- 1555
      .br (.ne (.var "tab") (.lit 0)) 1560,   -- 1556
      .assign "pt" (.var "tab"),   -- 1557
      .assign "tab" (.lit 0),   -- 1558
      .jmp 1560,   -- 1559
      .jmp 2725,   -- 1560
      .br (.eq (.var "op") (.lit 5)) 1696,   -- 1561
      .br (.ne (.var "tab") (.lit 0)) 1695,   -- 1562
      .choose "nf" (.lit 3),   -- 1563
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1564
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1565
      .br (.eq (.var "ok") (.lit 0)) 1694,   -- 1566
      .assign "fdt" (.var "tab"),   -- 1567
      .assign "f" (.var "nf"),   -- 1568
      .choose "cloexec" (.lit 2),   -- 1569
      .choose "minfd" (.lit 1025),   -- 1570
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1571
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1689,   -- 1572
      .assign "l" (.var "fdt"),   -- 1573
      .assign "me" .cpu,   -- 1574
      .load "self" (Ref.at "current" (.var "me")),   -- 1575
      .br .tt 1612,   -- 1576
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1577
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1581,   -- 1578
      .jmp 1612,   -- 1579
      .jmp 1581,   -- 1580
      .load "st" (Ref.at "state" (.var "old")),   -- 1581
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1585,   -- 1582
      .prim "pause",   -- 1583
      .jmp 1611,   -- 1584
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1585
      .prim "preempt_disable",   -- 1586
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1587
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1588
      .br (.ne (.var "sv") (.var "tk")) 1593,   -- 1589
      .prim "pause",   -- 1590
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1591
      .jmp 1589,   -- 1592
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1593
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1594
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1600,   -- 1595
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1596
      .prim "preempt_enable",   -- 1597
      .jmp 1612,   -- 1598
      .jmp 1611,   -- 1599
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1600
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1601
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1602
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1603
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1604
      .load "st2" (Ref.at "state" (.var "self")),   -- 1605
      .br (.eq (.var "st2") (.lit 0)) 1610,   -- 1606
      .prim "pause",   -- 1607
      .load "st2" (Ref.at "state" (.var "self")),   -- 1608
      .jmp 1606,   -- 1609
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1610
      .jmp 1576,   -- 1611
      .assign "i" (.var "minfd"),   -- 1612
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1656,   -- 1613
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1614
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1615
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1654,   -- 1616
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1617
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1618
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1619
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1620
      .br (.eq (.var "w") (.lit 0)) 1624,   -- 1621
      .jmp 1651,   -- 1622
      .jmp 1624,   -- 1623
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1624
      .prim "preempt_disable",   -- 1625
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1626
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1627
      .br (.ne (.var "sv") (.var "tk")) 1632,   -- 1628
      .prim "pause",   -- 1629
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1630
      .jmp 1628,   -- 1631
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1632
      .br (.eq (.var "cnt") (.lit 0)) 1636,   -- 1633
      .assign "more" (.lit 0),   -- 1634
      .jmp 1646,   -- 1635
      .choose "t" (.lit 5),   -- 1636
      .load "m" (Ref.at "onts" (.var "t")),   -- 1637
      .br (.ne (.var "m") (.var "l")) 1642,   -- 1638
      .choose "t" (.lit 5),   -- 1639
      .load "m" (Ref.at "onts" (.var "t")),   -- 1640
      .jmp 1638,   -- 1641
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1642
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1643
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1644
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1645
      .br (.eq (.var "more") (.lit 0)) 1649,   -- 1646
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1647
      .jmp 1649,   -- 1648
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1649
      .prim "preempt_enable",   -- 1650
      .assign "r" (.var "i"),   -- 1651
      .jmp 1690,   -- 1652
      .jmp 1654,   -- 1653
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1654
      .jmp 1613,   -- 1655
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1656
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1657
      .br (.eq (.var "w") (.lit 0)) 1661,   -- 1658
      .jmp 1688,   -- 1659
      .jmp 1661,   -- 1660
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1661
      .prim "preempt_disable",   -- 1662
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1663
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1664
      .br (.ne (.var "sv") (.var "tk")) 1669,   -- 1665
      .prim "pause",   -- 1666
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1667
      .jmp 1665,   -- 1668
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1669
      .br (.eq (.var "cnt") (.lit 0)) 1673,   -- 1670
      .assign "more" (.lit 0),   -- 1671
      .jmp 1683,   -- 1672
      .choose "t" (.lit 5),   -- 1673
      .load "m" (Ref.at "onts" (.var "t")),   -- 1674
      .br (.ne (.var "m") (.var "l")) 1679,   -- 1675
      .choose "t" (.lit 5),   -- 1676
      .load "m" (Ref.at "onts" (.var "t")),   -- 1677
      .jmp 1675,   -- 1678
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1679
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1680
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1681
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1682
      .br (.eq (.var "more") (.lit 0)) 1686,   -- 1683
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1684
      .jmp 1686,   -- 1685
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1686
      .prim "preempt_enable",   -- 1687
      .jmp 1690,   -- 1688
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1689
      .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 1692,   -- 1690
      .jmp 1693,   -- 1691
      .assign "pf" (.var "f"),   -- 1692
      .jmp 1694,   -- 1693
      .jmp 1695,   -- 1694
      .jmp 2725,   -- 1695
      .br (.eq (.var "op") (.lit 6)) 1781,   -- 1696
      .br (.ne (.var "tab") (.lit 0)) 1780,   -- 1697
      .assign "fdt" (.var "tab"),   -- 1698
      .choose "fd" (.lit 1025),   -- 1699
      .assign "f" (.sym "NULL" 0),   -- 1700
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1778,   -- 1701
      .assign "l" (.var "fdt"),   -- 1702
      .assign "me" .cpu,   -- 1703
      .load "self" (Ref.at "current" (.var "me")),   -- 1704
      .br .tt 1741,   -- 1705
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1706
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1710,   -- 1707
      .jmp 1741,   -- 1708
      .jmp 1710,   -- 1709
      .load "st" (Ref.at "state" (.var "old")),   -- 1710
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1714,   -- 1711
      .prim "pause",   -- 1712
      .jmp 1740,   -- 1713
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1714
      .prim "preempt_disable",   -- 1715
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1716
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1717
      .br (.ne (.var "sv") (.var "tk")) 1722,   -- 1718
      .prim "pause",   -- 1719
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1720
      .jmp 1718,   -- 1721
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1722
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1723
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1729,   -- 1724
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1725
      .prim "preempt_enable",   -- 1726
      .jmp 1741,   -- 1727
      .jmp 1740,   -- 1728
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1729
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1730
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1731
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1732
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1733
      .load "st2" (Ref.at "state" (.var "self")),   -- 1734
      .br (.eq (.var "st2") (.lit 0)) 1739,   -- 1735
      .prim "pause",   -- 1736
      .load "st2" (Ref.at "state" (.var "self")),   -- 1737
      .jmp 1735,   -- 1738
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1739
      .jmp 1705,   -- 1740
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1741
      .br (.ne (.var "f") (.sym "NULL" 0)) 1745,   -- 1742
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1743
      .jmp 1745,   -- 1744
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1745
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1746
      .br (.eq (.var "w") (.lit 0)) 1750,   -- 1747
      .jmp 1777,   -- 1748
      .jmp 1750,   -- 1749
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1750
      .prim "preempt_disable",   -- 1751
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1752
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1753
      .br (.ne (.var "sv") (.var "tk")) 1758,   -- 1754
      .prim "pause",   -- 1755
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1756
      .jmp 1754,   -- 1757
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1758
      .br (.eq (.var "cnt") (.lit 0)) 1762,   -- 1759
      .assign "more" (.lit 0),   -- 1760
      .jmp 1772,   -- 1761
      .choose "t" (.lit 5),   -- 1762
      .load "m" (Ref.at "onts" (.var "t")),   -- 1763
      .br (.ne (.var "m") (.var "l")) 1768,   -- 1764
      .choose "t" (.lit 5),   -- 1765
      .load "m" (Ref.at "onts" (.var "t")),   -- 1766
      .jmp 1764,   -- 1767
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1768
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1769
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1770
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1771
      .br (.eq (.var "more") (.lit 0)) 1775,   -- 1772
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1773
      .jmp 1775,   -- 1774
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1775
      .prim "preempt_enable",   -- 1776
      .jmp 1778,   -- 1777
      .assign "pf" (.var "f"),   -- 1778
      .jmp 1780,   -- 1779
      .jmp 2725,   -- 1780
      .br (.eq (.var "op") (.lit 7)) 1873,   -- 1781
      .br (.ne (.var "tab") (.lit 0)) 1872,   -- 1782
      .assign "fdt" (.var "tab"),   -- 1783
      .choose "fd" (.lit 1025),   -- 1784
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1785
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1871,   -- 1786
      .assign "l" (.var "fdt"),   -- 1787
      .assign "me" .cpu,   -- 1788
      .load "self" (Ref.at "current" (.var "me")),   -- 1789
      .br .tt 1826,   -- 1790
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1791
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1795,   -- 1792
      .jmp 1826,   -- 1793
      .jmp 1795,   -- 1794
      .load "st" (Ref.at "state" (.var "old")),   -- 1795
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1799,   -- 1796
      .prim "pause",   -- 1797
      .jmp 1825,   -- 1798
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1799
      .prim "preempt_disable",   -- 1800
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1801
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1802
      .br (.ne (.var "sv") (.var "tk")) 1807,   -- 1803
      .prim "pause",   -- 1804
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1805
      .jmp 1803,   -- 1806
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1807
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1808
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1814,   -- 1809
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1810
      .prim "preempt_enable",   -- 1811
      .jmp 1826,   -- 1812
      .jmp 1825,   -- 1813
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1814
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1815
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1816
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1817
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1818
      .load "st2" (Ref.at "state" (.var "self")),   -- 1819
      .br (.eq (.var "st2") (.lit 0)) 1824,   -- 1820
      .prim "pause",   -- 1821
      .load "st2" (Ref.at "state" (.var "self")),   -- 1822
      .jmp 1820,   -- 1823
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1824
      .jmp 1790,   -- 1825
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1826
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 1827
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1828
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1829
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1830
      .br (.eq (.var "w") (.lit 0)) 1834,   -- 1831
      .jmp 1861,   -- 1832
      .jmp 1834,   -- 1833
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1834
      .prim "preempt_disable",   -- 1835
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1836
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1837
      .br (.ne (.var "sv") (.var "tk")) 1842,   -- 1838
      .prim "pause",   -- 1839
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1840
      .jmp 1838,   -- 1841
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1842
      .br (.eq (.var "cnt") (.lit 0)) 1846,   -- 1843
      .assign "more" (.lit 0),   -- 1844
      .jmp 1856,   -- 1845
      .choose "t" (.lit 5),   -- 1846
      .load "m" (Ref.at "onts" (.var "t")),   -- 1847
      .br (.ne (.var "m") (.var "l")) 1852,   -- 1848
      .choose "t" (.lit 5),   -- 1849
      .load "m" (Ref.at "onts" (.var "t")),   -- 1850
      .jmp 1848,   -- 1851
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1852
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1853
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1854
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1855
      .br (.eq (.var "more") (.lit 0)) 1859,   -- 1856
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1857
      .jmp 1859,   -- 1858
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1859
      .prim "preempt_enable",   -- 1860
      .br (.ne (.var "f") (.sym "NULL" 0)) 1870,   -- 1861
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1862
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1863
      .br (.ne (.var "sn") (.var "ov")) 1868,   -- 1864
      .assign "ov" (.var "sn"),   -- 1865
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1866
      .jmp 1864,   -- 1867
      .assign "r" (.lit 0),   -- 1868
      .jmp 1870,   -- 1869
      .jmp 1871,   -- 1870
      .jmp 1872,   -- 1871
      .jmp 2725,   -- 1872
      .br (.eq (.var "op") (.lit 8)) 2044,   -- 1873
      .br (.ne (.var "tab") (.lit 0)) 2043,   -- 1874
      .assign "fdt" (.var "tab"),   -- 1875
      .choose "oldfd" (.lit 1025),   -- 1876
      .choose "newfd" (.lit 1025),   -- 1877
      .choose "cloexec" (.lit 2),   -- 1878
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1879
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 2042,   -- 1880
      .assign "l" (.var "fdt"),   -- 1881
      .assign "me" .cpu,   -- 1882
      .load "self" (Ref.at "current" (.var "me")),   -- 1883
      .br .tt 1920,   -- 1884
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1885
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1889,   -- 1886
      .jmp 1920,   -- 1887
      .jmp 1889,   -- 1888
      .load "st" (Ref.at "state" (.var "old")),   -- 1889
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 1893,   -- 1890
      .prim "pause",   -- 1891
      .jmp 1919,   -- 1892
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1893
      .prim "preempt_disable",   -- 1894
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1895
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1896
      .br (.ne (.var "sv") (.var "tk")) 1901,   -- 1897
      .prim "pause",   -- 1898
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1899
      .jmp 1897,   -- 1900
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 1901
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1902
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1908,   -- 1903
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1904
      .prim "preempt_enable",   -- 1905
      .jmp 1920,   -- 1906
      .jmp 1919,   -- 1907
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 1908
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 1909
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 1910
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 1911
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1912
      .load "st2" (Ref.at "state" (.var "self")),   -- 1913
      .br (.eq (.var "st2") (.lit 0)) 1918,   -- 1914
      .prim "pause",   -- 1915
      .load "st2" (Ref.at "state" (.var "self")),   -- 1916
      .jmp 1914,   -- 1917
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 1918
      .jmp 1884,   -- 1919
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 1920
      .br (.eq (.var "f") (.sym "NULL" 0)) 1956,   -- 1921
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1922
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1923
      .br (.eq (.var "w") (.lit 0)) 1927,   -- 1924
      .jmp 1954,   -- 1925
      .jmp 1927,   -- 1926
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1927
      .prim "preempt_disable",   -- 1928
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1929
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1930
      .br (.ne (.var "sv") (.var "tk")) 1935,   -- 1931
      .prim "pause",   -- 1932
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1933
      .jmp 1931,   -- 1934
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1935
      .br (.eq (.var "cnt") (.lit 0)) 1939,   -- 1936
      .assign "more" (.lit 0),   -- 1937
      .jmp 1949,   -- 1938
      .choose "t" (.lit 5),   -- 1939
      .load "m" (Ref.at "onts" (.var "t")),   -- 1940
      .br (.ne (.var "m") (.var "l")) 1945,   -- 1941
      .choose "t" (.lit 5),   -- 1942
      .load "m" (Ref.at "onts" (.var "t")),   -- 1943
      .jmp 1941,   -- 1944
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1945
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1946
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1947
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1948
      .br (.eq (.var "more") (.lit 0)) 1952,   -- 1949
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1950
      .jmp 1952,   -- 1951
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1952
      .prim "preempt_enable",   -- 1953
      .jmp 2042,   -- 1954
      .jmp 1956,   -- 1955
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1956
      .br (.ne (.var "rv") (.lit 0)) 1993,   -- 1957
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1958
      .load "w" (Ref.at "waiters" (.var "l")),   -- 1959
      .br (.eq (.var "w") (.lit 0)) 1963,   -- 1960
      .jmp 1990,   -- 1961
      .jmp 1963,   -- 1962
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 1963
      .prim "preempt_disable",   -- 1964
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 1965
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1966
      .br (.ne (.var "sv") (.var "tk")) 1971,   -- 1967
      .prim "pause",   -- 1968
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 1969
      .jmp 1967,   -- 1970
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 1971
      .br (.eq (.var "cnt") (.lit 0)) 1975,   -- 1972
      .assign "more" (.lit 0),   -- 1973
      .jmp 1985,   -- 1974
      .choose "t" (.lit 5),   -- 1975
      .load "m" (Ref.at "onts" (.var "t")),   -- 1976
      .br (.ne (.var "m") (.var "l")) 1981,   -- 1977
      .choose "t" (.lit 5),   -- 1978
      .load "m" (Ref.at "onts" (.var "t")),   -- 1979
      .jmp 1977,   -- 1980
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 1981
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 1982
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 1983
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 1984
      .br (.eq (.var "more") (.lit 0)) 1988,   -- 1985
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 1986
      .jmp 1988,   -- 1987
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 1988
      .prim "preempt_enable",   -- 1989
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 1990
      .jmp 2042,   -- 1991
      .jmp 1993,   -- 1992
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1993
      .br (.ne (.var "of") (.var "f")) 1998,   -- 1994
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1995
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 1996
      .jmp 1999,   -- 1997
      .assign "of" (.sym "NULL" 0),   -- 1998
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 1999
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2000
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2001
      .br (.eq (.var "w") (.lit 0)) 2005,   -- 2002
      .jmp 2032,   -- 2003
      .jmp 2005,   -- 2004
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2005
      .prim "preempt_disable",   -- 2006
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2007
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2008
      .br (.ne (.var "sv") (.var "tk")) 2013,   -- 2009
      .prim "pause",   -- 2010
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2011
      .jmp 2009,   -- 2012
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2013
      .br (.eq (.var "cnt") (.lit 0)) 2017,   -- 2014
      .assign "more" (.lit 0),   -- 2015
      .jmp 2027,   -- 2016
      .choose "t" (.lit 5),   -- 2017
      .load "m" (Ref.at "onts" (.var "t")),   -- 2018
      .br (.ne (.var "m") (.var "l")) 2023,   -- 2019
      .choose "t" (.lit 5),   -- 2020
      .load "m" (Ref.at "onts" (.var "t")),   -- 2021
      .jmp 2019,   -- 2022
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2023
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2024
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2025
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2026
      .br (.eq (.var "more") (.lit 0)) 2030,   -- 2027
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2028
      .jmp 2030,   -- 2029
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2030
      .prim "preempt_enable",   -- 2031
      .br (.ne (.var "of") (.sym "NULL" 0)) 2040,   -- 2032
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 2033
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2034
      .br (.ne (.var "sn") (.var "ov")) 2039,   -- 2035
      .assign "ov" (.var "sn"),   -- 2036
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2037
      .jmp 2035,   -- 2038
      .jmp 2040,   -- 2039
      .assign "r" (.var "newfd"),   -- 2040
      .jmp 2042,   -- 2041
      .jmp 2043,   -- 2042
      .jmp 2725,   -- 2043
      .br (.eq (.var "op") (.lit 9)) 2128,   -- 2044
      .br (.ne (.var "tab") (.lit 0)) 2127,   -- 2045
      .assign "fdt" (.var "tab"),   -- 2046
      .choose "fd" (.lit 1025),   -- 2047
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2048
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2126,   -- 2049
      .assign "l" (.var "fdt"),   -- 2050
      .assign "me" .cpu,   -- 2051
      .load "self" (Ref.at "current" (.var "me")),   -- 2052
      .br .tt 2089,   -- 2053
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2054
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2058,   -- 2055
      .jmp 2089,   -- 2056
      .jmp 2058,   -- 2057
      .load "st" (Ref.at "state" (.var "old")),   -- 2058
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2062,   -- 2059
      .prim "pause",   -- 2060
      .jmp 2088,   -- 2061
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2062
      .prim "preempt_disable",   -- 2063
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2064
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2065
      .br (.ne (.var "sv") (.var "tk")) 2070,   -- 2066
      .prim "pause",   -- 2067
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2068
      .jmp 2066,   -- 2069
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2070
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2071
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2077,   -- 2072
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2073
      .prim "preempt_enable",   -- 2074
      .jmp 2089,   -- 2075
      .jmp 2088,   -- 2076
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2077
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2078
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2079
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2080
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2081
      .load "st2" (Ref.at "state" (.var "self")),   -- 2082
      .br (.eq (.var "st2") (.lit 0)) 2087,   -- 2083
      .prim "pause",   -- 2084
      .load "st2" (Ref.at "state" (.var "self")),   -- 2085
      .jmp 2083,   -- 2086
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2087
      .jmp 2053,   -- 2088
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2089
      .br (.ne (.var "f") (.sym "NULL" 0)) 2093,   -- 2090
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2091
      .jmp 2093,   -- 2092
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2093
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2094
      .br (.eq (.var "w") (.lit 0)) 2098,   -- 2095
      .jmp 2125,   -- 2096
      .jmp 2098,   -- 2097
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2098
      .prim "preempt_disable",   -- 2099
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2100
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2101
      .br (.ne (.var "sv") (.var "tk")) 2106,   -- 2102
      .prim "pause",   -- 2103
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2104
      .jmp 2102,   -- 2105
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2106
      .br (.eq (.var "cnt") (.lit 0)) 2110,   -- 2107
      .assign "more" (.lit 0),   -- 2108
      .jmp 2120,   -- 2109
      .choose "t" (.lit 5),   -- 2110
      .load "m" (Ref.at "onts" (.var "t")),   -- 2111
      .br (.ne (.var "m") (.var "l")) 2116,   -- 2112
      .choose "t" (.lit 5),   -- 2113
      .load "m" (Ref.at "onts" (.var "t")),   -- 2114
      .jmp 2112,   -- 2115
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2116
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2117
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2118
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2119
      .br (.eq (.var "more") (.lit 0)) 2123,   -- 2120
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2121
      .jmp 2123,   -- 2122
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2123
      .prim "preempt_enable",   -- 2124
      .jmp 2126,   -- 2125
      .jmp 2127,   -- 2126
      .jmp 2725,   -- 2127
      .br (.eq (.var "op") (.lit 10)) 2214,   -- 2128
      .br (.ne (.var "tab") (.lit 0)) 2213,   -- 2129
      .assign "fdt" (.var "tab"),   -- 2130
      .choose "fd" (.lit 1025),   -- 2131
      .choose "on" (.lit 2),   -- 2132
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2133
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2212,   -- 2134
      .assign "l" (.var "fdt"),   -- 2135
      .assign "me" .cpu,   -- 2136
      .load "self" (Ref.at "current" (.var "me")),   -- 2137
      .br .tt 2174,   -- 2138
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2139
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2143,   -- 2140
      .jmp 2174,   -- 2141
      .jmp 2143,   -- 2142
      .load "st" (Ref.at "state" (.var "old")),   -- 2143
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2147,   -- 2144
      .prim "pause",   -- 2145
      .jmp 2173,   -- 2146
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2147
      .prim "preempt_disable",   -- 2148
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2149
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2150
      .br (.ne (.var "sv") (.var "tk")) 2155,   -- 2151
      .prim "pause",   -- 2152
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2153
      .jmp 2151,   -- 2154
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2155
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2156
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2162,   -- 2157
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2158
      .prim "preempt_enable",   -- 2159
      .jmp 2174,   -- 2160
      .jmp 2173,   -- 2161
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2162
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2163
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2164
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2165
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2166
      .load "st2" (Ref.at "state" (.var "self")),   -- 2167
      .br (.eq (.var "st2") (.lit 0)) 2172,   -- 2168
      .prim "pause",   -- 2169
      .load "st2" (Ref.at "state" (.var "self")),   -- 2170
      .jmp 2168,   -- 2171
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2172
      .jmp 2138,   -- 2173
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2174
      .br (.ne (.var "f") (.sym "NULL" 0)) 2179,   -- 2175
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 2176
      .assign "r" (.lit 0),   -- 2177
      .jmp 2179,   -- 2178
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2179
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2180
      .br (.eq (.var "w") (.lit 0)) 2184,   -- 2181
      .jmp 2211,   -- 2182
      .jmp 2184,   -- 2183
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2184
      .prim "preempt_disable",   -- 2185
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2186
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2187
      .br (.ne (.var "sv") (.var "tk")) 2192,   -- 2188
      .prim "pause",   -- 2189
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2190
      .jmp 2188,   -- 2191
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2192
      .br (.eq (.var "cnt") (.lit 0)) 2196,   -- 2193
      .assign "more" (.lit 0),   -- 2194
      .jmp 2206,   -- 2195
      .choose "t" (.lit 5),   -- 2196
      .load "m" (Ref.at "onts" (.var "t")),   -- 2197
      .br (.ne (.var "m") (.var "l")) 2202,   -- 2198
      .choose "t" (.lit 5),   -- 2199
      .load "m" (Ref.at "onts" (.var "t")),   -- 2200
      .jmp 2198,   -- 2201
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2202
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2203
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2204
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2205
      .br (.eq (.var "more") (.lit 0)) 2209,   -- 2206
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2207
      .jmp 2209,   -- 2208
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2209
      .prim "preempt_enable",   -- 2210
      .jmp 2212,   -- 2211
      .jmp 2213,   -- 2212
      .jmp 2725,   -- 2213
      .br (.eq (.var "op") (.lit 11)) 2629,   -- 2214
      .br (.ne (.var "tab") (.lit 0)) 2628,   -- 2215
      .assign "fdt" (.var "tab"),   -- 2216
      .assign "rb" (.sym "FD_MAX" 1024),   -- 2217
      .choose "minfd" (.lit 1025),   -- 2218
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 2219
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2336,   -- 2220
      .assign "l" (.var "fdt"),   -- 2221
      .assign "me" .cpu,   -- 2222
      .load "self" (Ref.at "current" (.var "me")),   -- 2223
      .br .tt 2260,   -- 2224
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2225
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2229,   -- 2226
      .jmp 2260,   -- 2227
      .jmp 2229,   -- 2228
      .load "st" (Ref.at "state" (.var "old")),   -- 2229
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2233,   -- 2230
      .prim "pause",   -- 2231
      .jmp 2259,   -- 2232
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2233
      .prim "preempt_disable",   -- 2234
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2235
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2236
      .br (.ne (.var "sv") (.var "tk")) 2241,   -- 2237
      .prim "pause",   -- 2238
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2239
      .jmp 2237,   -- 2240
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2241
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2242
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2248,   -- 2243
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2244
      .prim "preempt_enable",   -- 2245
      .jmp 2260,   -- 2246
      .jmp 2259,   -- 2247
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2248
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2249
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2250
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2251
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2252
      .load "st2" (Ref.at "state" (.var "self")),   -- 2253
      .br (.eq (.var "st2") (.lit 0)) 2258,   -- 2254
      .prim "pause",   -- 2255
      .load "st2" (Ref.at "state" (.var "self")),   -- 2256
      .jmp 2254,   -- 2257
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2258
      .jmp 2224,   -- 2259
      .assign "i" (.var "minfd"),   -- 2260
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2303,   -- 2261
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2262
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2263
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 2301,   -- 2264
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 2265
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2266
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2267
      .br (.eq (.var "w") (.lit 0)) 2271,   -- 2268
      .jmp 2298,   -- 2269
      .jmp 2271,   -- 2270
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2271
      .prim "preempt_disable",   -- 2272
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2273
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2274
      .br (.ne (.var "sv") (.var "tk")) 2279,   -- 2275
      .prim "pause",   -- 2276
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2277
      .jmp 2275,   -- 2278
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2279
      .br (.eq (.var "cnt") (.lit 0)) 2283,   -- 2280
      .assign "more" (.lit 0),   -- 2281
      .jmp 2293,   -- 2282
      .choose "t" (.lit 5),   -- 2283
      .load "m" (Ref.at "onts" (.var "t")),   -- 2284
      .br (.ne (.var "m") (.var "l")) 2289,   -- 2285
      .choose "t" (.lit 5),   -- 2286
      .load "m" (Ref.at "onts" (.var "t")),   -- 2287
      .jmp 2285,   -- 2288
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2289
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2290
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2291
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2292
      .br (.eq (.var "more") (.lit 0)) 2296,   -- 2293
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2294
      .jmp 2296,   -- 2295
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2296
      .prim "preempt_enable",   -- 2297
      .assign "r" (.var "i"),   -- 2298
      .jmp 2337,   -- 2299
      .jmp 2301,   -- 2300
      .assign "i" (.add (.var "i") (.lit 1)),   -- 2301
      .jmp 2261,   -- 2302
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2303
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2304
      .br (.eq (.var "w") (.lit 0)) 2308,   -- 2305
      .jmp 2335,   -- 2306
      .jmp 2308,   -- 2307
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2308
      .prim "preempt_disable",   -- 2309
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2310
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2311
      .br (.ne (.var "sv") (.var "tk")) 2316,   -- 2312
      .prim "pause",   -- 2313
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2314
      .jmp 2312,   -- 2315
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2316
      .br (.eq (.var "cnt") (.lit 0)) 2320,   -- 2317
      .assign "more" (.lit 0),   -- 2318
      .jmp 2330,   -- 2319
      .choose "t" (.lit 5),   -- 2320
      .load "m" (Ref.at "onts" (.var "t")),   -- 2321
      .br (.ne (.var "m") (.var "l")) 2326,   -- 2322
      .choose "t" (.lit 5),   -- 2323
      .load "m" (Ref.at "onts" (.var "t")),   -- 2324
      .jmp 2322,   -- 2325
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2326
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2327
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2328
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2329
      .br (.eq (.var "more") (.lit 0)) 2333,   -- 2330
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2331
      .jmp 2333,   -- 2332
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2333
      .prim "preempt_enable",   -- 2334
      .jmp 2337,   -- 2335
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2336
      .assign "ra" (.var "r"),   -- 2337
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 2627,   -- 2338
      .choose "two" (.lit 2),   -- 2339
      .br (.ne (.var "two") (.lit 0)) 2462,   -- 2340
      .choose "minfd" (.lit 1025),   -- 2341
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 2342
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2459,   -- 2343
      .assign "l" (.var "fdt"),   -- 2344
      .assign "me" .cpu,   -- 2345
      .load "self" (Ref.at "current" (.var "me")),   -- 2346
      .br .tt 2383,   -- 2347
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2348
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2352,   -- 2349
      .jmp 2383,   -- 2350
      .jmp 2352,   -- 2351
      .load "st" (Ref.at "state" (.var "old")),   -- 2352
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2356,   -- 2353
      .prim "pause",   -- 2354
      .jmp 2382,   -- 2355
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2356
      .prim "preempt_disable",   -- 2357
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2358
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2359
      .br (.ne (.var "sv") (.var "tk")) 2364,   -- 2360
      .prim "pause",   -- 2361
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2362
      .jmp 2360,   -- 2363
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2364
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2365
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2371,   -- 2366
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2367
      .prim "preempt_enable",   -- 2368
      .jmp 2383,   -- 2369
      .jmp 2382,   -- 2370
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2371
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2372
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2373
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2374
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2375
      .load "st2" (Ref.at "state" (.var "self")),   -- 2376
      .br (.eq (.var "st2") (.lit 0)) 2381,   -- 2377
      .prim "pause",   -- 2378
      .load "st2" (Ref.at "state" (.var "self")),   -- 2379
      .jmp 2377,   -- 2380
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2381
      .jmp 2347,   -- 2382
      .assign "i" (.var "minfd"),   -- 2383
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2426,   -- 2384
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2385
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2386
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 2424,   -- 2387
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 2388
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2389
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2390
      .br (.eq (.var "w") (.lit 0)) 2394,   -- 2391
      .jmp 2421,   -- 2392
      .jmp 2394,   -- 2393
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2394
      .prim "preempt_disable",   -- 2395
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2396
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2397
      .br (.ne (.var "sv") (.var "tk")) 2402,   -- 2398
      .prim "pause",   -- 2399
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2400
      .jmp 2398,   -- 2401
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2402
      .br (.eq (.var "cnt") (.lit 0)) 2406,   -- 2403
      .assign "more" (.lit 0),   -- 2404
      .jmp 2416,   -- 2405
      .choose "t" (.lit 5),   -- 2406
      .load "m" (Ref.at "onts" (.var "t")),   -- 2407
      .br (.ne (.var "m") (.var "l")) 2412,   -- 2408
      .choose "t" (.lit 5),   -- 2409
      .load "m" (Ref.at "onts" (.var "t")),   -- 2410
      .jmp 2408,   -- 2411
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2412
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2413
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2414
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2415
      .br (.eq (.var "more") (.lit 0)) 2419,   -- 2416
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2417
      .jmp 2419,   -- 2418
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2419
      .prim "preempt_enable",   -- 2420
      .assign "r" (.var "i"),   -- 2421
      .jmp 2460,   -- 2422
      .jmp 2424,   -- 2423
      .assign "i" (.add (.var "i") (.lit 1)),   -- 2424
      .jmp 2384,   -- 2425
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2426
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2427
      .br (.eq (.var "w") (.lit 0)) 2431,   -- 2428
      .jmp 2458,   -- 2429
      .jmp 2431,   -- 2430
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2431
      .prim "preempt_disable",   -- 2432
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2433
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2434
      .br (.ne (.var "sv") (.var "tk")) 2439,   -- 2435
      .prim "pause",   -- 2436
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2437
      .jmp 2435,   -- 2438
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2439
      .br (.eq (.var "cnt") (.lit 0)) 2443,   -- 2440
      .assign "more" (.lit 0),   -- 2441
      .jmp 2453,   -- 2442
      .choose "t" (.lit 5),   -- 2443
      .load "m" (Ref.at "onts" (.var "t")),   -- 2444
      .br (.ne (.var "m") (.var "l")) 2449,   -- 2445
      .choose "t" (.lit 5),   -- 2446
      .load "m" (Ref.at "onts" (.var "t")),   -- 2447
      .jmp 2445,   -- 2448
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2449
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2450
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2451
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2452
      .br (.eq (.var "more") (.lit 0)) 2456,   -- 2453
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2454
      .jmp 2456,   -- 2455
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2456
      .prim "preempt_enable",   -- 2457
      .jmp 2460,   -- 2458
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2459
      .assign "rb" (.var "r"),   -- 2460
      .jmp 2462,   -- 2461
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 2626,   -- 2462
      .assign "fd" (.var "ra"),   -- 2463
      .assign "f" (.sym "NULL" 0),   -- 2464
      .choose "go" (.lit 2),   -- 2465
      .br (.ne (.var "go") (.lit 0)) 2474,   -- 2466
      .choose "nf" (.lit 3),   -- 2467
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 2468
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 2469
      .br (.eq (.var "ok") (.lit 0)) 2473,   -- 2470
      .assign "f" (.var "nf"),   -- 2471
      .jmp 2473,   -- 2472
      .jmp 2474,   -- 2473
      .br (.ne (.var "f") (.sym "NULL" 0)) 2551,   -- 2474
      .choose "cloexec" (.lit 2),   -- 2475
      .assign "l" (.var "fdt"),   -- 2476
      .assign "me" .cpu,   -- 2477
      .load "self" (Ref.at "current" (.var "me")),   -- 2478
      .br .tt 2515,   -- 2479
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2480
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2484,   -- 2481
      .jmp 2515,   -- 2482
      .jmp 2484,   -- 2483
      .load "st" (Ref.at "state" (.var "old")),   -- 2484
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2488,   -- 2485
      .prim "pause",   -- 2486
      .jmp 2514,   -- 2487
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2488
      .prim "preempt_disable",   -- 2489
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2490
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2491
      .br (.ne (.var "sv") (.var "tk")) 2496,   -- 2492
      .prim "pause",   -- 2493
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2494
      .jmp 2492,   -- 2495
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2496
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2497
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2503,   -- 2498
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2499
      .prim "preempt_enable",   -- 2500
      .jmp 2515,   -- 2501
      .jmp 2514,   -- 2502
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2503
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2504
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2505
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2506
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2507
      .load "st2" (Ref.at "state" (.var "self")),   -- 2508
      .br (.eq (.var "st2") (.lit 0)) 2513,   -- 2509
      .prim "pause",   -- 2510
      .load "st2" (Ref.at "state" (.var "self")),   -- 2511
      .jmp 2509,   -- 2512
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2513
      .jmp 2479,   -- 2514
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2515
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 2516
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 2517
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2518
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2519
      .br (.eq (.var "w") (.lit 0)) 2523,   -- 2520
      .jmp 2550,   -- 2521
      .jmp 2523,   -- 2522
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2523
      .prim "preempt_disable",   -- 2524
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2525
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2526
      .br (.ne (.var "sv") (.var "tk")) 2531,   -- 2527
      .prim "pause",   -- 2528
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2529
      .jmp 2527,   -- 2530
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2531
      .br (.eq (.var "cnt") (.lit 0)) 2535,   -- 2532
      .assign "more" (.lit 0),   -- 2533
      .jmp 2545,   -- 2534
      .choose "t" (.lit 5),   -- 2535
      .load "m" (Ref.at "onts" (.var "t")),   -- 2536
      .br (.ne (.var "m") (.var "l")) 2541,   -- 2537
      .choose "t" (.lit 5),   -- 2538
      .load "m" (Ref.at "onts" (.var "t")),   -- 2539
      .jmp 2537,   -- 2540
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2541
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2542
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2543
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2544
      .br (.eq (.var "more") (.lit 0)) 2548,   -- 2545
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2546
      .jmp 2548,   -- 2547
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2548
      .prim "preempt_enable",   -- 2549
      .jmp 2623,   -- 2550
      .assign "l" (.var "fdt"),   -- 2551
      .assign "me" .cpu,   -- 2552
      .load "self" (Ref.at "current" (.var "me")),   -- 2553
      .br .tt 2590,   -- 2554
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2555
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2559,   -- 2556
      .jmp 2590,   -- 2557
      .jmp 2559,   -- 2558
      .load "st" (Ref.at "state" (.var "old")),   -- 2559
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2563,   -- 2560
      .prim "pause",   -- 2561
      .jmp 2589,   -- 2562
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2563
      .prim "preempt_disable",   -- 2564
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2565
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2566
      .br (.ne (.var "sv") (.var "tk")) 2571,   -- 2567
      .prim "pause",   -- 2568
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2569
      .jmp 2567,   -- 2570
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2571
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2572
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2578,   -- 2573
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2574
      .prim "preempt_enable",   -- 2575
      .jmp 2590,   -- 2576
      .jmp 2589,   -- 2577
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2578
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2579
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2580
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2581
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2582
      .load "st2" (Ref.at "state" (.var "self")),   -- 2583
      .br (.eq (.var "st2") (.lit 0)) 2588,   -- 2584
      .prim "pause",   -- 2585
      .load "st2" (Ref.at "state" (.var "self")),   -- 2586
      .jmp 2584,   -- 2587
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2588
      .jmp 2554,   -- 2589
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2590
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2591
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2592
      .br (.eq (.var "w") (.lit 0)) 2596,   -- 2593
      .jmp 2623,   -- 2594
      .jmp 2596,   -- 2595
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2596
      .prim "preempt_disable",   -- 2597
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2598
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2599
      .br (.ne (.var "sv") (.var "tk")) 2604,   -- 2600
      .prim "pause",   -- 2601
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2602
      .jmp 2600,   -- 2603
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2604
      .br (.eq (.var "cnt") (.lit 0)) 2608,   -- 2605
      .assign "more" (.lit 0),   -- 2606
      .jmp 2618,   -- 2607
      .choose "t" (.lit 5),   -- 2608
      .load "m" (Ref.at "onts" (.var "t")),   -- 2609
      .br (.ne (.var "m") (.var "l")) 2614,   -- 2610
      .choose "t" (.lit 5),   -- 2611
      .load "m" (Ref.at "onts" (.var "t")),   -- 2612
      .jmp 2610,   -- 2613
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2614
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2615
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2616
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2617
      .br (.eq (.var "more") (.lit 0)) 2621,   -- 2618
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2619
      .jmp 2621,   -- 2620
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2621
      .prim "preempt_enable",   -- 2622
      .assign "ra" (.var "rb"),   -- 2623
      .assign "rb" (.sym "FD_MAX" 1024),   -- 2624
      .jmp 2462,   -- 2625
      .jmp 2627,   -- 2626
      .jmp 2628,   -- 2627
      .jmp 2725,   -- 2628
      .br (.ne (.var "tab") (.lit 0)) 2725,   -- 2629
      .assign "fdt" (.var "tab"),   -- 2630
      .assign "i" (.lit 0),   -- 2631
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2724,   -- 2632
      .assign "l" (.var "fdt"),   -- 2633
      .assign "me" .cpu,   -- 2634
      .load "self" (Ref.at "current" (.var "me")),   -- 2635
      .br .tt 2672,   -- 2636
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2637
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2641,   -- 2638
      .jmp 2672,   -- 2639
      .jmp 2641,   -- 2640
      .load "st" (Ref.at "state" (.var "old")),   -- 2641
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2645,   -- 2642
      .prim "pause",   -- 2643
      .jmp 2671,   -- 2644
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2645
      .prim "preempt_disable",   -- 2646
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2647
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2648
      .br (.ne (.var "sv") (.var "tk")) 2653,   -- 2649
      .prim "pause",   -- 2650
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2651
      .jmp 2649,   -- 2652
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2653
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2654
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2660,   -- 2655
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2656
      .prim "preempt_enable",   -- 2657
      .jmp 2672,   -- 2658
      .jmp 2671,   -- 2659
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2660
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2661
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2662
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2663
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2664
      .load "st2" (Ref.at "state" (.var "self")),   -- 2665
      .br (.eq (.var "st2") (.lit 0)) 2670,   -- 2666
      .prim "pause",   -- 2667
      .load "st2" (Ref.at "state" (.var "self")),   -- 2668
      .jmp 2666,   -- 2669
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2670
      .jmp 2636,   -- 2671
      .assign "f" (.sym "NULL" 0),   -- 2672
      .br (.and (.lt (.var "i") (.sym "FD_MAX" 1024)) (.eq (.var "f") (.sym "NULL" 0))) 2683,   -- 2673
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2674
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2675
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 2681,   -- 2676
      .assign "f" (.var "s"),   -- 2677
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 2678
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 2679
      .jmp 2681,   -- 2680
      .assign "i" (.add (.var "i") (.lit 1)),   -- 2681
      .jmp 2673,   -- 2682
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2683
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2684
      .br (.eq (.var "w") (.lit 0)) 2688,   -- 2685
      .jmp 2715,   -- 2686
      .jmp 2688,   -- 2687
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2688
      .prim "preempt_disable",   -- 2689
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2690
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2691
      .br (.ne (.var "sv") (.var "tk")) 2696,   -- 2692
      .prim "pause",   -- 2693
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2694
      .jmp 2692,   -- 2695
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2696
      .br (.eq (.var "cnt") (.lit 0)) 2700,   -- 2697
      .assign "more" (.lit 0),   -- 2698
      .jmp 2710,   -- 2699
      .choose "t" (.lit 5),   -- 2700
      .load "m" (Ref.at "onts" (.var "t")),   -- 2701
      .br (.ne (.var "m") (.var "l")) 2706,   -- 2702
      .choose "t" (.lit 5),   -- 2703
      .load "m" (Ref.at "onts" (.var "t")),   -- 2704
      .jmp 2702,   -- 2705
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2706
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2707
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2708
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2709
      .br (.eq (.var "more") (.lit 0)) 2713,   -- 2710
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2711
      .jmp 2713,   -- 2712
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2713
      .prim "preempt_enable",   -- 2714
      .br (.ne (.var "f") (.sym "NULL" 0)) 2723,   -- 2715
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 2716
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2717
      .br (.ne (.var "sn") (.var "ov")) 2722,   -- 2718
      .assign "ov" (.var "sn"),   -- 2719
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2720
      .jmp 2718,   -- 2721
      .jmp 2723,   -- 2722
      .jmp 2632,   -- 2723
      .jmp 2725,   -- 2724
      .br (.ne (.var "pt") (.lit 0)) 2754,   -- 2725
      .assign "fdt" (.var "pt"),   -- 2726
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 2727
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2728
      .br (.ne (.var "sn") (.var "ov")) 2733,   -- 2729
      .assign "ov" (.var "sn"),   -- 2730
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2731
      .jmp 2729,   -- 2732
      .br (.ne (.var "ov") (.lit 1)) 2736,   -- 2733
      .jmp 2752,   -- 2734
      .jmp 2736,   -- 2735
      .assign "i" (.lit 0),   -- 2736
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2751,   -- 2737
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2738
      .br (.ne (.var "f") (.sym "NULL" 0)) 2748,   -- 2739
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 2740
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 2741
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2742
      .br (.ne (.var "sn") (.var "ov")) 2747,   -- 2743
      .assign "ov" (.var "sn"),   -- 2744
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2745
      .jmp 2743,   -- 2746
      .jmp 2748,   -- 2747
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 2748
      .assign "i" (.add (.var "i") (.lit 1)),   -- 2749
      .jmp 2737,   -- 2750
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 2751
      .assign "pt" (.lit 0),   -- 2752
      .jmp 2754,   -- 2753
      .br (.ne (.var "pf") (.lit 0)) 2764,   -- 2754
      .assign "f" (.var "pf"),   -- 2755
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 2756
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2757
      .br (.ne (.var "sn") (.var "ov")) 2762,   -- 2758
      .assign "ov" (.var "sn"),   -- 2759
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2760
      .jmp 2758,   -- 2761
      .assign "pf" (.lit 0),   -- 2762
      .jmp 2764,   -- 2763
      .choose "op" (.lit 16),   -- 2764
      .br (.eq (.var "op") (.lit 13)) 3396,   -- 2765
      .choose "fd" (.lit 1025),   -- 2766
      .choose "cloexec" (.lit 2),   -- 2767
      .choose "minfd" (.lit 1025),   -- 2768
      .choose "on" (.lit 2),   -- 2769
      .choose "kind" (.lit 2),   -- 2770
      .br (.eq (.var "kind") (.lit 0)) 2990,   -- 2771
      .assign "cmd" (.lit 0),   -- 2772
      .assign "fdt" (.var "tab"),   -- 2773
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 2777,   -- 2774
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2775
      .jmp 2989,   -- 2776
      .assign "f" (.sym "NULL" 0),   -- 2777
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 2855,   -- 2778
      .assign "l" (.var "fdt"),   -- 2779
      .assign "me" .cpu,   -- 2780
      .load "self" (Ref.at "current" (.var "me")),   -- 2781
      .br .tt 2818,   -- 2782
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2783
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2787,   -- 2784
      .jmp 2818,   -- 2785
      .jmp 2787,   -- 2786
      .load "st" (Ref.at "state" (.var "old")),   -- 2787
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2791,   -- 2788
      .prim "pause",   -- 2789
      .jmp 2817,   -- 2790
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2791
      .prim "preempt_disable",   -- 2792
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2793
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2794
      .br (.ne (.var "sv") (.var "tk")) 2799,   -- 2795
      .prim "pause",   -- 2796
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2797
      .jmp 2795,   -- 2798
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2799
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2800
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2806,   -- 2801
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2802
      .prim "preempt_enable",   -- 2803
      .jmp 2818,   -- 2804
      .jmp 2817,   -- 2805
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2806
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2807
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2808
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2809
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2810
      .load "st2" (Ref.at "state" (.var "self")),   -- 2811
      .br (.eq (.var "st2") (.lit 0)) 2816,   -- 2812
      .prim "pause",   -- 2813
      .load "st2" (Ref.at "state" (.var "self")),   -- 2814
      .jmp 2812,   -- 2815
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2816
      .jmp 2782,   -- 2817
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 2818
      .br (.ne (.var "f") (.sym "NULL" 0)) 2822,   -- 2819
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 2820
      .jmp 2822,   -- 2821
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2822
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2823
      .br (.eq (.var "w") (.lit 0)) 2827,   -- 2824
      .jmp 2854,   -- 2825
      .jmp 2827,   -- 2826
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2827
      .prim "preempt_disable",   -- 2828
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2829
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2830
      .br (.ne (.var "sv") (.var "tk")) 2835,   -- 2831
      .prim "pause",   -- 2832
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2833
      .jmp 2831,   -- 2834
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2835
      .br (.eq (.var "cnt") (.lit 0)) 2839,   -- 2836
      .assign "more" (.lit 0),   -- 2837
      .jmp 2849,   -- 2838
      .choose "t" (.lit 5),   -- 2839
      .load "m" (Ref.at "onts" (.var "t")),   -- 2840
      .br (.ne (.var "m") (.var "l")) 2845,   -- 2841
      .choose "t" (.lit 5),   -- 2842
      .load "m" (Ref.at "onts" (.var "t")),   -- 2843
      .jmp 2841,   -- 2844
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2845
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2846
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2847
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2848
      .br (.eq (.var "more") (.lit 0)) 2852,   -- 2849
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2850
      .jmp 2852,   -- 2851
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2852
      .prim "preempt_enable",   -- 2853
      .jmp 2855,   -- 2854
      .assign "hf" (.var "f"),   -- 2855
      .br (.eq (.var "hf") (.sym "NULL" 0)) 2859,   -- 2856
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2857
      .jmp 2989,   -- 2858
      .assign "rf" (.lit 0),   -- 2859
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 2860
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 2978,   -- 2861
      .assign "l" (.var "fdt"),   -- 2862
      .assign "me" .cpu,   -- 2863
      .load "self" (Ref.at "current" (.var "me")),   -- 2864
      .br .tt 2901,   -- 2865
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2866
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2870,   -- 2867
      .jmp 2901,   -- 2868
      .jmp 2870,   -- 2869
      .load "st" (Ref.at "state" (.var "old")),   -- 2870
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 2874,   -- 2871
      .prim "pause",   -- 2872
      .jmp 2900,   -- 2873
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2874
      .prim "preempt_disable",   -- 2875
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2876
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2877
      .br (.ne (.var "sv") (.var "tk")) 2882,   -- 2878
      .prim "pause",   -- 2879
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2880
      .jmp 2878,   -- 2881
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 2882
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2883
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2889,   -- 2884
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2885
      .prim "preempt_enable",   -- 2886
      .jmp 2901,   -- 2887
      .jmp 2900,   -- 2888
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 2889
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 2890
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 2891
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 2892
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2893
      .load "st2" (Ref.at "state" (.var "self")),   -- 2894
      .br (.eq (.var "st2") (.lit 0)) 2899,   -- 2895
      .prim "pause",   -- 2896
      .load "st2" (Ref.at "state" (.var "self")),   -- 2897
      .jmp 2895,   -- 2898
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 2899
      .jmp 2865,   -- 2900
      .assign "i" (.var "minfd"),   -- 2901
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 2945,   -- 2902
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2903
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 2904
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 2943,   -- 2905
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 2906
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 2907
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2908
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2909
      .br (.eq (.var "w") (.lit 0)) 2913,   -- 2910
      .jmp 2940,   -- 2911
      .jmp 2913,   -- 2912
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2913
      .prim "preempt_disable",   -- 2914
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2915
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2916
      .br (.ne (.var "sv") (.var "tk")) 2921,   -- 2917
      .prim "pause",   -- 2918
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2919
      .jmp 2917,   -- 2920
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2921
      .br (.eq (.var "cnt") (.lit 0)) 2925,   -- 2922
      .assign "more" (.lit 0),   -- 2923
      .jmp 2935,   -- 2924
      .choose "t" (.lit 5),   -- 2925
      .load "m" (Ref.at "onts" (.var "t")),   -- 2926
      .br (.ne (.var "m") (.var "l")) 2931,   -- 2927
      .choose "t" (.lit 5),   -- 2928
      .load "m" (Ref.at "onts" (.var "t")),   -- 2929
      .jmp 2927,   -- 2930
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2931
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2932
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2933
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2934
      .br (.eq (.var "more") (.lit 0)) 2938,   -- 2935
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2936
      .jmp 2938,   -- 2937
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2938
      .prim "preempt_enable",   -- 2939
      .assign "r" (.var "i"),   -- 2940
      .jmp 2979,   -- 2941
      .jmp 2943,   -- 2942
      .assign "i" (.add (.var "i") (.lit 1)),   -- 2943
      .jmp 2902,   -- 2944
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2945
      .load "w" (Ref.at "waiters" (.var "l")),   -- 2946
      .br (.eq (.var "w") (.lit 0)) 2950,   -- 2947
      .jmp 2977,   -- 2948
      .jmp 2950,   -- 2949
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 2950
      .prim "preempt_disable",   -- 2951
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 2952
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2953
      .br (.ne (.var "sv") (.var "tk")) 2958,   -- 2954
      .prim "pause",   -- 2955
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 2956
      .jmp 2954,   -- 2957
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 2958
      .br (.eq (.var "cnt") (.lit 0)) 2962,   -- 2959
      .assign "more" (.lit 0),   -- 2960
      .jmp 2972,   -- 2961
      .choose "t" (.lit 5),   -- 2962
      .load "m" (Ref.at "onts" (.var "t")),   -- 2963
      .br (.ne (.var "m") (.var "l")) 2968,   -- 2964
      .choose "t" (.lit 5),   -- 2965
      .load "m" (Ref.at "onts" (.var "t")),   -- 2966
      .jmp 2964,   -- 2967
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 2968
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 2969
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 2970
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 2971
      .br (.eq (.var "more") (.lit 0)) 2975,   -- 2972
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 2973
      .jmp 2975,   -- 2974
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 2975
      .prim "preempt_enable",   -- 2976
      .jmp 2979,   -- 2977
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 2978
      .assign "cr" (.var "r"),   -- 2979
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 2989,   -- 2980
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 2981
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2982
      .br (.ne (.var "sn") (.var "ov")) 2987,   -- 2983
      .assign "ov" (.var "sn"),   -- 2984
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2985
      .jmp 2983,   -- 2986
      .assign "g_" (.lit 0),   -- 2987
      .jmp 2989,   -- 2988
      .jmp 3395,   -- 2989
      .choose "cmd" (.lit 1031),   -- 2990
      .assign "fdt" (.var "tab"),   -- 2991
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 2995,   -- 2992
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2993
      .jmp 3395,   -- 2994
      .assign "f" (.sym "NULL" 0),   -- 2995
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 3073,   -- 2996
      .assign "l" (.var "fdt"),   -- 2997
      .assign "me" .cpu,   -- 2998
      .load "self" (Ref.at "current" (.var "me")),   -- 2999
      .br .tt 3036,   -- 3000
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3001
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3005,   -- 3002
      .jmp 3036,   -- 3003
      .jmp 3005,   -- 3004
      .load "st" (Ref.at "state" (.var "old")),   -- 3005
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3009,   -- 3006
      .prim "pause",   -- 3007
      .jmp 3035,   -- 3008
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3009
      .prim "preempt_disable",   -- 3010
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3011
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3012
      .br (.ne (.var "sv") (.var "tk")) 3017,   -- 3013
      .prim "pause",   -- 3014
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3015
      .jmp 3013,   -- 3016
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3017
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3018
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3024,   -- 3019
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3020
      .prim "preempt_enable",   -- 3021
      .jmp 3036,   -- 3022
      .jmp 3035,   -- 3023
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3024
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3025
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3026
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3027
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3028
      .load "st2" (Ref.at "state" (.var "self")),   -- 3029
      .br (.eq (.var "st2") (.lit 0)) 3034,   -- 3030
      .prim "pause",   -- 3031
      .load "st2" (Ref.at "state" (.var "self")),   -- 3032
      .jmp 3030,   -- 3033
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3034
      .jmp 3000,   -- 3035
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 3036
      .br (.ne (.var "f") (.sym "NULL" 0)) 3040,   -- 3037
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 3038
      .jmp 3040,   -- 3039
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3040
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3041
      .br (.eq (.var "w") (.lit 0)) 3045,   -- 3042
      .jmp 3072,   -- 3043
      .jmp 3045,   -- 3044
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3045
      .prim "preempt_disable",   -- 3046
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3047
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3048
      .br (.ne (.var "sv") (.var "tk")) 3053,   -- 3049
      .prim "pause",   -- 3050
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3051
      .jmp 3049,   -- 3052
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3053
      .br (.eq (.var "cnt") (.lit 0)) 3057,   -- 3054
      .assign "more" (.lit 0),   -- 3055
      .jmp 3067,   -- 3056
      .choose "t" (.lit 5),   -- 3057
      .load "m" (Ref.at "onts" (.var "t")),   -- 3058
      .br (.ne (.var "m") (.var "l")) 3063,   -- 3059
      .choose "t" (.lit 5),   -- 3060
      .load "m" (Ref.at "onts" (.var "t")),   -- 3061
      .jmp 3059,   -- 3062
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3063
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3064
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3065
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3066
      .br (.eq (.var "more") (.lit 0)) 3070,   -- 3067
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3068
      .jmp 3070,   -- 3069
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3070
      .prim "preempt_enable",   -- 3071
      .jmp 3073,   -- 3072
      .assign "hf" (.var "f"),   -- 3073
      .br (.eq (.var "hf") (.sym "NULL" 0)) 3077,   -- 3074
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3075
      .jmp 3395,   -- 3076
      .choose "rf" (.lit 2),   -- 3077
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 3087,   -- 3078
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3079
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 3080
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3081
      .br (.ne (.var "sn") (.var "ov")) 3086,   -- 3082
      .assign "ov" (.var "sn"),   -- 3083
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3084
      .jmp 3082,   -- 3085
      .jmp 3395,   -- 3086
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 3217,   -- 3087
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 3088
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 3206,   -- 3089
      .assign "l" (.var "fdt"),   -- 3090
      .assign "me" .cpu,   -- 3091
      .load "self" (Ref.at "current" (.var "me")),   -- 3092
      .br .tt 3129,   -- 3093
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3094
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3098,   -- 3095
      .jmp 3129,   -- 3096
      .jmp 3098,   -- 3097
      .load "st" (Ref.at "state" (.var "old")),   -- 3098
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3102,   -- 3099
      .prim "pause",   -- 3100
      .jmp 3128,   -- 3101
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3102
      .prim "preempt_disable",   -- 3103
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3104
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3105
      .br (.ne (.var "sv") (.var "tk")) 3110,   -- 3106
      .prim "pause",   -- 3107
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3108
      .jmp 3106,   -- 3109
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3110
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3111
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3117,   -- 3112
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3113
      .prim "preempt_enable",   -- 3114
      .jmp 3129,   -- 3115
      .jmp 3128,   -- 3116
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3117
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3118
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3119
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3120
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3121
      .load "st2" (Ref.at "state" (.var "self")),   -- 3122
      .br (.eq (.var "st2") (.lit 0)) 3127,   -- 3123
      .prim "pause",   -- 3124
      .load "st2" (Ref.at "state" (.var "self")),   -- 3125
      .jmp 3123,   -- 3126
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3127
      .jmp 3093,   -- 3128
      .assign "i" (.var "minfd"),   -- 3129
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 3173,   -- 3130
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3131
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3132
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 3171,   -- 3133
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 3134
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 3135
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3136
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3137
      .br (.eq (.var "w") (.lit 0)) 3141,   -- 3138
      .jmp 3168,   -- 3139
      .jmp 3141,   -- 3140
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3141
      .prim "preempt_disable",   -- 3142
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3143
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3144
      .br (.ne (.var "sv") (.var "tk")) 3149,   -- 3145
      .prim "pause",   -- 3146
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3147
      .jmp 3145,   -- 3148
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3149
      .br (.eq (.var "cnt") (.lit 0)) 3153,   -- 3150
      .assign "more" (.lit 0),   -- 3151
      .jmp 3163,   -- 3152
      .choose "t" (.lit 5),   -- 3153
      .load "m" (Ref.at "onts" (.var "t")),   -- 3154
      .br (.ne (.var "m") (.var "l")) 3159,   -- 3155
      .choose "t" (.lit 5),   -- 3156
      .load "m" (Ref.at "onts" (.var "t")),   -- 3157
      .jmp 3155,   -- 3158
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3159
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3160
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3161
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3162
      .br (.eq (.var "more") (.lit 0)) 3166,   -- 3163
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3164
      .jmp 3166,   -- 3165
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3166
      .prim "preempt_enable",   -- 3167
      .assign "r" (.var "i"),   -- 3168
      .jmp 3207,   -- 3169
      .jmp 3171,   -- 3170
      .assign "i" (.add (.var "i") (.lit 1)),   -- 3171
      .jmp 3130,   -- 3172
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3173
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3174
      .br (.eq (.var "w") (.lit 0)) 3178,   -- 3175
      .jmp 3205,   -- 3176
      .jmp 3178,   -- 3177
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3178
      .prim "preempt_disable",   -- 3179
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3180
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3181
      .br (.ne (.var "sv") (.var "tk")) 3186,   -- 3182
      .prim "pause",   -- 3183
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3184
      .jmp 3182,   -- 3185
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3186
      .br (.eq (.var "cnt") (.lit 0)) 3190,   -- 3187
      .assign "more" (.lit 0),   -- 3188
      .jmp 3200,   -- 3189
      .choose "t" (.lit 5),   -- 3190
      .load "m" (Ref.at "onts" (.var "t")),   -- 3191
      .br (.ne (.var "m") (.var "l")) 3196,   -- 3192
      .choose "t" (.lit 5),   -- 3193
      .load "m" (Ref.at "onts" (.var "t")),   -- 3194
      .jmp 3192,   -- 3195
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3196
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3197
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3198
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3199
      .br (.eq (.var "more") (.lit 0)) 3203,   -- 3200
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3201
      .jmp 3203,   -- 3202
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3203
      .prim "preempt_enable",   -- 3204
      .jmp 3207,   -- 3205
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 3206
      .assign "cr" (.var "r"),   -- 3207
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 3216,   -- 3208
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 3209
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3210
      .br (.ne (.var "sn") (.var "ov")) 3215,   -- 3211
      .assign "ov" (.var "sn"),   -- 3212
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3213
      .jmp 3211,   -- 3214
      .jmp 3216,   -- 3215
      .jmp 3395,   -- 3216
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 3298,   -- 3217
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3218
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 3296,   -- 3219
      .assign "l" (.var "fdt"),   -- 3220
      .assign "me" .cpu,   -- 3221
      .load "self" (Ref.at "current" (.var "me")),   -- 3222
      .br .tt 3259,   -- 3223
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3224
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3228,   -- 3225
      .jmp 3259,   -- 3226
      .jmp 3228,   -- 3227
      .load "st" (Ref.at "state" (.var "old")),   -- 3228
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3232,   -- 3229
      .prim "pause",   -- 3230
      .jmp 3258,   -- 3231
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3232
      .prim "preempt_disable",   -- 3233
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3234
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3235
      .br (.ne (.var "sv") (.var "tk")) 3240,   -- 3236
      .prim "pause",   -- 3237
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3238
      .jmp 3236,   -- 3239
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3240
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3241
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3247,   -- 3242
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3243
      .prim "preempt_enable",   -- 3244
      .jmp 3259,   -- 3245
      .jmp 3258,   -- 3246
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3247
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3248
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3249
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3250
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3251
      .load "st2" (Ref.at "state" (.var "self")),   -- 3252
      .br (.eq (.var "st2") (.lit 0)) 3257,   -- 3253
      .prim "pause",   -- 3254
      .load "st2" (Ref.at "state" (.var "self")),   -- 3255
      .jmp 3253,   -- 3256
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3257
      .jmp 3223,   -- 3258
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 3259
      .br (.ne (.var "f") (.sym "NULL" 0)) 3263,   -- 3260
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 3261
      .jmp 3263,   -- 3262
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3263
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3264
      .br (.eq (.var "w") (.lit 0)) 3268,   -- 3265
      .jmp 3295,   -- 3266
      .jmp 3268,   -- 3267
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3268
      .prim "preempt_disable",   -- 3269
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3270
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3271
      .br (.ne (.var "sv") (.var "tk")) 3276,   -- 3272
      .prim "pause",   -- 3273
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3274
      .jmp 3272,   -- 3275
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3276
      .br (.eq (.var "cnt") (.lit 0)) 3280,   -- 3277
      .assign "more" (.lit 0),   -- 3278
      .jmp 3290,   -- 3279
      .choose "t" (.lit 5),   -- 3280
      .load "m" (Ref.at "onts" (.var "t")),   -- 3281
      .br (.ne (.var "m") (.var "l")) 3286,   -- 3282
      .choose "t" (.lit 5),   -- 3283
      .load "m" (Ref.at "onts" (.var "t")),   -- 3284
      .jmp 3282,   -- 3285
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3286
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3287
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3288
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3289
      .br (.eq (.var "more") (.lit 0)) 3293,   -- 3290
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3291
      .jmp 3293,   -- 3292
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3293
      .prim "preempt_enable",   -- 3294
      .jmp 3296,   -- 3295
      .assign "cr" (.var "r"),   -- 3296
      .jmp 3389,   -- 3297
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 3380,   -- 3298
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3299
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 3378,   -- 3300
      .assign "l" (.var "fdt"),   -- 3301
      .assign "me" .cpu,   -- 3302
      .load "self" (Ref.at "current" (.var "me")),   -- 3303
      .br .tt 3340,   -- 3304
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3305
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3309,   -- 3306
      .jmp 3340,   -- 3307
      .jmp 3309,   -- 3308
      .load "st" (Ref.at "state" (.var "old")),   -- 3309
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3313,   -- 3310
      .prim "pause",   -- 3311
      .jmp 3339,   -- 3312
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3313
      .prim "preempt_disable",   -- 3314
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3315
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3316
      .br (.ne (.var "sv") (.var "tk")) 3321,   -- 3317
      .prim "pause",   -- 3318
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3319
      .jmp 3317,   -- 3320
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3321
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3322
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3328,   -- 3323
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3324
      .prim "preempt_enable",   -- 3325
      .jmp 3340,   -- 3326
      .jmp 3339,   -- 3327
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3328
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3329
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3330
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3331
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3332
      .load "st2" (Ref.at "state" (.var "self")),   -- 3333
      .br (.eq (.var "st2") (.lit 0)) 3338,   -- 3334
      .prim "pause",   -- 3335
      .load "st2" (Ref.at "state" (.var "self")),   -- 3336
      .jmp 3334,   -- 3337
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3338
      .jmp 3304,   -- 3339
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 3340
      .br (.ne (.var "f") (.sym "NULL" 0)) 3345,   -- 3341
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 3342
      .assign "r" (.lit 0),   -- 3343
      .jmp 3345,   -- 3344
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3345
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3346
      .br (.eq (.var "w") (.lit 0)) 3350,   -- 3347
      .jmp 3377,   -- 3348
      .jmp 3350,   -- 3349
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3350
      .prim "preempt_disable",   -- 3351
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3352
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3353
      .br (.ne (.var "sv") (.var "tk")) 3358,   -- 3354
      .prim "pause",   -- 3355
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3356
      .jmp 3354,   -- 3357
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3358
      .br (.eq (.var "cnt") (.lit 0)) 3362,   -- 3359
      .assign "more" (.lit 0),   -- 3360
      .jmp 3372,   -- 3361
      .choose "t" (.lit 5),   -- 3362
      .load "m" (Ref.at "onts" (.var "t")),   -- 3363
      .br (.ne (.var "m") (.var "l")) 3368,   -- 3364
      .choose "t" (.lit 5),   -- 3365
      .load "m" (Ref.at "onts" (.var "t")),   -- 3366
      .jmp 3364,   -- 3367
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3368
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3369
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3370
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3371
      .br (.eq (.var "more") (.lit 0)) 3375,   -- 3372
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3373
      .jmp 3375,   -- 3374
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3375
      .prim "preempt_enable",   -- 3376
      .jmp 3378,   -- 3377
      .assign "cr" (.var "r"),   -- 3378
      .jmp 3389,   -- 3379
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 3383,   -- 3380
      .load "cr" (Ref.at "aflags" (.var "hf")),   -- 3381
      .jmp 3389,   -- 3382
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 3388,   -- 3383
      .assign "sets" (.add (.var "sets") (.lit 1)),   -- 3384
      .assign "setf" (.var "hf"),   -- 3385
      .assign "cr" (.lit 0),   -- 3386
      .jmp 3389,   -- 3387
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 3388
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 3389
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3390
      .br (.ne (.var "sn") (.var "ov")) 3395,   -- 3391
      .assign "ov" (.var "sn"),   -- 3392
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3393
      .jmp 3391,   -- 3394
      .jmp 4106,   -- 3395
      .br (.eq (.var "op") (.lit 14)) 4106,   -- 3396
      .assign "fdt" (.var "tab"),   -- 3397
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 3401,   -- 3398
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 3399
      .jmp 3777,   -- 3400
      .choose "fl" (.lit 2),   -- 3401
      .br (.eq (.var "fl") (.lit 0)) 3405,   -- 3402
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 3403
      .jmp 3777,   -- 3404
      .choose "nf" (.lit 3),   -- 3405
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 3406
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 3407
      .br (.eq (.var "ok") (.lit 0)) 3425,   -- 3408
      .assign "fa" (.var "nf"),   -- 3409
      .choose "nf" (.lit 3),   -- 3410
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 3411
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 3412
      .br (.eq (.var "ok") (.lit 0)) 3417,   -- 3413
      .assign "fb" (.var "nf"),   -- 3414
      .assign "pr" (.lit 0),   -- 3415
      .jmp 3424,   -- 3416
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 3417
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3418
      .br (.ne (.var "sn") (.var "ov")) 3423,   -- 3419
      .assign "ov" (.var "sn"),   -- 3420
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3421
      .jmp 3419,   -- 3422
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 3423
      .jmp 3426,   -- 3424
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 3425
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 3777,   -- 3426
      .assign "minfd" (.lit 0),   -- 3427
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 3428
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 3545,   -- 3429
      .assign "l" (.var "fdt"),   -- 3430
      .assign "me" .cpu,   -- 3431
      .load "self" (Ref.at "current" (.var "me")),   -- 3432
      .br .tt 3469,   -- 3433
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3434
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3438,   -- 3435
      .jmp 3469,   -- 3436
      .jmp 3438,   -- 3437
      .load "st" (Ref.at "state" (.var "old")),   -- 3438
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3442,   -- 3439
      .prim "pause",   -- 3440
      .jmp 3468,   -- 3441
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3442
      .prim "preempt_disable",   -- 3443
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3444
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3445
      .br (.ne (.var "sv") (.var "tk")) 3450,   -- 3446
      .prim "pause",   -- 3447
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3448
      .jmp 3446,   -- 3449
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3450
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3451
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3457,   -- 3452
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3453
      .prim "preempt_enable",   -- 3454
      .jmp 3469,   -- 3455
      .jmp 3468,   -- 3456
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3457
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3458
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3459
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3460
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3461
      .load "st2" (Ref.at "state" (.var "self")),   -- 3462
      .br (.eq (.var "st2") (.lit 0)) 3467,   -- 3463
      .prim "pause",   -- 3464
      .load "st2" (Ref.at "state" (.var "self")),   -- 3465
      .jmp 3463,   -- 3466
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3467
      .jmp 3433,   -- 3468
      .assign "i" (.var "minfd"),   -- 3469
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 3512,   -- 3470
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3471
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3472
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 3510,   -- 3473
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 3474
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3475
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3476
      .br (.eq (.var "w") (.lit 0)) 3480,   -- 3477
      .jmp 3507,   -- 3478
      .jmp 3480,   -- 3479
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3480
      .prim "preempt_disable",   -- 3481
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3482
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3483
      .br (.ne (.var "sv") (.var "tk")) 3488,   -- 3484
      .prim "pause",   -- 3485
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3486
      .jmp 3484,   -- 3487
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3488
      .br (.eq (.var "cnt") (.lit 0)) 3492,   -- 3489
      .assign "more" (.lit 0),   -- 3490
      .jmp 3502,   -- 3491
      .choose "t" (.lit 5),   -- 3492
      .load "m" (Ref.at "onts" (.var "t")),   -- 3493
      .br (.ne (.var "m") (.var "l")) 3498,   -- 3494
      .choose "t" (.lit 5),   -- 3495
      .load "m" (Ref.at "onts" (.var "t")),   -- 3496
      .jmp 3494,   -- 3497
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3498
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3499
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3500
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3501
      .br (.eq (.var "more") (.lit 0)) 3505,   -- 3502
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3503
      .jmp 3505,   -- 3504
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3505
      .prim "preempt_enable",   -- 3506
      .assign "r" (.var "i"),   -- 3507
      .jmp 3546,   -- 3508
      .jmp 3510,   -- 3509
      .assign "i" (.add (.var "i") (.lit 1)),   -- 3510
      .jmp 3470,   -- 3511
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3512
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3513
      .br (.eq (.var "w") (.lit 0)) 3517,   -- 3514
      .jmp 3544,   -- 3515
      .jmp 3517,   -- 3516
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3517
      .prim "preempt_disable",   -- 3518
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3519
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3520
      .br (.ne (.var "sv") (.var "tk")) 3525,   -- 3521
      .prim "pause",   -- 3522
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3523
      .jmp 3521,   -- 3524
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3525
      .br (.eq (.var "cnt") (.lit 0)) 3529,   -- 3526
      .assign "more" (.lit 0),   -- 3527
      .jmp 3539,   -- 3528
      .choose "t" (.lit 5),   -- 3529
      .load "m" (Ref.at "onts" (.var "t")),   -- 3530
      .br (.ne (.var "m") (.var "l")) 3535,   -- 3531
      .choose "t" (.lit 5),   -- 3532
      .load "m" (Ref.at "onts" (.var "t")),   -- 3533
      .jmp 3531,   -- 3534
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3535
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3536
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3537
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3538
      .br (.eq (.var "more") (.lit 0)) 3542,   -- 3539
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3540
      .jmp 3542,   -- 3541
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3542
      .prim "preempt_enable",   -- 3543
      .jmp 3546,   -- 3544
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 3545
      .assign "ra" (.var "r"),   -- 3546
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 3763,   -- 3547
      .assign "minfd" (.lit 0),   -- 3548
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 3549
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 3666,   -- 3550
      .assign "l" (.var "fdt"),   -- 3551
      .assign "me" .cpu,   -- 3552
      .load "self" (Ref.at "current" (.var "me")),   -- 3553
      .br .tt 3590,   -- 3554
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3555
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3559,   -- 3556
      .jmp 3590,   -- 3557
      .jmp 3559,   -- 3558
      .load "st" (Ref.at "state" (.var "old")),   -- 3559
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3563,   -- 3560
      .prim "pause",   -- 3561
      .jmp 3589,   -- 3562
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3563
      .prim "preempt_disable",   -- 3564
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3565
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3566
      .br (.ne (.var "sv") (.var "tk")) 3571,   -- 3567
      .prim "pause",   -- 3568
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3569
      .jmp 3567,   -- 3570
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3571
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3572
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3578,   -- 3573
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3574
      .prim "preempt_enable",   -- 3575
      .jmp 3590,   -- 3576
      .jmp 3589,   -- 3577
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3578
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3579
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3580
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3581
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3582
      .load "st2" (Ref.at "state" (.var "self")),   -- 3583
      .br (.eq (.var "st2") (.lit 0)) 3588,   -- 3584
      .prim "pause",   -- 3585
      .load "st2" (Ref.at "state" (.var "self")),   -- 3586
      .jmp 3584,   -- 3587
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3588
      .jmp 3554,   -- 3589
      .assign "i" (.var "minfd"),   -- 3590
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 3633,   -- 3591
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3592
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 3593
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 3631,   -- 3594
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 3595
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3596
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3597
      .br (.eq (.var "w") (.lit 0)) 3601,   -- 3598
      .jmp 3628,   -- 3599
      .jmp 3601,   -- 3600
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3601
      .prim "preempt_disable",   -- 3602
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3603
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3604
      .br (.ne (.var "sv") (.var "tk")) 3609,   -- 3605
      .prim "pause",   -- 3606
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3607
      .jmp 3605,   -- 3608
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3609
      .br (.eq (.var "cnt") (.lit 0)) 3613,   -- 3610
      .assign "more" (.lit 0),   -- 3611
      .jmp 3623,   -- 3612
      .choose "t" (.lit 5),   -- 3613
      .load "m" (Ref.at "onts" (.var "t")),   -- 3614
      .br (.ne (.var "m") (.var "l")) 3619,   -- 3615
      .choose "t" (.lit 5),   -- 3616
      .load "m" (Ref.at "onts" (.var "t")),   -- 3617
      .jmp 3615,   -- 3618
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3619
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3620
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3621
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3622
      .br (.eq (.var "more") (.lit 0)) 3626,   -- 3623
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3624
      .jmp 3626,   -- 3625
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3626
      .prim "preempt_enable",   -- 3627
      .assign "r" (.var "i"),   -- 3628
      .jmp 3667,   -- 3629
      .jmp 3631,   -- 3630
      .assign "i" (.add (.var "i") (.lit 1)),   -- 3631
      .jmp 3591,   -- 3632
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3633
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3634
      .br (.eq (.var "w") (.lit 0)) 3638,   -- 3635
      .jmp 3665,   -- 3636
      .jmp 3638,   -- 3637
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3638
      .prim "preempt_disable",   -- 3639
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3640
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3641
      .br (.ne (.var "sv") (.var "tk")) 3646,   -- 3642
      .prim "pause",   -- 3643
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3644
      .jmp 3642,   -- 3645
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3646
      .br (.eq (.var "cnt") (.lit 0)) 3650,   -- 3647
      .assign "more" (.lit 0),   -- 3648
      .jmp 3660,   -- 3649
      .choose "t" (.lit 5),   -- 3650
      .load "m" (Ref.at "onts" (.var "t")),   -- 3651
      .br (.ne (.var "m") (.var "l")) 3656,   -- 3652
      .choose "t" (.lit 5),   -- 3653
      .load "m" (Ref.at "onts" (.var "t")),   -- 3654
      .jmp 3652,   -- 3655
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3656
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3657
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3658
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3659
      .br (.eq (.var "more") (.lit 0)) 3663,   -- 3660
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3661
      .jmp 3663,   -- 3662
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3663
      .prim "preempt_enable",   -- 3664
      .jmp 3667,   -- 3665
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 3666
      .assign "rb" (.var "r"),   -- 3667
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 3676,   -- 3668
      .assign "kT" (.var "fdt"),   -- 3669
      .assign "kA" (.var "ra"),   -- 3670
      .assign "kB" (.var "rb"),   -- 3671
      .assign "kRd" (.var "fa"),   -- 3672
      .assign "kWr" (.var "fb"),   -- 3673
      .assign "pr" (.lit 0),   -- 3674
      .jmp 3762,   -- 3675
      .assign "fd" (.var "ra"),   -- 3676
      .assign "l" (.var "fdt"),   -- 3677
      .assign "me" .cpu,   -- 3678
      .load "self" (Ref.at "current" (.var "me")),   -- 3679
      .br .tt 3716,   -- 3680
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3681
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3685,   -- 3682
      .jmp 3716,   -- 3683
      .jmp 3685,   -- 3684
      .load "st" (Ref.at "state" (.var "old")),   -- 3685
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3689,   -- 3686
      .prim "pause",   -- 3687
      .jmp 3715,   -- 3688
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3689
      .prim "preempt_disable",   -- 3690
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3691
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3692
      .br (.ne (.var "sv") (.var "tk")) 3697,   -- 3693
      .prim "pause",   -- 3694
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3695
      .jmp 3693,   -- 3696
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3697
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3698
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3704,   -- 3699
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3700
      .prim "preempt_enable",   -- 3701
      .jmp 3716,   -- 3702
      .jmp 3715,   -- 3703
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3704
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3705
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3706
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3707
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3708
      .load "st2" (Ref.at "state" (.var "self")),   -- 3709
      .br (.eq (.var "st2") (.lit 0)) 3714,   -- 3710
      .prim "pause",   -- 3711
      .load "st2" (Ref.at "state" (.var "self")),   -- 3712
      .jmp 3710,   -- 3713
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3714
      .jmp 3680,   -- 3715
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 3716
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3717
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3718
      .br (.eq (.var "w") (.lit 0)) 3722,   -- 3719
      .jmp 3749,   -- 3720
      .jmp 3722,   -- 3721
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3722
      .prim "preempt_disable",   -- 3723
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3724
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3725
      .br (.ne (.var "sv") (.var "tk")) 3730,   -- 3726
      .prim "pause",   -- 3727
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3728
      .jmp 3726,   -- 3729
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3730
      .br (.eq (.var "cnt") (.lit 0)) 3734,   -- 3731
      .assign "more" (.lit 0),   -- 3732
      .jmp 3744,   -- 3733
      .choose "t" (.lit 5),   -- 3734
      .load "m" (Ref.at "onts" (.var "t")),   -- 3735
      .br (.ne (.var "m") (.var "l")) 3740,   -- 3736
      .choose "t" (.lit 5),   -- 3737
      .load "m" (Ref.at "onts" (.var "t")),   -- 3738
      .jmp 3736,   -- 3739
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3740
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3741
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3742
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3743
      .br (.eq (.var "more") (.lit 0)) 3747,   -- 3744
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3745
      .jmp 3747,   -- 3746
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3747
      .prim "preempt_enable",   -- 3748
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 3749
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3750
      .br (.ne (.var "sn") (.var "ov")) 3755,   -- 3751
      .assign "ov" (.var "sn"),   -- 3752
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3753
      .jmp 3751,   -- 3754
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 3755
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3756
      .br (.ne (.var "sn") (.var "ov")) 3761,   -- 3757
      .assign "ov" (.var "sn"),   -- 3758
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3759
      .jmp 3757,   -- 3760
      .assign "pr" (.var "rb"),   -- 3761
      .jmp 3776,   -- 3762
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 3763
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3764
      .br (.ne (.var "sn") (.var "ov")) 3769,   -- 3765
      .assign "ov" (.var "sn"),   -- 3766
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3767
      .jmp 3765,   -- 3768
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 3769
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3770
      .br (.ne (.var "sn") (.var "ov")) 3775,   -- 3771
      .assign "ov" (.var "sn"),   -- 3772
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3773
      .jmp 3771,   -- 3774
      .assign "pr" (.var "ra"),   -- 3775
      .jmp 3777,   -- 3776
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 4105,   -- 3777
      .choose "go" (.lit 2),   -- 3778
      .br (.ne (.var "go") (.lit 0)) 3945,   -- 3779
      .assign "fdt" (.var "kT"),   -- 3780
      .assign "ra" (.var "kA"),   -- 3781
      .assign "rb" (.var "kB"),   -- 3782
      .assign "fa" (.var "kRd"),   -- 3783
      .assign "fb" (.var "kWr"),   -- 3784
      .assign "fd" (.var "ra"),   -- 3785
      .assign "l" (.var "fdt"),   -- 3786
      .assign "me" .cpu,   -- 3787
      .load "self" (Ref.at "current" (.var "me")),   -- 3788
      .br .tt 3825,   -- 3789
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3790
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3794,   -- 3791
      .jmp 3825,   -- 3792
      .jmp 3794,   -- 3793
      .load "st" (Ref.at "state" (.var "old")),   -- 3794
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3798,   -- 3795
      .prim "pause",   -- 3796
      .jmp 3824,   -- 3797
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3798
      .prim "preempt_disable",   -- 3799
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3800
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3801
      .br (.ne (.var "sv") (.var "tk")) 3806,   -- 3802
      .prim "pause",   -- 3803
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3804
      .jmp 3802,   -- 3805
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3806
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3807
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3813,   -- 3808
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3809
      .prim "preempt_enable",   -- 3810
      .jmp 3825,   -- 3811
      .jmp 3824,   -- 3812
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3813
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3814
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3815
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3816
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3817
      .load "st2" (Ref.at "state" (.var "self")),   -- 3818
      .br (.eq (.var "st2") (.lit 0)) 3823,   -- 3819
      .prim "pause",   -- 3820
      .load "st2" (Ref.at "state" (.var "self")),   -- 3821
      .jmp 3819,   -- 3822
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3823
      .jmp 3789,   -- 3824
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 3825
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3826
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3827
      .br (.eq (.var "w") (.lit 0)) 3831,   -- 3828
      .jmp 3858,   -- 3829
      .jmp 3831,   -- 3830
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3831
      .prim "preempt_disable",   -- 3832
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3833
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3834
      .br (.ne (.var "sv") (.var "tk")) 3839,   -- 3835
      .prim "pause",   -- 3836
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3837
      .jmp 3835,   -- 3838
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3839
      .br (.eq (.var "cnt") (.lit 0)) 3843,   -- 3840
      .assign "more" (.lit 0),   -- 3841
      .jmp 3853,   -- 3842
      .choose "t" (.lit 5),   -- 3843
      .load "m" (Ref.at "onts" (.var "t")),   -- 3844
      .br (.ne (.var "m") (.var "l")) 3849,   -- 3845
      .choose "t" (.lit 5),   -- 3846
      .load "m" (Ref.at "onts" (.var "t")),   -- 3847
      .jmp 3845,   -- 3848
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3849
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3850
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3851
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3852
      .br (.eq (.var "more") (.lit 0)) 3856,   -- 3853
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3854
      .jmp 3856,   -- 3855
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3856
      .prim "preempt_enable",   -- 3857
      .assign "fd" (.var "rb"),   -- 3858
      .assign "l" (.var "fdt"),   -- 3859
      .assign "me" .cpu,   -- 3860
      .load "self" (Ref.at "current" (.var "me")),   -- 3861
      .br .tt 3898,   -- 3862
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3863
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3867,   -- 3864
      .jmp 3898,   -- 3865
      .jmp 3867,   -- 3866
      .load "st" (Ref.at "state" (.var "old")),   -- 3867
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3871,   -- 3868
      .prim "pause",   -- 3869
      .jmp 3897,   -- 3870
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3871
      .prim "preempt_disable",   -- 3872
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3873
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3874
      .br (.ne (.var "sv") (.var "tk")) 3879,   -- 3875
      .prim "pause",   -- 3876
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3877
      .jmp 3875,   -- 3878
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3879
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3880
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3886,   -- 3881
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3882
      .prim "preempt_enable",   -- 3883
      .jmp 3898,   -- 3884
      .jmp 3897,   -- 3885
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3886
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3887
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3888
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3889
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3890
      .load "st2" (Ref.at "state" (.var "self")),   -- 3891
      .br (.eq (.var "st2") (.lit 0)) 3896,   -- 3892
      .prim "pause",   -- 3893
      .load "st2" (Ref.at "state" (.var "self")),   -- 3894
      .jmp 3892,   -- 3895
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3896
      .jmp 3862,   -- 3897
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 3898
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3899
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3900
      .br (.eq (.var "w") (.lit 0)) 3904,   -- 3901
      .jmp 3931,   -- 3902
      .jmp 3904,   -- 3903
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3904
      .prim "preempt_disable",   -- 3905
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3906
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3907
      .br (.ne (.var "sv") (.var "tk")) 3912,   -- 3908
      .prim "pause",   -- 3909
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3910
      .jmp 3908,   -- 3911
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 3912
      .br (.eq (.var "cnt") (.lit 0)) 3916,   -- 3913
      .assign "more" (.lit 0),   -- 3914
      .jmp 3926,   -- 3915
      .choose "t" (.lit 5),   -- 3916
      .load "m" (Ref.at "onts" (.var "t")),   -- 3917
      .br (.ne (.var "m") (.var "l")) 3922,   -- 3918
      .choose "t" (.lit 5),   -- 3919
      .load "m" (Ref.at "onts" (.var "t")),   -- 3920
      .jmp 3918,   -- 3921
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 3922
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 3923
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 3924
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 3925
      .br (.eq (.var "more") (.lit 0)) 3929,   -- 3926
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 3927
      .jmp 3929,   -- 3928
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3929
      .prim "preempt_enable",   -- 3930
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 3931
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3932
      .br (.ne (.var "sn") (.var "ov")) 3937,   -- 3933
      .assign "ov" (.var "sn"),   -- 3934
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3935
      .jmp 3933,   -- 3936
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 3937
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3938
      .br (.ne (.var "sn") (.var "ov")) 3943,   -- 3939
      .assign "ov" (.var "sn"),   -- 3940
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3941
      .jmp 3939,   -- 3942
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 3943
      .jmp 4104,   -- 3944
      .assign "fdt" (.var "kT"),   -- 3945
      .assign "ra" (.var "kA"),   -- 3946
      .assign "rb" (.var "kB"),   -- 3947
      .assign "fa" (.var "kRd"),   -- 3948
      .assign "fb" (.var "kWr"),   -- 3949
      .assign "fd" (.var "ra"),   -- 3950
      .assign "f" (.var "fa"),   -- 3951
      .choose "cloexec" (.lit 2),   -- 3952
      .assign "l" (.var "fdt"),   -- 3953
      .assign "me" .cpu,   -- 3954
      .load "self" (Ref.at "current" (.var "me")),   -- 3955
      .br .tt 3992,   -- 3956
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3957
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3961,   -- 3958
      .jmp 3992,   -- 3959
      .jmp 3961,   -- 3960
      .load "st" (Ref.at "state" (.var "old")),   -- 3961
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 3965,   -- 3962
      .prim "pause",   -- 3963
      .jmp 3991,   -- 3964
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 3965
      .prim "preempt_disable",   -- 3966
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 3967
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3968
      .br (.ne (.var "sv") (.var "tk")) 3973,   -- 3969
      .prim "pause",   -- 3970
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 3971
      .jmp 3969,   -- 3972
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 3973
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 3974
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 3980,   -- 3975
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3976
      .prim "preempt_enable",   -- 3977
      .jmp 3992,   -- 3978
      .jmp 3991,   -- 3979
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 3980
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 3981
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 3982
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 3983
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 3984
      .load "st2" (Ref.at "state" (.var "self")),   -- 3985
      .br (.eq (.var "st2") (.lit 0)) 3990,   -- 3986
      .prim "pause",   -- 3987
      .load "st2" (Ref.at "state" (.var "self")),   -- 3988
      .jmp 3986,   -- 3989
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3990
      .jmp 3956,   -- 3991
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 3992
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 3993
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 3994
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 3995
      .load "w" (Ref.at "waiters" (.var "l")),   -- 3996
      .br (.eq (.var "w") (.lit 0)) 4000,   -- 3997
      .jmp 4027,   -- 3998
      .jmp 4000,   -- 3999
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4000
      .prim "preempt_disable",   -- 4001
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4002
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4003
      .br (.ne (.var "sv") (.var "tk")) 4008,   -- 4004
      .prim "pause",   -- 4005
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4006
      .jmp 4004,   -- 4007
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4008
      .br (.eq (.var "cnt") (.lit 0)) 4012,   -- 4009
      .assign "more" (.lit 0),   -- 4010
      .jmp 4022,   -- 4011
      .choose "t" (.lit 5),   -- 4012
      .load "m" (Ref.at "onts" (.var "t")),   -- 4013
      .br (.ne (.var "m") (.var "l")) 4018,   -- 4014
      .choose "t" (.lit 5),   -- 4015
      .load "m" (Ref.at "onts" (.var "t")),   -- 4016
      .jmp 4014,   -- 4017
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4018
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4019
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4020
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 4021
      .br (.eq (.var "more") (.lit 0)) 4025,   -- 4022
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4023
      .jmp 4025,   -- 4024
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4025
      .prim "preempt_enable",   -- 4026
      .assign "fd" (.var "rb"),   -- 4027
      .assign "f" (.var "fb"),   -- 4028
      .choose "cloexec" (.lit 2),   -- 4029
      .assign "l" (.var "fdt"),   -- 4030
      .assign "me" .cpu,   -- 4031
      .load "self" (Ref.at "current" (.var "me")),   -- 4032
      .br .tt 4069,   -- 4033
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4034
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4038,   -- 4035
      .jmp 4069,   -- 4036
      .jmp 4038,   -- 4037
      .load "st" (Ref.at "state" (.var "old")),   -- 4038
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 4042,   -- 4039
      .prim "pause",   -- 4040
      .jmp 4068,   -- 4041
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4042
      .prim "preempt_disable",   -- 4043
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4044
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4045
      .br (.ne (.var "sv") (.var "tk")) 4050,   -- 4046
      .prim "pause",   -- 4047
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4048
      .jmp 4046,   -- 4049
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 4050
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 4051
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 4057,   -- 4052
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4053
      .prim "preempt_enable",   -- 4054
      .jmp 4069,   -- 4055
      .jmp 4068,   -- 4056
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 4057
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 4058
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 4059
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 4060
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4061
      .load "st2" (Ref.at "state" (.var "self")),   -- 4062
      .br (.eq (.var "st2") (.lit 0)) 4067,   -- 4063
      .prim "pause",   -- 4064
      .load "st2" (Ref.at "state" (.var "self")),   -- 4065
      .jmp 4063,   -- 4066
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 4067
      .jmp 4033,   -- 4068
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 4069
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 4070
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 4071
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 4072
      .load "w" (Ref.at "waiters" (.var "l")),   -- 4073
      .br (.eq (.var "w") (.lit 0)) 4077,   -- 4074
      .jmp 4104,   -- 4075
      .jmp 4077,   -- 4076
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 4077
      .prim "preempt_disable",   -- 4078
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 4079
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4080
      .br (.ne (.var "sv") (.var "tk")) 4085,   -- 4081
      .prim "pause",   -- 4082
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 4083
      .jmp 4081,   -- 4084
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 4085
      .br (.eq (.var "cnt") (.lit 0)) 4089,   -- 4086
      .assign "more" (.lit 0),   -- 4087
      .jmp 4099,   -- 4088
      .choose "t" (.lit 5),   -- 4089
      .load "m" (Ref.at "onts" (.var "t")),   -- 4090
      .br (.ne (.var "m") (.var "l")) 4095,   -- 4091
      .choose "t" (.lit 5),   -- 4092
      .load "m" (Ref.at "onts" (.var "t")),   -- 4093
      .jmp 4091,   -- 4094
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 4095
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 4096
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 4097
      .assign "more" (.sub (.var "cnt") (.lit 1)),   -- 4098
      .br (.eq (.var "more") (.lit 0)) 4102,   -- 4099
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 4100
      .jmp 4102,   -- 4101
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 4102
      .prim "preempt_enable",   -- 4103
      .jmp 4105,   -- 4104
      .jmp 4106,   -- 4105
      .jmp 2   -- 4106
    ]

set_option maxRecDepth 200000 in
theorem progR_eq : progR = progRL := by decide +kernel

theorem progRL_length : progRL.length = 4107 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The pc map onto files/calls_fd.lean's `prog`, printed from
`phiOf`, in rows of a hundred pcs, so that the kernel finds a pc's
place in two short walks. -/
def phiC : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 23, 23, 23,
    23, 23, 18, 19, 19, 19, 19, 19, 19, 19, 19, 20, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23,
    23, 23, 23, 23, 23, 24, 25, 26, 27, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29,
    29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 31, 32, 33,
    34, 35, 36, 37, 38],
   [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
    62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 76, 76, 76, 76, 76, 71, 72, 72, 72,
    72, 72, 72, 72, 72, 73, 74, 74, 74, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 77,
    78, 79, 80, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82,
    82, 82, 82, 82, 82, 82, 82, 82],
   [82, 82, 82, 82, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
    120, 121, 122, 123, 124, 125, 126, 127, 129, 129, 129, 129, 129, 129, 124, 125, 125, 125, 125,
    125, 125, 125, 125, 126, 127, 127, 127, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129,
    129, 129, 130, 131, 132, 133, 134, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135,
    135],
   [135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135,
    136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154,
    155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173,
    174, 175, 176, 177, 178, 179, 180, 182, 182, 182, 182, 182, 182, 177, 178, 178, 178, 178, 178,
    178, 178, 178, 179, 180, 180, 180, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182, 182,
    182, 183, 184, 185, 186],
   [187, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188,
    188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 188, 189, 190, 191, 192, 193,
    194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212,
    213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231,
    232, 233, 235, 235, 235, 235, 235, 235, 230, 231, 231, 231, 231, 231, 231, 231, 231, 232, 233,
    233, 233, 235, 235, 235],
   [235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 236, 237, 238, 239, 240, 241, 241, 241, 241,
    241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241, 241,
    241, 241, 241, 241, 241, 241, 241, 241, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251,
    252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 269, 269, 269,
    269, 269, 269, 264, 265, 265, 265, 265, 265, 265, 265, 265, 266, 267, 267, 267, 269, 269, 269,
    269, 269, 269, 269, 269],
   [269, 269, 269, 269, 269, 270, 271, 272, 273, 274, 275, 275, 275, 275, 275, 275, 275, 275, 275,
    275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275,
    275, 275, 275, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290,
    291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309,
    310, 311, 312, 313, 314, 315, 317, 317, 317, 317, 317, 317, 312, 313, 313, 313, 313, 313, 313,
    313, 313, 314, 315, 315],
   [315, 317, 317, 317, 317, 317, 317, 317, 317, 317, 317, 317, 317, 317, 318, 319, 320, 321, 322,
    322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322,
    322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 323, 324, 325, 326, 327, 328, 329,
    330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348,
    349, 350, 351, 352, 353, 354, 355, 356, 358, 358, 358, 358, 358, 358, 353, 354, 354, 354, 354,
    354, 354, 354, 354, 355],
   [356, 356, 356, 358, 358, 358, 358, 358, 358, 358, 358, 358, 358, 358, 358, 358, 359, 360, 361,
    362, 363, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364,
    364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 365, 366, 367, 368,
    369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387,
    388, 389, 390, 391, 392, 393, 394, 396, 396, 396, 396, 396, 396, 391, 392, 392, 392, 392, 392,
    392, 392, 392, 393, 394],
   [394, 394, 396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 397, 398, 399, 400,
    400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400,
    400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 401, 402, 403, 404, 405, 405, 405,
    405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405,
    405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414,
    415, 416, 416, 416, 416],
   [416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416,
    416, 416, 416, 416, 416, 416, 416, 416, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426,
    427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445,
    446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 460, 460, 460, 460, 460, 460,
    455, 456, 456, 456, 456, 456, 456, 456, 456, 457, 458, 458, 458, 460, 460, 460, 460, 460, 460,
    460, 460, 460, 460, 460],
   [460, 460, 461, 462, 463, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464,
    464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 465,
    466, 467, 468, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469,
    469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 470, 471, 472,
    473, 474, 475, 476, 477, 478, 479, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480,
    480, 480, 480, 480, 480],
   [480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 481, 482, 483, 484,
    485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503,
    504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522,
    523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541,
    542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 553, 553, 553, 553, 553, 553, 548, 549, 549,
    549, 549, 549, 549, 549],
   [549, 550, 551, 551, 551, 553, 553, 553, 553, 553, 553, 553, 553, 553, 553, 553, 553, 553, 554,
    555, 556, 557, 558, 559, 560, 561, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562,
    562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562,
    562, 563, 564, 565, 566, 567, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568,
    568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568, 568,
    569, 570, 571, 572, 573],
   [574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592,
    593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611,
    612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630,
    632, 632, 632, 632, 632, 632, 627, 628, 628, 628, 628, 628, 628, 628, 628, 629, 630, 630, 630,
    632, 632, 632, 632, 632, 632, 632, 632, 632, 632, 632, 632, 632, 633, 634, 635, 636, 637, 638,
    639, 640, 641, 642, 643],
   [644, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645,
    645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 646, 647, 648, 649, 650,
    651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669,
    670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688,
    689, 690, 691, 692, 694, 694, 694, 694, 694, 694, 689, 690, 690, 690, 690, 690, 690, 690, 690,
    691, 692, 692, 692, 694],
   [694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 695, 696, 697, 698, 699, 700, 701,
    702, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703,
    703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 704, 705, 706, 707, 708,
    709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709,
    709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 709, 710, 711, 712, 713, 714, 715,
    716, 717, 718, 719, 720],
   [721, 722, 723, 724, 725, 726, 727, 728, 729, 731, 731, 731, 731, 731, 731, 726, 727, 727, 727,
    727, 727, 727, 727, 727, 728, 729, 729, 729, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731,
    731, 731, 731, 732, 733, 734, 735, 736, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737,
    737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737, 737,
    737, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 755,
    755, 755, 755, 755, 755],
   [750, 751, 751, 751, 751, 751, 751, 751, 751, 752, 753, 753, 753, 755, 755, 755, 755, 755, 755,
    755, 755, 755, 755, 755, 755, 755, 756, 757, 758, 759, 760, 760, 760, 760, 760, 760, 760, 760,
    760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760, 760,
    760, 760, 760, 760, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774,
    775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 788, 788, 788, 788, 788, 788, 783,
    784, 784, 784, 784, 784],
   [784, 784, 784, 785, 786, 786, 786, 788, 788, 788, 788, 788, 788, 788, 788, 788, 788, 788, 788,
    788, 789, 790, 791, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792,
    792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 792, 793, 794,
    795, 796, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797,
    797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 798, 799, 800, 801,
    802, 803, 804, 805, 806],
   [807, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808,
    808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 808, 809, 810, 811, 812, 813,
    814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832,
    834, 834, 834, 834, 834, 834, 829, 830, 830, 830, 830, 830, 830, 830, 830, 831, 832, 832, 832,
    834, 834, 834, 834, 834, 834, 834, 834, 834, 834, 834, 834, 834, 835, 836, 837, 838, 839, 840,
    840, 840, 840, 840, 840],
   [840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840, 840,
    840, 840, 840, 840, 840, 840, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852,
    853, 854, 855, 856, 858, 858, 858, 858, 858, 858, 853, 854, 854, 854, 854, 854, 854, 854, 854,
    855, 856, 856, 856, 858, 858, 858, 858, 858, 858, 858, 858, 858, 858, 858, 858, 858, 859, 860,
    861, 862, 863, 864, 865, 865, 865, 865, 865, 865, 865, 865, 865, 865, 865, 865, 865, 865, 865,
    865, 865, 865, 865, 865],
   [865, 865, 865, 865, 865, 865, 865, 865, 865, 865, 865, 865, 866, 867, 868, 869, 870, 871, 872,
    873, 874, 875, 876, 877, 878, 879, 880, 881, 883, 883, 883, 883, 883, 883, 878, 879, 879, 879,
    879, 879, 879, 879, 879, 880, 881, 881, 881, 883, 883, 883, 883, 883, 883, 883, 883, 883, 883,
    883, 883, 883, 884, 885, 886, 887, 888, 889, 890, 891, 891, 891, 891, 891, 891, 891, 891, 891,
    891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891,
    891, 891, 891, 891, 892],
   [893, 894, 895, 896, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897,
    897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 897, 898, 899,
    900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 914, 914, 914, 914, 914, 914,
    909, 910, 910, 910, 910, 910, 910, 910, 910, 911, 912, 912, 912, 914, 914, 914, 914, 914, 914,
    914, 914, 914, 914, 914, 914, 914, 915, 916, 917, 918, 919, 920, 921, 922, 922, 922, 922, 922,
    922, 922, 922, 922, 922],
   [922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922, 922,
    922, 922, 922, 923, 924, 925, 926, 927, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928,
    928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928, 928,
    928, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945,
    946, 947, 948, 949, 950, 951, 952, 954, 954, 954, 954, 954, 954, 949, 950, 950, 950, 950, 950,
    950, 950, 950, 951, 952],
   [952, 952, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 954, 955, 956, 957, 958,
    959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959,
    959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 959, 960, 961, 962, 963, 964, 965,
    966, 968, 968, 968, 968, 968, 968, 963, 964, 964, 964, 964, 964, 964, 964, 964, 965, 966, 966,
    966, 968, 968, 968, 968, 968, 968, 968, 968, 968, 968, 968, 968, 968, 969, 970, 971, 971, 971,
    971, 971, 971, 971, 971],
   [971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971,
    971, 971, 971, 971, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985,
    986, 987, 989, 989, 989, 989, 989, 989, 984, 985, 985, 985, 985, 985, 985, 985, 985, 986, 987,
    987, 987, 989, 989, 989, 989, 989, 989, 989, 989, 989, 989, 989, 989, 989, 990, 991, 992, 993,
    994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002],
   [1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002, 1002,
    1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016,
    1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031,
    1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046,
    1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061,
    1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1074, 1074, 1074, 1074,
    1074, 1074, 1069, 1070, 1070, 1070, 1070, 1070, 1070, 1070],
   [1070, 1071, 1072, 1072, 1072, 1074, 1074, 1074, 1074, 1074, 1074, 1074, 1074, 1074, 1074,
    1074, 1074, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1080, 1080, 1080, 1080, 1080, 1080,
    1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080,
    1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1080, 1081, 1082, 1083, 1084, 1085,
    1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1096, 1096, 1096, 1096, 1096, 1096,
    1091, 1092, 1092, 1092, 1092, 1092, 1092, 1092, 1092, 1093, 1094, 1094, 1094, 1096, 1096,
    1096, 1096, 1096, 1096, 1096, 1096, 1096, 1096, 1096, 1096],
   [1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1105, 1105, 1105, 1105, 1105,
    1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105,
    1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1105, 1106, 1107, 1108, 1109,
    1110, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111,
    1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111, 1111,
    1111, 1111, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123,
    1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133],
   [1134, 1135, 1136, 1137, 1139, 1139, 1139, 1139, 1139, 1139, 1134, 1135, 1135, 1135, 1135,
    1135, 1135, 1135, 1135, 1136, 1137, 1137, 1137, 1139, 1139, 1139, 1139, 1139, 1139, 1139,
    1139, 1139, 1139, 1139, 1139, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1145, 1145, 1145,
    1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145,
    1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1145, 1146, 1147,
    1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162,
    1163, 1164, 1165, 1166, 1167, 1168, 1169, 1171, 1171, 1171],
   [1171, 1171, 1171, 1166, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1168, 1169, 1169,
    1169, 1171, 1171, 1171, 1171, 1171, 1171, 1171, 1171, 1171, 1171, 1171, 1171, 1171, 1172,
    1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180,
    1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180,
    1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1180, 1181, 1182, 1183, 1184, 1185, 1186,
    1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186,
    1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186, 1186],
   [1186, 1186, 1186, 1186, 1186, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195,
    1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1209, 1209, 1209,
    1209, 1209, 1209, 1204, 1205, 1205, 1205, 1205, 1205, 1205, 1205, 1205, 1206, 1207, 1207,
    1207, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1209, 1210,
    1211, 1212, 1213, 1214, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215,
    1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215,
    1215, 1215, 1215, 1215, 1215, 1215, 1216, 1217, 1218, 1219],
   [1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1229, 1229, 1229, 1229, 1229, 1229, 1224,
    1225, 1225, 1225, 1225, 1225, 1225, 1225, 1225, 1226, 1227, 1227, 1227, 1229, 1229, 1229,
    1229, 1229, 1229, 1229, 1229, 1229, 1229, 1229, 1229, 1229, 1230, 1231, 1232, 1233, 1234,
    1235, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236,
    1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236, 1236,
    1236, 1236, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1248,
    1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258],
   [1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273,
    1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288,
    1289, 1290, 1291, 1292, 1293, 1294, 1295, 1297, 1297, 1297, 1297, 1297, 1297, 1292, 1293,
    1293, 1293, 1293, 1293, 1293, 1293, 1293, 1294, 1295, 1295, 1295, 1297, 1297, 1297, 1297,
    1297, 1297, 1297, 1297, 1297, 1297, 1297, 1297, 1297, 1298, 1299, 1300, 1301, 1302, 1303,
    1304, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305,
    1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305],
   [1305, 1305, 1305, 1305, 1305, 1305, 1305, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1311,
    1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311,
    1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311, 1311,
    1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1323, 1324, 1326, 1326,
    1326, 1326, 1326, 1326, 1321, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1322, 1323, 1324,
    1324, 1324, 1326, 1326, 1326, 1326, 1326, 1326, 1326, 1326, 1326, 1326, 1326, 1326, 1326,
    1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1334, 1334],
   [1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334,
    1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1334, 1335,
    1336, 1337, 1338, 1339, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340,
    1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340, 1340,
    1340, 1340, 1340, 1340, 1340, 1340, 1341, 1342, 1343, 1344, 1345, 1346, 1347, 1348, 1349,
    1350, 1351, 1352, 1353, 1354, 1355, 1356, 1357, 1358, 1360, 1360, 1360, 1360, 1360, 1360,
    1355, 1356, 1356, 1356, 1356, 1356, 1356, 1356, 1356, 1357],
   [1358, 1358, 1358, 1360, 1360, 1360, 1360, 1360, 1360, 1360, 1360, 1360, 1360, 1360, 1360,
    1360, 1361, 1362, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363,
    1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363,
    1363, 1363, 1363, 1363, 1363, 1364, 1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373,
    1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386, 1387, 1388,
    1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403,
    1404, 1405, 1406, 1408, 1408, 1408, 1408, 1408, 1408, 1403],
   [1404, 1404, 1404, 1404, 1404, 1404, 1404, 1404, 1405, 1406, 1406, 1406, 1408, 1408, 1408,
    1408, 1408, 1408, 1408, 1408, 1408, 1408, 1408, 1408, 1408, 1409, 1410, 1411, 1411, 1411,
    1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411,
    1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1411, 1412,
    1413, 1414, 1415, 1416, 1417, 1418, 1420, 1420, 1420, 1420, 1420, 1420, 1415, 1416, 1416,
    1416, 1416, 1416, 1416, 1416, 1416, 1417, 1418, 1418, 1418, 1420, 1420, 1420, 1420, 1420,
    1420, 1420, 1420, 1420, 1420, 1420, 1420, 1420, 1421, 1422],
   [1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423,
    1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423, 1423,
    1423, 1423, 1424, 1425, 1426, 1427, 1428, 1429, 1430, 1431, 1432, 1433, 1434, 1435, 1436,
    1437, 1438, 1439, 1440, 1441, 1442, 1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451,
    1453, 1453, 1453, 1453, 1453, 1453, 1448, 1449, 1449, 1449, 1449, 1449, 1449, 1449, 1449,
    1450, 1451, 1451, 1451, 1453, 1453, 1453, 1453, 1453, 1453, 1453, 1453, 1453, 1453, 1453,
    1453, 1453, 1454, 1455, 1456, 1457, 1458, 1458, 1458, 1458],
   [1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458,
    1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1458, 1459, 1460,
    1461, 1462, 1463, 1464, 1465, 1466, 1467, 1469, 1469, 1469, 1469, 1469, 1469, 1464, 1465,
    1465, 1465, 1465, 1465, 1465, 1465, 1465, 1466, 1467, 1467, 1467, 1469, 1469, 1469, 1469,
    1469, 1469, 1469, 1469, 1469, 1469, 1469, 1469, 1469, 1470, 1471, 1472, 1473, 1474, 1474,
    1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474,
    1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474, 1474],
   [1474, 1474, 1474, 1474, 1474, 1475, 1476]]

/-- The projection: every word and local but the lock's private ones;
the pc map `phiC`. -/
def rc : RMap :=
  { keepW := fun w => !(w == "waiters" || w == "state" || w == "onts" || w == "nwait" ||
                        w == "blk" || w == "lk_next" || w == "lk_owner")
    keepL := fun x => !(x == "st" || x == "b" || x == "tk" || x == "sv" || x == "st2" ||
                        x == "w" || x == "more" || x == "cnt" || x == "t" || x == "m" ||
                        x == "wo" || x == "_")
    φ := fun p => (phiC.getD (p / 100) []).getD (p % 100) 1477 }

-- The map is `phiOf`'s, at every pc of the program.
#guard
  let ph := Fd.phiOf (CallsFd.test acquire release) (CallsFd.test absAcquire absRelease) 0
  ph.length == 4107 && (List.range 4107).all fun p => rc.φ p == ph.getD p 0

theorem phi0 : rc.φ 0 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem respects_ok : respects rc CallsFd.prog = true := by
  rw [CallsFd.prog_eq]; decide +kernel

/-! ## A check down a segment of a listing

The kernel walks a listing of four thousand instructions slowly by
index: a check at each pc of a chunk runs instead down the chunk
itself, `(P.drop lo).take len`, and `segAll_at` reads it at a pc. -/

/-- `f` holds at each instruction of `L`, numbered from `p`. -/
def segAll (f : Nat → Instr → Bool) : List Instr → Nat → Bool
  | [], _ => true
  | ins :: r, p => f p ins && segAll f r (p + 1)

theorem segAll_get {f : Nat → Instr → Bool} :
    ∀ {L : List Instr} {p : Nat}, segAll f L p = true →
      ∀ j ins, L[j]? = some ins → f (p + j) ins = true
  | [], _, _, _, _, h => by simp at h
  | a :: r, p, h, j, ins, hj => by
    simp only [segAll, Bool.and_eq_true] at h
    cases j with
    | zero => simp at hj; subst hj; simpa using h.1
    | succ j =>
      have := segAll_get h.2 j ins (by simpa using hj)
      rwa [show p + 1 + j = p + (j + 1) by omega] at this

theorem segAll_at {f : Nat → Instr → Bool} {P : List Instr} {lo len p : Nat}
    (h : segAll f ((P.drop lo).take len) lo = true) (h1 : lo ≤ p) (h2 : p < lo + len)
    {ins : Instr} (hp : P[p]? = some ins) : f p ins = true := by
  have e : ((P.drop lo).take len)[p - lo]? = some ins := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      show lo + (p - lo) = p by omega]
    exact hp
  have := segAll_get h (p - lo) ins e
  rwa [show lo + (p - lo) = p by omega] at this

/-- `simOK`'s test of one instruction. -/
def simIns (p : Nat) (ins : Instr) : Bool :=
  stutterOK rc p ins || matchOK rc CallsFd.progL p ins

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation. -/

set_option maxRecDepth 100000 in
theorem sim_chunk0 : segAll simIns ((progRL.drop 0).take 100) 0 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk1 : segAll simIns ((progRL.drop 100).take 100) 100 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk2 : segAll simIns ((progRL.drop 200).take 100) 200 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk3 : segAll simIns ((progRL.drop 300).take 100) 300 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk4 : segAll simIns ((progRL.drop 400).take 100) 400 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk5 : segAll simIns ((progRL.drop 500).take 100) 500 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk6 : segAll simIns ((progRL.drop 600).take 100) 600 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk7 : segAll simIns ((progRL.drop 700).take 100) 700 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk8 : segAll simIns ((progRL.drop 800).take 100) 800 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk9 : segAll simIns ((progRL.drop 900).take 100) 900 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk10 : segAll simIns ((progRL.drop 1000).take 100) 1000 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk11 : segAll simIns ((progRL.drop 1100).take 100) 1100 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk12 : segAll simIns ((progRL.drop 1200).take 100) 1200 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk13 : segAll simIns ((progRL.drop 1300).take 100) 1300 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk14 : segAll simIns ((progRL.drop 1400).take 100) 1400 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk15 : segAll simIns ((progRL.drop 1500).take 100) 1500 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk16 : segAll simIns ((progRL.drop 1600).take 100) 1600 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk17 : segAll simIns ((progRL.drop 1700).take 100) 1700 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk18 : segAll simIns ((progRL.drop 1800).take 100) 1800 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk19 : segAll simIns ((progRL.drop 1900).take 100) 1900 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk20 : segAll simIns ((progRL.drop 2000).take 100) 2000 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk21 : segAll simIns ((progRL.drop 2100).take 100) 2100 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk22 : segAll simIns ((progRL.drop 2200).take 100) 2200 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk23 : segAll simIns ((progRL.drop 2300).take 100) 2300 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk24 : segAll simIns ((progRL.drop 2400).take 100) 2400 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk25 : segAll simIns ((progRL.drop 2500).take 100) 2500 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk26 : segAll simIns ((progRL.drop 2600).take 100) 2600 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk27 : segAll simIns ((progRL.drop 2700).take 100) 2700 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk28 : segAll simIns ((progRL.drop 2800).take 100) 2800 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk29 : segAll simIns ((progRL.drop 2900).take 100) 2900 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk30 : segAll simIns ((progRL.drop 3000).take 100) 3000 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk31 : segAll simIns ((progRL.drop 3100).take 100) 3100 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk32 : segAll simIns ((progRL.drop 3200).take 100) 3200 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk33 : segAll simIns ((progRL.drop 3300).take 100) 3300 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk34 : segAll simIns ((progRL.drop 3400).take 100) 3400 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk35 : segAll simIns ((progRL.drop 3500).take 100) 3500 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk36 : segAll simIns ((progRL.drop 3600).take 100) 3600 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk37 : segAll simIns ((progRL.drop 3700).take 100) 3700 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk38 : segAll simIns ((progRL.drop 3800).take 100) 3800 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk39 : segAll simIns ((progRL.drop 3900).take 100) 3900 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk40 : segAll simIns ((progRL.drop 4000).take 100) 4000 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem sim_chunk41 : segAll simIns ((progRL.drop 4100).take 7) 4100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sim_ok : simOK rc progR CallsFd.prog = true := by
  rw [progR_eq, CallsFd.prog_eq]
  unfold simOK
  rw [List.all_eq_true]
  intro p hp
  have hp' : p < 4107 := by
    have := List.mem_range.1 hp
    rw [progRL_length] at this
    exact this
  cases hins : progRL[p]? with
  | none => rfl
  | some ins =>
    show simIns p ins = true
    by_cases h0 : p < 100
    · exact segAll_at sim_chunk0 (by omega) (by omega) hins
    by_cases h1 : p < 200
    · exact segAll_at sim_chunk1 (by omega) (by omega) hins
    by_cases h2 : p < 300
    · exact segAll_at sim_chunk2 (by omega) (by omega) hins
    by_cases h3 : p < 400
    · exact segAll_at sim_chunk3 (by omega) (by omega) hins
    by_cases h4 : p < 500
    · exact segAll_at sim_chunk4 (by omega) (by omega) hins
    by_cases h5 : p < 600
    · exact segAll_at sim_chunk5 (by omega) (by omega) hins
    by_cases h6 : p < 700
    · exact segAll_at sim_chunk6 (by omega) (by omega) hins
    by_cases h7 : p < 800
    · exact segAll_at sim_chunk7 (by omega) (by omega) hins
    by_cases h8 : p < 900
    · exact segAll_at sim_chunk8 (by omega) (by omega) hins
    by_cases h9 : p < 1000
    · exact segAll_at sim_chunk9 (by omega) (by omega) hins
    by_cases h10 : p < 1100
    · exact segAll_at sim_chunk10 (by omega) (by omega) hins
    by_cases h11 : p < 1200
    · exact segAll_at sim_chunk11 (by omega) (by omega) hins
    by_cases h12 : p < 1300
    · exact segAll_at sim_chunk12 (by omega) (by omega) hins
    by_cases h13 : p < 1400
    · exact segAll_at sim_chunk13 (by omega) (by omega) hins
    by_cases h14 : p < 1500
    · exact segAll_at sim_chunk14 (by omega) (by omega) hins
    by_cases h15 : p < 1600
    · exact segAll_at sim_chunk15 (by omega) (by omega) hins
    by_cases h16 : p < 1700
    · exact segAll_at sim_chunk16 (by omega) (by omega) hins
    by_cases h17 : p < 1800
    · exact segAll_at sim_chunk17 (by omega) (by omega) hins
    by_cases h18 : p < 1900
    · exact segAll_at sim_chunk18 (by omega) (by omega) hins
    by_cases h19 : p < 2000
    · exact segAll_at sim_chunk19 (by omega) (by omega) hins
    by_cases h20 : p < 2100
    · exact segAll_at sim_chunk20 (by omega) (by omega) hins
    by_cases h21 : p < 2200
    · exact segAll_at sim_chunk21 (by omega) (by omega) hins
    by_cases h22 : p < 2300
    · exact segAll_at sim_chunk22 (by omega) (by omega) hins
    by_cases h23 : p < 2400
    · exact segAll_at sim_chunk23 (by omega) (by omega) hins
    by_cases h24 : p < 2500
    · exact segAll_at sim_chunk24 (by omega) (by omega) hins
    by_cases h25 : p < 2600
    · exact segAll_at sim_chunk25 (by omega) (by omega) hins
    by_cases h26 : p < 2700
    · exact segAll_at sim_chunk26 (by omega) (by omega) hins
    by_cases h27 : p < 2800
    · exact segAll_at sim_chunk27 (by omega) (by omega) hins
    by_cases h28 : p < 2900
    · exact segAll_at sim_chunk28 (by omega) (by omega) hins
    by_cases h29 : p < 3000
    · exact segAll_at sim_chunk29 (by omega) (by omega) hins
    by_cases h30 : p < 3100
    · exact segAll_at sim_chunk30 (by omega) (by omega) hins
    by_cases h31 : p < 3200
    · exact segAll_at sim_chunk31 (by omega) (by omega) hins
    by_cases h32 : p < 3300
    · exact segAll_at sim_chunk32 (by omega) (by omega) hins
    by_cases h33 : p < 3400
    · exact segAll_at sim_chunk33 (by omega) (by omega) hins
    by_cases h34 : p < 3500
    · exact segAll_at sim_chunk34 (by omega) (by omega) hins
    by_cases h35 : p < 3600
    · exact segAll_at sim_chunk35 (by omega) (by omega) hins
    by_cases h36 : p < 3700
    · exact segAll_at sim_chunk36 (by omega) (by omega) hins
    by_cases h37 : p < 3800
    · exact segAll_at sim_chunk37 (by omega) (by omega) hins
    by_cases h38 : p < 3900
    · exact segAll_at sim_chunk38 (by omega) (by omega) hins
    by_cases h39 : p < 4000
    · exact segAll_at sim_chunk39 (by omega) (by omega) hins
    by_cases h40 : p < 4100
    · exact segAll_at sim_chunk40 (by omega) (by omega) hins
    exact segAll_at sim_chunk41 (by omega) (by omega) hins

end Files.CallsFdC
