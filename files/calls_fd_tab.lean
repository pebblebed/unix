-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fd
import files.fd_inv
import model.Sim

/-!
# files/calls_fd_tab.lean

The joined program of files/calls_fd.lean as a literal, the pc map
onto files/fd.lean's program as a literal, and the check of every
instruction against that program, by evaluation (PLAN.md, grain c10;
files/calls_fd_sim.lean has the simulation these feed).

Each instruction of the joined program is one of three kinds (`cls`):

* a stutter (model/Refine.lean's `stutterOK`): it writes no word and
  no local fd.lean's program has, and stays at the same place of that
  program. The calls' own instructions between the get and the put
  are these: the O_PATH test, the check, the position lock, the use,
  the results. So that they touch nothing the table's invariant reads
  is checked of the text here, not taken from a contract;
* a match (`matchOK`): it is the instruction fd.lean's program has at
  the mapped place, with its successors mapped to that instruction's.
  The lookup, the put's decrement, and the whole of fd.lean's round
  are these;
* one of eight named places where fd.lean's program takes steps the
  call's text does not have (`glueOp`, `glueTab`, `glueNull`), argued
  in files/calls_fd_sim.lean: the choice of fd.lean's sixth
  operation, the test for a table, and each call's test for a file.

The literals are printed from files/calls_fd.lean's `prog` and
`phiAll` (`prog_eq`, and the `#guard`, keep them together).
-/

set_option warningAsError true

namespace Files.CallsFd
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

set_option maxRecDepth 100000 in
/-- The joined program as a literal. -/
def progL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 753,   -- 2
      .choose "again" (.lit 2),   -- 3
      .br (.ne (.var "again") (.lit 0)) 297,   -- 4
      .assign "op" (.lit 6),   -- 5
      .br (.ne (.var "tab") (.lit 0)) 295,   -- 6
      .assign "fdt" (.var "tab"),   -- 7
      .choose "fd" (.lit 129),   -- 8
      .choose "which" (.lit 6),   -- 9
      .br (.eq (.var "which") (.lit 0)) 63,   -- 10
      .assign "f" (.sym "NULL" 0),   -- 11
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 28,   -- 12
      .assign "l" (.var "fdt"),   -- 13
      .assign "me" .cpu,   -- 14
      .load "self" (Ref.at "current" (.var "me")),   -- 15
      .br .tt 22,   -- 16
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 17
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 21,   -- 18
      .jmp 22,   -- 19
      .jmp 21,   -- 20
      .jmp 16,   -- 21
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 22
      .br (.ne (.var "f") (.sym "NULL" 0)) 26,   -- 23
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 24
      .jmp 26,   -- 25
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 26
      .jmp 28,   -- 27
      .assign "pf" (.var "f"),   -- 28
      .br (.eq (.var "f") (.sym "NULL" 0)) 32,   -- 29
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 30
      .jmp 62,   -- 31
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 32
      .br (.ne (.var "pa") (.lit 0)) 36,   -- 33
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 34
      .jmp 52,   -- 35
      .load "cok" (Ref.at "achk" (.var "f")),   -- 36
      .br (.eq (.var "cok") (.lit 0)) 40,   -- 37
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 38
      .jmp 52,   -- 39
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 40
      .br (.ne (.var "ps") (.lit 0)) 44,   -- 41
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 42
      .jmp 44,   -- 43
      .assign "acqU" (.var "acq"),   -- 44
      .assign "relU" (.var "rel"),   -- 45
      .assign "used" (.add (.var "used") (.lit 1)),   -- 46
      .load "cr" (Ref.at "ause" (.var "f")),   -- 47
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 48
      .br (.ne (.var "ps") (.lit 0)) 52,   -- 49
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 50
      .jmp 52,   -- 51
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 52
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 53
      .br (.ne (.var "sn") (.var "ov")) 58,   -- 54
      .assign "ov" (.var "sn"),   -- 55
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 56
      .jmp 54,   -- 57
      .assign "pf" (.lit 0),   -- 58
      .assign "g_" (.lit 0),   -- 59
      .assign "g_" (.lit 0),   -- 60
      .assign "g_" (.lit 0),   -- 61
      .jmp 294,   -- 62
      .br (.eq (.var "which") (.lit 1)) 116,   -- 63
      .assign "f" (.sym "NULL" 0),   -- 64
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 81,   -- 65
      .assign "l" (.var "fdt"),   -- 66
      .assign "me" .cpu,   -- 67
      .load "self" (Ref.at "current" (.var "me")),   -- 68
      .br .tt 75,   -- 69
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 70
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 74,   -- 71
      .jmp 75,   -- 72
      .jmp 74,   -- 73
      .jmp 69,   -- 74
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 75
      .br (.ne (.var "f") (.sym "NULL" 0)) 79,   -- 76
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 77
      .jmp 79,   -- 78
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 79
      .jmp 81,   -- 80
      .assign "pf" (.var "f"),   -- 81
      .br (.eq (.var "f") (.sym "NULL" 0)) 85,   -- 82
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 83
      .jmp 115,   -- 84
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 85
      .br (.ne (.var "pa") (.lit 0)) 89,   -- 86
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 87
      .jmp 105,   -- 88
      .load "cok" (Ref.at "achk" (.var "f")),   -- 89
      .br (.eq (.var "cok") (.lit 0)) 93,   -- 90
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 91
      .jmp 105,   -- 92
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 93
      .br (.ne (.var "ps") (.lit 0)) 97,   -- 94
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 95
      .jmp 97,   -- 96
      .assign "acqU" (.var "acq"),   -- 97
      .assign "relU" (.var "rel"),   -- 98
      .assign "used" (.add (.var "used") (.lit 1)),   -- 99
      .load "cr" (Ref.at "ause" (.var "f")),   -- 100
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 101
      .br (.ne (.var "ps") (.lit 0)) 105,   -- 102
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 103
      .jmp 105,   -- 104
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 105
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 106
      .br (.ne (.var "sn") (.var "ov")) 111,   -- 107
      .assign "ov" (.var "sn"),   -- 108
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 109
      .jmp 107,   -- 110
      .assign "pf" (.lit 0),   -- 111
      .assign "g_" (.lit 0),   -- 112
      .assign "g_" (.lit 0),   -- 113
      .assign "g_" (.lit 0),   -- 114
      .jmp 294,   -- 115
      .br (.eq (.var "which") (.lit 2)) 169,   -- 116
      .assign "f" (.sym "NULL" 0),   -- 117
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 134,   -- 118
      .assign "l" (.var "fdt"),   -- 119
      .assign "me" .cpu,   -- 120
      .load "self" (Ref.at "current" (.var "me")),   -- 121
      .br .tt 128,   -- 122
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 123
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 127,   -- 124
      .jmp 128,   -- 125
      .jmp 127,   -- 126
      .jmp 122,   -- 127
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 128
      .br (.ne (.var "f") (.sym "NULL" 0)) 132,   -- 129
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 130
      .jmp 132,   -- 131
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 132
      .jmp 134,   -- 133
      .assign "pf" (.var "f"),   -- 134
      .br (.eq (.var "f") (.sym "NULL" 0)) 138,   -- 135
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 136
      .jmp 168,   -- 137
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 138
      .br (.ne (.var "pa") (.lit 0)) 142,   -- 139
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 140
      .jmp 158,   -- 141
      .load "cok" (Ref.at "achk" (.var "f")),   -- 142
      .br (.eq (.var "cok") (.lit 0)) 146,   -- 143
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 144
      .jmp 158,   -- 145
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 146
      .br (.ne (.var "ps") (.lit 0)) 150,   -- 147
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 148
      .jmp 150,   -- 149
      .assign "acqU" (.var "acq"),   -- 150
      .assign "relU" (.var "rel"),   -- 151
      .assign "used" (.add (.var "used") (.lit 1)),   -- 152
      .load "cr" (Ref.at "ause" (.var "f")),   -- 153
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 154
      .br (.ne (.var "ps") (.lit 0)) 158,   -- 155
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 156
      .jmp 158,   -- 157
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 158
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 159
      .br (.ne (.var "sn") (.var "ov")) 164,   -- 160
      .assign "ov" (.var "sn"),   -- 161
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 162
      .jmp 160,   -- 163
      .assign "pf" (.lit 0),   -- 164
      .assign "g_" (.lit 0),   -- 165
      .assign "g_" (.lit 0),   -- 166
      .assign "g_" (.lit 0),   -- 167
      .jmp 294,   -- 168
      .br (.eq (.var "which") (.lit 3)) 222,   -- 169
      .assign "f" (.sym "NULL" 0),   -- 170
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 187,   -- 171
      .assign "l" (.var "fdt"),   -- 172
      .assign "me" .cpu,   -- 173
      .load "self" (Ref.at "current" (.var "me")),   -- 174
      .br .tt 181,   -- 175
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 176
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 180,   -- 177
      .jmp 181,   -- 178
      .jmp 180,   -- 179
      .jmp 175,   -- 180
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 181
      .br (.ne (.var "f") (.sym "NULL" 0)) 185,   -- 182
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 183
      .jmp 185,   -- 184
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 185
      .jmp 187,   -- 186
      .assign "pf" (.var "f"),   -- 187
      .br (.eq (.var "f") (.sym "NULL" 0)) 191,   -- 188
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 189
      .jmp 221,   -- 190
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 191
      .br (.ne (.var "pa") (.lit 0)) 195,   -- 192
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 193
      .jmp 211,   -- 194
      .load "cok" (Ref.at "achk" (.var "f")),   -- 195
      .br (.eq (.var "cok") (.lit 0)) 199,   -- 196
      .assign "cr" (.sym "ERR(ESPIPE)" 18446744073709551587),   -- 197
      .jmp 211,   -- 198
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 199
      .br (.ne (.var "ps") (.lit 0)) 203,   -- 200
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 201
      .jmp 203,   -- 202
      .assign "acqU" (.var "acq"),   -- 203
      .assign "relU" (.var "rel"),   -- 204
      .assign "used" (.add (.var "used") (.lit 1)),   -- 205
      .load "cr" (Ref.at "ause" (.var "f")),   -- 206
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 207
      .br (.ne (.var "ps") (.lit 0)) 211,   -- 208
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 209
      .jmp 211,   -- 210
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 211
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 212
      .br (.ne (.var "sn") (.var "ov")) 217,   -- 213
      .assign "ov" (.var "sn"),   -- 214
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 215
      .jmp 213,   -- 216
      .assign "pf" (.lit 0),   -- 217
      .assign "g_" (.lit 0),   -- 218
      .assign "g_" (.lit 0),   -- 219
      .assign "g_" (.lit 0),   -- 220
      .jmp 294,   -- 221
      .br (.eq (.var "which") (.lit 4)) 257,   -- 222
      .assign "f" (.sym "NULL" 0),   -- 223
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 240,   -- 224
      .assign "l" (.var "fdt"),   -- 225
      .assign "me" .cpu,   -- 226
      .load "self" (Ref.at "current" (.var "me")),   -- 227
      .br .tt 234,   -- 228
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 229
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 233,   -- 230
      .jmp 234,   -- 231
      .jmp 233,   -- 232
      .jmp 228,   -- 233
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 234
      .br (.ne (.var "f") (.sym "NULL" 0)) 238,   -- 235
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 236
      .jmp 238,   -- 237
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 238
      .jmp 240,   -- 239
      .assign "pf" (.var "f"),   -- 240
      .br (.eq (.var "f") (.sym "NULL" 0)) 244,   -- 241
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 242
      .jmp 256,   -- 243
      .assign "used" (.add (.var "used") (.lit 1)),   -- 244
      .load "cr" (Ref.at "ause" (.var "f")),   -- 245
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 246
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 247
      .br (.ne (.var "sn") (.var "ov")) 252,   -- 248
      .assign "ov" (.var "sn"),   -- 249
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 250
      .jmp 248,   -- 251
      .assign "pf" (.lit 0),   -- 252
      .assign "g_" (.lit 0),   -- 253
      .assign "g_" (.lit 0),   -- 254
      .assign "g_" (.lit 0),   -- 255
      .jmp 294,   -- 256
      .assign "f" (.sym "NULL" 0),   -- 257
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 274,   -- 258
      .assign "l" (.var "fdt"),   -- 259
      .assign "me" .cpu,   -- 260
      .load "self" (Ref.at "current" (.var "me")),   -- 261
      .br .tt 268,   -- 262
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 263
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 267,   -- 264
      .jmp 268,   -- 265
      .jmp 267,   -- 266
      .jmp 262,   -- 267
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 268
      .br (.ne (.var "f") (.sym "NULL" 0)) 272,   -- 269
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 270
      .jmp 272,   -- 271
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 272
      .jmp 274,   -- 273
      .assign "pf" (.var "f"),   -- 274
      .br (.eq (.var "f") (.sym "NULL" 0)) 278,   -- 275
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 276
      .jmp 294,   -- 277
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 278
      .br (.ne (.var "pa") (.lit 0)) 282,   -- 279
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 280
      .jmp 284,   -- 281
      .assign "used" (.add (.var "used") (.lit 1)),   -- 282
      .load "cr" (Ref.at "ause" (.var "f")),   -- 283
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 284
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 285
      .br (.ne (.var "sn") (.var "ov")) 290,   -- 286
      .assign "ov" (.var "sn"),   -- 287
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 288
      .jmp 286,   -- 289
      .assign "pf" (.lit 0),   -- 290
      .assign "g_" (.lit 0),   -- 291
      .assign "g_" (.lit 0),   -- 292
      .assign "g_" (.lit 0),   -- 293
      .jmp 295,   -- 294
      .choose "again" (.lit 2),   -- 295
      .jmp 4,   -- 296
      .choose "op" (.lit 13),   -- 297
      .br (.eq (.var "op") (.lit 0)) 311,   -- 298
      .br (.eq (.var "tab") (.lit 0)) 310,   -- 299
      .choose "nt" (.lit 4),   -- 300
      .br (.ne (.var "nt") (.lit 0)) 308,   -- 301
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 302
      .br (.eq (.var "ok") (.lit 0)) 306,   -- 303
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 304
      .jmp 307,   -- 305
      .assign "nt" (.lit 0),   -- 306
      .jmp 308,   -- 307
      .assign "tab" (.var "nt"),   -- 308
      .jmp 310,   -- 309
      .jmp 713,   -- 310
      .br (.eq (.var "op") (.lit 1)) 354,   -- 311
      .br (.ne (.var "tab") (.lit 0)) 353,   -- 312
      .assign "src" (.var "tab"),   -- 313
      .choose "nt" (.lit 4),   -- 314
      .br (.ne (.var "nt") (.lit 0)) 322,   -- 315
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 316
      .br (.eq (.var "ok") (.lit 0)) 320,   -- 317
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 318
      .jmp 321,   -- 319
      .assign "nt" (.lit 0),   -- 320
      .jmp 322,   -- 321
      .br (.eq (.var "nt") (.sym "NULL" 0)) 325,   -- 322
      .jmp 346,   -- 323
      .jmp 325,   -- 324
      .assign "l" (.var "src"),   -- 325
      .assign "me" .cpu,   -- 326
      .load "self" (Ref.at "current" (.var "me")),   -- 327
      .br .tt 334,   -- 328
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 329
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 333,   -- 330
      .jmp 334,   -- 331
      .jmp 333,   -- 332
      .jmp 328,   -- 333
      .assign "i" (.lit 0),   -- 334
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 345,   -- 335
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 336
      .br (.ne (.var "f") (.sym "NULL" 0)) 341,   -- 337
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 338
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 339
      .jmp 341,   -- 340
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 341
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "e"),   -- 342
      .assign "i" (.add (.var "i") (.lit 1)),   -- 343
      .jmp 335,   -- 344
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 345
      .br (.ne (.var "nt") (.lit 0)) 352,   -- 346
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 347
      .br (.ne (.var "bx") (.lit 0)) 351,   -- 348
      .assign "pt" (.var "nt"),   -- 349
      .jmp 351,   -- 350
      .jmp 352,   -- 351
      .jmp 353,   -- 352
      .jmp 713,   -- 353
      .br (.eq (.var "op") (.lit 2)) 364,   -- 354
      .br (.ne (.var "tab") (.lit 0)) 363,   -- 355
      .assign "fdt" (.var "tab"),   -- 356
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 357
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 358
      .br (.ne (.var "bx") (.lit 0)) 362,   -- 359
      .assign "pt" (.var "tab"),   -- 360
      .jmp 362,   -- 361
      .jmp 363,   -- 362
      .jmp 713,   -- 363
      .br (.eq (.var "op") (.lit 3)) 369,   -- 364
      .br (.eq (.var "tab") (.lit 0)) 368,   -- 365
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 366
      .jmp 368,   -- 367
      .jmp 713,   -- 368
      .br (.eq (.var "op") (.lit 4)) 375,   -- 369
      .br (.ne (.var "tab") (.lit 0)) 374,   -- 370
      .assign "pt" (.var "tab"),   -- 371
      .assign "tab" (.lit 0),   -- 372
      .jmp 374,   -- 373
      .jmp 713,   -- 374
      .br (.eq (.var "op") (.lit 5)) 418,   -- 375
      .br (.ne (.var "tab") (.lit 0)) 417,   -- 376
      .choose "nf" (.lit 3),   -- 377
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 378
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 379
      .br (.eq (.var "ok") (.lit 0)) 416,   -- 380
      .assign "fdt" (.var "tab"),   -- 381
      .assign "f" (.var "nf"),   -- 382
      .choose "cloexec" (.lit 2),   -- 383
      .choose "minfd" (.lit 129),   -- 384
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 385
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 411,   -- 386
      .assign "l" (.var "fdt"),   -- 387
      .assign "me" .cpu,   -- 388
      .load "self" (Ref.at "current" (.var "me")),   -- 389
      .br .tt 396,   -- 390
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 391
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 395,   -- 392
      .jmp 396,   -- 393
      .jmp 395,   -- 394
      .jmp 390,   -- 395
      .assign "i" (.var "minfd"),   -- 396
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 409,   -- 397
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 398
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 399
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 407,   -- 400
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 401
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 402
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 403
      .assign "r" (.var "i"),   -- 404
      .jmp 412,   -- 405
      .jmp 407,   -- 406
      .assign "i" (.add (.var "i") (.lit 1)),   -- 407
      .jmp 397,   -- 408
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 409
      .jmp 412,   -- 410
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 411
      .br (.lt (.var "r") (.sym "FD_MAX" 128)) 414,   -- 412
      .jmp 415,   -- 413
      .assign "pf" (.var "f"),   -- 414
      .jmp 416,   -- 415
      .jmp 417,   -- 416
      .jmp 713,   -- 417
      .br (.eq (.var "op") (.lit 6)) 442,   -- 418
      .br (.ne (.var "tab") (.lit 0)) 441,   -- 419
      .assign "fdt" (.var "tab"),   -- 420
      .choose "fd" (.lit 129),   -- 421
      .assign "f" (.sym "NULL" 0),   -- 422
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 439,   -- 423
      .assign "l" (.var "fdt"),   -- 424
      .assign "me" .cpu,   -- 425
      .load "self" (Ref.at "current" (.var "me")),   -- 426
      .br .tt 433,   -- 427
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 428
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 432,   -- 429
      .jmp 433,   -- 430
      .jmp 432,   -- 431
      .jmp 427,   -- 432
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 433
      .br (.ne (.var "f") (.sym "NULL" 0)) 437,   -- 434
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 435
      .jmp 437,   -- 436
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 437
      .jmp 439,   -- 438
      .assign "pf" (.var "f"),   -- 439
      .jmp 441,   -- 440
      .jmp 713,   -- 441
      .br (.eq (.var "op") (.lit 7)) 473,   -- 442
      .br (.ne (.var "tab") (.lit 0)) 472,   -- 443
      .assign "fdt" (.var "tab"),   -- 444
      .choose "fd" (.lit 129),   -- 445
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 446
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 471,   -- 447
      .assign "l" (.var "fdt"),   -- 448
      .assign "me" .cpu,   -- 449
      .load "self" (Ref.at "current" (.var "me")),   -- 450
      .br .tt 457,   -- 451
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 452
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 456,   -- 453
      .jmp 457,   -- 454
      .jmp 456,   -- 455
      .jmp 451,   -- 456
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 457
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 458
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 459
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 460
      .br (.ne (.var "f") (.sym "NULL" 0)) 470,   -- 461
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 462
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 463
      .br (.ne (.var "sn") (.var "ov")) 468,   -- 464
      .assign "ov" (.var "sn"),   -- 465
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 466
      .jmp 464,   -- 467
      .assign "r" (.lit 0),   -- 468
      .jmp 470,   -- 469
      .jmp 471,   -- 470
      .jmp 472,   -- 471
      .jmp 713,   -- 472
      .br (.eq (.var "op") (.lit 8)) 521,   -- 473
      .br (.ne (.var "tab") (.lit 0)) 520,   -- 474
      .assign "fdt" (.var "tab"),   -- 475
      .choose "oldfd" (.lit 129),   -- 476
      .choose "newfd" (.lit 129),   -- 477
      .choose "cloexec" (.lit 2),   -- 478
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 479
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 519,   -- 480
      .assign "l" (.var "fdt"),   -- 481
      .assign "me" .cpu,   -- 482
      .load "self" (Ref.at "current" (.var "me")),   -- 483
      .br .tt 490,   -- 484
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 485
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 489,   -- 486
      .jmp 490,   -- 487
      .jmp 489,   -- 488
      .jmp 484,   -- 489
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 490
      .br (.eq (.var "f") (.sym "NULL" 0)) 495,   -- 491
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 492
      .jmp 519,   -- 493
      .jmp 495,   -- 494
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 495
      .br (.ne (.var "rv") (.lit 0)) 501,   -- 496
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 497
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 498
      .jmp 519,   -- 499
      .jmp 501,   -- 500
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 501
      .br (.ne (.var "of") (.var "f")) 506,   -- 502
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 503
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 504
      .jmp 507,   -- 505
      .assign "of" (.sym "NULL" 0),   -- 506
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 507
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 508
      .br (.ne (.var "of") (.sym "NULL" 0)) 517,   -- 509
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 510
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 511
      .br (.ne (.var "sn") (.var "ov")) 516,   -- 512
      .assign "ov" (.var "sn"),   -- 513
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 514
      .jmp 512,   -- 515
      .jmp 517,   -- 516
      .assign "r" (.var "newfd"),   -- 517
      .jmp 519,   -- 518
      .jmp 520,   -- 519
      .jmp 713,   -- 520
      .br (.eq (.var "op") (.lit 9)) 544,   -- 521
      .br (.ne (.var "tab") (.lit 0)) 543,   -- 522
      .assign "fdt" (.var "tab"),   -- 523
      .choose "fd" (.lit 129),   -- 524
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 525
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 542,   -- 526
      .assign "l" (.var "fdt"),   -- 527
      .assign "me" .cpu,   -- 528
      .load "self" (Ref.at "current" (.var "me")),   -- 529
      .br .tt 536,   -- 530
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 531
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 535,   -- 532
      .jmp 536,   -- 533
      .jmp 535,   -- 534
      .jmp 530,   -- 535
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 536
      .br (.ne (.var "f") (.sym "NULL" 0)) 540,   -- 537
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 538
      .jmp 540,   -- 539
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 540
      .jmp 542,   -- 541
      .jmp 543,   -- 542
      .jmp 713,   -- 543
      .br (.eq (.var "op") (.lit 10)) 569,   -- 544
      .br (.ne (.var "tab") (.lit 0)) 568,   -- 545
      .assign "fdt" (.var "tab"),   -- 546
      .choose "fd" (.lit 129),   -- 547
      .choose "on" (.lit 2),   -- 548
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 549
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 567,   -- 550
      .assign "l" (.var "fdt"),   -- 551
      .assign "me" .cpu,   -- 552
      .load "self" (Ref.at "current" (.var "me")),   -- 553
      .br .tt 560,   -- 554
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 555
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 559,   -- 556
      .jmp 560,   -- 557
      .jmp 559,   -- 558
      .jmp 554,   -- 559
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 560
      .br (.ne (.var "f") (.sym "NULL" 0)) 565,   -- 561
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 562
      .assign "r" (.lit 0),   -- 563
      .jmp 565,   -- 564
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 565
      .jmp 567,   -- 566
      .jmp 568,   -- 567
      .jmp 713,   -- 568
      .br (.eq (.var "op") (.lit 11)) 678,   -- 569
      .br (.ne (.var "tab") (.lit 0)) 677,   -- 570
      .assign "fdt" (.var "tab"),   -- 571
      .assign "rb" (.sym "FD_MAX" 128),   -- 572
      .choose "minfd" (.lit 129),   -- 573
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 574
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 599,   -- 575
      .assign "l" (.var "fdt"),   -- 576
      .assign "me" .cpu,   -- 577
      .load "self" (Ref.at "current" (.var "me")),   -- 578
      .br .tt 585,   -- 579
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 580
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 584,   -- 581
      .jmp 585,   -- 582
      .jmp 584,   -- 583
      .jmp 579,   -- 584
      .assign "i" (.var "minfd"),   -- 585
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 597,   -- 586
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 587
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 588
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 595,   -- 589
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 590
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 591
      .assign "r" (.var "i"),   -- 592
      .jmp 600,   -- 593
      .jmp 595,   -- 594
      .assign "i" (.add (.var "i") (.lit 1)),   -- 595
      .jmp 586,   -- 596
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 597
      .jmp 600,   -- 598
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 599
      .assign "ra" (.var "r"),   -- 600
      .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 676,   -- 601
      .choose "two" (.lit 2),   -- 602
      .br (.ne (.var "two") (.lit 0)) 633,   -- 603
      .choose "minfd" (.lit 129),   -- 604
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 605
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 630,   -- 606
      .assign "l" (.var "fdt"),   -- 607
      .assign "me" .cpu,   -- 608
      .load "self" (Ref.at "current" (.var "me")),   -- 609
      .br .tt 616,   -- 610
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 611
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 615,   -- 612
      .jmp 616,   -- 613
      .jmp 615,   -- 614
      .jmp 610,   -- 615
      .assign "i" (.var "minfd"),   -- 616
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 628,   -- 617
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 618
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 619
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 626,   -- 620
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 621
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 622
      .assign "r" (.var "i"),   -- 623
      .jmp 631,   -- 624
      .jmp 626,   -- 625
      .assign "i" (.add (.var "i") (.lit 1)),   -- 626
      .jmp 617,   -- 627
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 628
      .jmp 631,   -- 629
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 630
      .assign "rb" (.var "r"),   -- 631
      .jmp 633,   -- 632
      .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 675,   -- 633
      .assign "fd" (.var "ra"),   -- 634
      .assign "f" (.sym "NULL" 0),   -- 635
      .choose "go" (.lit 2),   -- 636
      .br (.ne (.var "go") (.lit 0)) 645,   -- 637
      .choose "nf" (.lit 3),   -- 638
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 639
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 640
      .br (.eq (.var "ok") (.lit 0)) 644,   -- 641
      .assign "f" (.var "nf"),   -- 642
      .jmp 644,   -- 643
      .jmp 645,   -- 644
      .br (.ne (.var "f") (.sym "NULL" 0)) 661,   -- 645
      .choose "cloexec" (.lit 2),   -- 646
      .assign "l" (.var "fdt"),   -- 647
      .assign "me" .cpu,   -- 648
      .load "self" (Ref.at "current" (.var "me")),   -- 649
      .br .tt 656,   -- 650
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 651
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 655,   -- 652
      .jmp 656,   -- 653
      .jmp 655,   -- 654
      .jmp 650,   -- 655
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 656
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 657
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 658
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 659
      .jmp 672,   -- 660
      .assign "l" (.var "fdt"),   -- 661
      .assign "me" .cpu,   -- 662
      .load "self" (Ref.at "current" (.var "me")),   -- 663
      .br .tt 670,   -- 664
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 665
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 669,   -- 666
      .jmp 670,   -- 667
      .jmp 669,   -- 668
      .jmp 664,   -- 669
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 670
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 671
      .assign "ra" (.var "rb"),   -- 672
      .assign "rb" (.sym "FD_MAX" 128),   -- 673
      .jmp 633,   -- 674
      .jmp 676,   -- 675
      .jmp 677,   -- 676
      .jmp 713,   -- 677
      .br (.ne (.var "tab") (.lit 0)) 713,   -- 678
      .assign "fdt" (.var "tab"),   -- 679
      .assign "i" (.lit 0),   -- 680
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 712,   -- 681
      .assign "l" (.var "fdt"),   -- 682
      .assign "me" .cpu,   -- 683
      .load "self" (Ref.at "current" (.var "me")),   -- 684
      .br .tt 691,   -- 685
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 686
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 690,   -- 687
      .jmp 691,   -- 688
      .jmp 690,   -- 689
      .jmp 685,   -- 690
      .assign "f" (.sym "NULL" 0),   -- 691
      .br (.and (.lt (.var "i") (.sym "FD_MAX" 128)) (.eq (.var "f") (.sym "NULL" 0))) 702,   -- 692
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 693
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 694
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 700,   -- 695
      .assign "f" (.var "s"),   -- 696
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 697
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 698
      .jmp 700,   -- 699
      .assign "i" (.add (.var "i") (.lit 1)),   -- 700
      .jmp 692,   -- 701
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 702
      .br (.ne (.var "f") (.sym "NULL" 0)) 711,   -- 703
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 704
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 705
      .br (.ne (.var "sn") (.var "ov")) 710,   -- 706
      .assign "ov" (.var "sn"),   -- 707
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 708
      .jmp 706,   -- 709
      .jmp 711,   -- 710
      .jmp 681,   -- 711
      .jmp 713,   -- 712
      .br (.ne (.var "pt") (.lit 0)) 742,   -- 713
      .assign "fdt" (.var "pt"),   -- 714
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 715
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 716
      .br (.ne (.var "sn") (.var "ov")) 721,   -- 717
      .assign "ov" (.var "sn"),   -- 718
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 719
      .jmp 717,   -- 720
      .br (.ne (.var "ov") (.lit 1)) 724,   -- 721
      .jmp 740,   -- 722
      .jmp 724,   -- 723
      .assign "i" (.lit 0),   -- 724
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 739,   -- 725
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 726
      .br (.ne (.var "f") (.sym "NULL" 0)) 736,   -- 727
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 728
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 729
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 730
      .br (.ne (.var "sn") (.var "ov")) 735,   -- 731
      .assign "ov" (.var "sn"),   -- 732
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 733
      .jmp 731,   -- 734
      .jmp 736,   -- 735
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 736
      .assign "i" (.add (.var "i") (.lit 1)),   -- 737
      .jmp 725,   -- 738
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 739
      .assign "pt" (.lit 0),   -- 740
      .jmp 742,   -- 741
      .br (.ne (.var "pf") (.lit 0)) 752,   -- 742
      .assign "f" (.var "pf"),   -- 743
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 744
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 745
      .br (.ne (.var "sn") (.var "ov")) 750,   -- 746
      .assign "ov" (.var "sn"),   -- 747
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 748
      .jmp 746,   -- 749
      .assign "pf" (.lit 0),   -- 750
      .jmp 752,   -- 751
      .jmp 2   -- 752
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = 753 := by decide +kernel

/-- The pc map, printed from `phiAll`. -/
def phiT : List Nat :=
  [
   0, 1, 2, 3, 3, 3, 125, 126, 127, 128, 128, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137,
   138, 139, 140, 141, 142, 143, 144, 145, 146, 3, 3, 450, 450, 450, 450, 450, 450, 450, 450, 450,
   450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455, 456, 457,
   458, 2, 3, 128, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
   144, 145, 146, 3, 3, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450,
   450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 128, 128, 129, 130,
   131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 3, 3, 450, 450,
   450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450,
   451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 128, 128, 129, 130, 131, 132, 133, 134, 135, 136,
   137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 3, 3, 450, 450, 450, 450, 450, 450, 450, 450,
   450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455, 456,
   457, 458, 2, 3, 128, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142,
   143, 144, 145, 146, 3, 3, 450, 450, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 128, 129,
   130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 3, 3, 450,
   450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 3, 3, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
   32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
   56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
   80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102,
   103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140,
   141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159,
   160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178,
   179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197,
   198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216,
   217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235,
   236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254,
   255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273,
   274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292,
   293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311,
   312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330,
   331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349,
   350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368,
   369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387,
   388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406,
   407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425,
   426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444,
   445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458
  ]

#guard phiT == phiAll

/-- The map: fd.lean's words and locals kept (files/fd_inv.lean's
`rmap` names them), the joined program's own dropped: a call's
results and answers, the test's choices. -/
def m : RMap :=
  { keepW := Fd.rmap.keepW, keepL := Fd.rmap.keepL, φ := fun p => phiT.getD p 459 }

/-- Where fd.lean's sixth operation is chosen: the arm's ghost. -/
def glueOp : Nat := 5
/-- The arm's test for a table. -/
def glueTab : Nat := 6
/-- Each call's test for a file, after its get. -/
def glueNull : List Nat := [29, 82, 135, 188, 241, 275]

/-- The glue instructions are what the simulation's lemmas take them
to be, and stand where they say. -/
theorem glueOp_ok :
    progL[glueOp]? = some (.assign "op" (.lit 6)) ∧ m.φ glueOp = 3 ∧ m.φ (glueOp + 1) = 125 := by
  decide +kernel

theorem glueTab_ok :
    ∃ q, progL[glueTab]? = some (.br (.ne (.var "tab") (.lit 0)) q) ∧ m.φ glueTab = 125 ∧
      m.φ (glueTab + 1) = 126 ∧ m.φ q = 3 :=
  ⟨295, by decide +kernel⟩

def nullAt (p : Nat) : Bool :=
  match progL[p]? with
  | some (.br c q) =>
      c == .eq (.var "f") (.sym "NULL" 0) && m.φ p == 146 && m.φ (p + 1) == 3 && m.φ q == 450
  | _ => false

theorem glueNull_ok : glueNull.all nullAt = true := by decide +kernel

/-- One instruction's kind. -/
def cls (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
      stutterOK m p ins || matchOK m Fd.progAL p ins || p == glueOp || p == glueTab ||
        glueNull.contains p
  | none => true

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation (files/fd_inv.lean's way). -/

set_option maxRecDepth 100000 in
theorem cls_chunk0 : (List.range' 0 100).all cls = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cls_chunk1 : (List.range' 100 100).all cls = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cls_chunk2 : (List.range' 200 100).all cls = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cls_chunk3 : (List.range' 300 100).all cls = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cls_chunk4 : (List.range' 400 100).all cls = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cls_chunk5 : (List.range' 500 100).all cls = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cls_chunk6 : (List.range' 600 100).all cls = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cls_chunk7 : (List.range' 700 53).all cls = true := by decide +kernel

theorem cls_all (p : Nat) (hp : p < 753) : cls p = true := by
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 cls_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 cls_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 cls_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 cls_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 cls_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 cls_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 cls_chunk6 p (hmem 600 100 (by omega) (by omega))
  exact List.all_eq_true.1 cls_chunk7 p (hmem 700 53 (by omega) (by omega))

/-- The test for a file is reached only from the ghost that records
the file got: every instruction with one of those places among its
successors is `pf = f`, falling into it. -/
def recOK : Bool :=
  (List.range progL.length).all fun p =>
    match progL[p]? with
    | some ins =>
        ins.plain && (ins.succs p).all fun q =>
          !glueNull.contains q || (ins == .assign "pf" (.var "f") && q == p + 1)
    | none => true

set_option maxRecDepth 100000 in
theorem rec_ok : recOK = true := by decide +kernel

end Files.CallsFd
