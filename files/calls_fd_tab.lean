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
  the results. So that those bodies touch nothing the table's
  invariant reads is checked here, of each instruction;
* a match (`matchOK`): it is the instruction fd.lean's program has at
  the mapped place, with its successors mapped to that instruction's.
  The lookup, the put's decrement, fd.lean's close, and the whole of
  fd.lean's round are these; and so are sys_pipe2's three whole, and
  sys_dup's and sys_fcntl's but for four instructions: the table's
  calls, the making of the two files, the record's keeping and its
  reading back, every test and every put;
* one of twenty-five named places, argued in files/calls_fd_sim.lean.
  Where fd.lean's program takes steps the call's text does not have:
  the choice of its operation (`glueOp6`, `glueOp7`), the test for a
  table (`glueTab6`, `glueTab7`), each of the six calls' test for a
  file (`glueNull`), the end of its round after sys_close
  (`glueTail`), its round's second choice after each of the six
  calls' puts (`glueXo`), and in sys_dup, which fd.lean's operation
  takes as sys_fcntl's F_DUPFD arm, the two choices that text does
  not make (`glueCmd0`, `gluePa`). Where the two programs test
  different locals that are equal: the install's result in sys_dup
  and sys_fcntl (`glueBrJ`, `glueBr`). Where the call's text takes a
  step that changes nothing: sys_close's own assignment of the table
  (`glueSame`) and
  its test of it (`glueBrF`), with the branch that test never takes
  (`glueDead`).

The literals are printed from files/calls_fd.lean's `prog` and
`phiAll` (`prog_eq`, and the `#guard`, keep them together); the
map's last part, of the arms on the round's end, is computed by
files/calls_fd_phi.py from the two programs' listings.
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
      .br .tt 1217,   -- 2
      .choose "again" (.lit 2),   -- 3
      .br (.ne (.var "again") (.lit 0)) 336,   -- 4
      .choose "kind" (.lit 2),   -- 5
      .br (.eq (.var "kind") (.lit 0)) 298,   -- 6
      .assign "op" (.lit 6),   -- 7
      .br (.ne (.var "tab") (.lit 0)) 297,   -- 8
      .assign "fdt" (.var "tab"),   -- 9
      .choose "fd" (.lit 129),   -- 10
      .choose "which" (.lit 6),   -- 11
      .br (.eq (.var "which") (.lit 0)) 65,   -- 12
      .assign "f" (.sym "NULL" 0),   -- 13
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 30,   -- 14
      .assign "l" (.var "fdt"),   -- 15
      .assign "me" .cpu,   -- 16
      .load "self" (Ref.at "current" (.var "me")),   -- 17
      .br .tt 24,   -- 18
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 19
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 23,   -- 20
      .jmp 24,   -- 21
      .jmp 23,   -- 22
      .jmp 18,   -- 23
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 24
      .br (.ne (.var "f") (.sym "NULL" 0)) 28,   -- 25
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 26
      .jmp 28,   -- 27
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 28
      .jmp 30,   -- 29
      .assign "pf" (.var "f"),   -- 30
      .br (.eq (.var "f") (.sym "NULL" 0)) 34,   -- 31
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 32
      .jmp 64,   -- 33
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 34
      .br (.ne (.var "pa") (.lit 0)) 38,   -- 35
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 36
      .jmp 54,   -- 37
      .load "cok" (Ref.at "achk" (.var "f")),   -- 38
      .br (.eq (.var "cok") (.lit 0)) 42,   -- 39
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 40
      .jmp 54,   -- 41
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 42
      .br (.ne (.var "ps") (.lit 0)) 46,   -- 43
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 44
      .jmp 46,   -- 45
      .assign "acqU" (.var "acq"),   -- 46
      .assign "relU" (.var "rel"),   -- 47
      .assign "used" (.add (.var "used") (.lit 1)),   -- 48
      .load "cr" (Ref.at "ause" (.var "f")),   -- 49
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 50
      .br (.ne (.var "ps") (.lit 0)) 54,   -- 51
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 52
      .jmp 54,   -- 53
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 54
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 55
      .br (.ne (.var "sn") (.var "ov")) 60,   -- 56
      .assign "ov" (.var "sn"),   -- 57
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 58
      .jmp 56,   -- 59
      .assign "pf" (.lit 0),   -- 60
      .assign "g_" (.lit 0),   -- 61
      .assign "g_" (.lit 0),   -- 62
      .assign "g_" (.lit 0),   -- 63
      .jmp 296,   -- 64
      .br (.eq (.var "which") (.lit 1)) 118,   -- 65
      .assign "f" (.sym "NULL" 0),   -- 66
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 83,   -- 67
      .assign "l" (.var "fdt"),   -- 68
      .assign "me" .cpu,   -- 69
      .load "self" (Ref.at "current" (.var "me")),   -- 70
      .br .tt 77,   -- 71
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 72
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 76,   -- 73
      .jmp 77,   -- 74
      .jmp 76,   -- 75
      .jmp 71,   -- 76
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 77
      .br (.ne (.var "f") (.sym "NULL" 0)) 81,   -- 78
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 79
      .jmp 81,   -- 80
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 81
      .jmp 83,   -- 82
      .assign "pf" (.var "f"),   -- 83
      .br (.eq (.var "f") (.sym "NULL" 0)) 87,   -- 84
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 85
      .jmp 117,   -- 86
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 87
      .br (.ne (.var "pa") (.lit 0)) 91,   -- 88
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 89
      .jmp 107,   -- 90
      .load "cok" (Ref.at "achk" (.var "f")),   -- 91
      .br (.eq (.var "cok") (.lit 0)) 95,   -- 92
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 93
      .jmp 107,   -- 94
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 95
      .br (.ne (.var "ps") (.lit 0)) 99,   -- 96
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 97
      .jmp 99,   -- 98
      .assign "acqU" (.var "acq"),   -- 99
      .assign "relU" (.var "rel"),   -- 100
      .assign "used" (.add (.var "used") (.lit 1)),   -- 101
      .load "cr" (Ref.at "ause" (.var "f")),   -- 102
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 103
      .br (.ne (.var "ps") (.lit 0)) 107,   -- 104
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 105
      .jmp 107,   -- 106
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 107
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 108
      .br (.ne (.var "sn") (.var "ov")) 113,   -- 109
      .assign "ov" (.var "sn"),   -- 110
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 111
      .jmp 109,   -- 112
      .assign "pf" (.lit 0),   -- 113
      .assign "g_" (.lit 0),   -- 114
      .assign "g_" (.lit 0),   -- 115
      .assign "g_" (.lit 0),   -- 116
      .jmp 296,   -- 117
      .br (.eq (.var "which") (.lit 2)) 171,   -- 118
      .assign "f" (.sym "NULL" 0),   -- 119
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 136,   -- 120
      .assign "l" (.var "fdt"),   -- 121
      .assign "me" .cpu,   -- 122
      .load "self" (Ref.at "current" (.var "me")),   -- 123
      .br .tt 130,   -- 124
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 125
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 129,   -- 126
      .jmp 130,   -- 127
      .jmp 129,   -- 128
      .jmp 124,   -- 129
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 130
      .br (.ne (.var "f") (.sym "NULL" 0)) 134,   -- 131
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 132
      .jmp 134,   -- 133
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 134
      .jmp 136,   -- 135
      .assign "pf" (.var "f"),   -- 136
      .br (.eq (.var "f") (.sym "NULL" 0)) 140,   -- 137
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 138
      .jmp 170,   -- 139
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 140
      .br (.ne (.var "pa") (.lit 0)) 144,   -- 141
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 142
      .jmp 160,   -- 143
      .load "cok" (Ref.at "achk" (.var "f")),   -- 144
      .br (.eq (.var "cok") (.lit 0)) 148,   -- 145
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 146
      .jmp 160,   -- 147
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 148
      .br (.ne (.var "ps") (.lit 0)) 152,   -- 149
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 150
      .jmp 152,   -- 151
      .assign "acqU" (.var "acq"),   -- 152
      .assign "relU" (.var "rel"),   -- 153
      .assign "used" (.add (.var "used") (.lit 1)),   -- 154
      .load "cr" (Ref.at "ause" (.var "f")),   -- 155
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 156
      .br (.ne (.var "ps") (.lit 0)) 160,   -- 157
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 158
      .jmp 160,   -- 159
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 160
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 161
      .br (.ne (.var "sn") (.var "ov")) 166,   -- 162
      .assign "ov" (.var "sn"),   -- 163
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 164
      .jmp 162,   -- 165
      .assign "pf" (.lit 0),   -- 166
      .assign "g_" (.lit 0),   -- 167
      .assign "g_" (.lit 0),   -- 168
      .assign "g_" (.lit 0),   -- 169
      .jmp 296,   -- 170
      .br (.eq (.var "which") (.lit 3)) 224,   -- 171
      .assign "f" (.sym "NULL" 0),   -- 172
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 189,   -- 173
      .assign "l" (.var "fdt"),   -- 174
      .assign "me" .cpu,   -- 175
      .load "self" (Ref.at "current" (.var "me")),   -- 176
      .br .tt 183,   -- 177
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 178
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 182,   -- 179
      .jmp 183,   -- 180
      .jmp 182,   -- 181
      .jmp 177,   -- 182
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 183
      .br (.ne (.var "f") (.sym "NULL" 0)) 187,   -- 184
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 185
      .jmp 187,   -- 186
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 187
      .jmp 189,   -- 188
      .assign "pf" (.var "f"),   -- 189
      .br (.eq (.var "f") (.sym "NULL" 0)) 193,   -- 190
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 191
      .jmp 223,   -- 192
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 193
      .br (.ne (.var "pa") (.lit 0)) 197,   -- 194
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 195
      .jmp 213,   -- 196
      .load "cok" (Ref.at "achk" (.var "f")),   -- 197
      .br (.eq (.var "cok") (.lit 0)) 201,   -- 198
      .assign "cr" (.sym "ERR(ESPIPE)" 18446744073709551587),   -- 199
      .jmp 213,   -- 200
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 201
      .br (.ne (.var "ps") (.lit 0)) 205,   -- 202
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 203
      .jmp 205,   -- 204
      .assign "acqU" (.var "acq"),   -- 205
      .assign "relU" (.var "rel"),   -- 206
      .assign "used" (.add (.var "used") (.lit 1)),   -- 207
      .load "cr" (Ref.at "ause" (.var "f")),   -- 208
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 209
      .br (.ne (.var "ps") (.lit 0)) 213,   -- 210
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 211
      .jmp 213,   -- 212
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 213
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 214
      .br (.ne (.var "sn") (.var "ov")) 219,   -- 215
      .assign "ov" (.var "sn"),   -- 216
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 217
      .jmp 215,   -- 218
      .assign "pf" (.lit 0),   -- 219
      .assign "g_" (.lit 0),   -- 220
      .assign "g_" (.lit 0),   -- 221
      .assign "g_" (.lit 0),   -- 222
      .jmp 296,   -- 223
      .br (.eq (.var "which") (.lit 4)) 259,   -- 224
      .assign "f" (.sym "NULL" 0),   -- 225
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 242,   -- 226
      .assign "l" (.var "fdt"),   -- 227
      .assign "me" .cpu,   -- 228
      .load "self" (Ref.at "current" (.var "me")),   -- 229
      .br .tt 236,   -- 230
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 231
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 235,   -- 232
      .jmp 236,   -- 233
      .jmp 235,   -- 234
      .jmp 230,   -- 235
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 236
      .br (.ne (.var "f") (.sym "NULL" 0)) 240,   -- 237
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 238
      .jmp 240,   -- 239
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 240
      .jmp 242,   -- 241
      .assign "pf" (.var "f"),   -- 242
      .br (.eq (.var "f") (.sym "NULL" 0)) 246,   -- 243
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 244
      .jmp 258,   -- 245
      .assign "used" (.add (.var "used") (.lit 1)),   -- 246
      .load "cr" (Ref.at "ause" (.var "f")),   -- 247
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 248
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 249
      .br (.ne (.var "sn") (.var "ov")) 254,   -- 250
      .assign "ov" (.var "sn"),   -- 251
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 252
      .jmp 250,   -- 253
      .assign "pf" (.lit 0),   -- 254
      .assign "g_" (.lit 0),   -- 255
      .assign "g_" (.lit 0),   -- 256
      .assign "g_" (.lit 0),   -- 257
      .jmp 296,   -- 258
      .assign "f" (.sym "NULL" 0),   -- 259
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 276,   -- 260
      .assign "l" (.var "fdt"),   -- 261
      .assign "me" .cpu,   -- 262
      .load "self" (Ref.at "current" (.var "me")),   -- 263
      .br .tt 270,   -- 264
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 265
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 269,   -- 266
      .jmp 270,   -- 267
      .jmp 269,   -- 268
      .jmp 264,   -- 269
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 270
      .br (.ne (.var "f") (.sym "NULL" 0)) 274,   -- 271
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 272
      .jmp 274,   -- 273
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 274
      .jmp 276,   -- 275
      .assign "pf" (.var "f"),   -- 276
      .br (.eq (.var "f") (.sym "NULL" 0)) 280,   -- 277
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 278
      .jmp 296,   -- 279
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 280
      .br (.ne (.var "pa") (.lit 0)) 284,   -- 281
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 282
      .jmp 286,   -- 283
      .assign "used" (.add (.var "used") (.lit 1)),   -- 284
      .load "cr" (Ref.at "ause" (.var "f")),   -- 285
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 286
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 287
      .br (.ne (.var "sn") (.var "ov")) 292,   -- 288
      .assign "ov" (.var "sn"),   -- 289
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 290
      .jmp 288,   -- 291
      .assign "pf" (.lit 0),   -- 292
      .assign "g_" (.lit 0),   -- 293
      .assign "g_" (.lit 0),   -- 294
      .assign "g_" (.lit 0),   -- 295
      .jmp 297,   -- 296
      .jmp 334,   -- 297
      .assign "op" (.lit 7),   -- 298
      .br (.ne (.var "tab") (.lit 0)) 334,   -- 299
      .assign "fdt" (.var "tab"),   -- 300
      .choose "fd" (.lit 129),   -- 301
      .assign "fdt" (.var "tab"),   -- 302
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 306,   -- 303
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 304
      .jmp 333,   -- 305
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 306
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 331,   -- 307
      .assign "l" (.var "fdt"),   -- 308
      .assign "me" .cpu,   -- 309
      .load "self" (Ref.at "current" (.var "me")),   -- 310
      .br .tt 317,   -- 311
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 312
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 316,   -- 313
      .jmp 317,   -- 314
      .jmp 316,   -- 315
      .jmp 311,   -- 316
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 317
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 318
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 319
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 320
      .br (.ne (.var "f") (.sym "NULL" 0)) 330,   -- 321
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 322
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 323
      .br (.ne (.var "sn") (.var "ov")) 328,   -- 324
      .assign "ov" (.var "sn"),   -- 325
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 326
      .jmp 324,   -- 327
      .assign "r" (.lit 0),   -- 328
      .jmp 330,   -- 329
      .jmp 331,   -- 330
      .assign "cr" (.var "r"),   -- 331
      .assign "g_" (.lit 0),   -- 332
      .jmp 334,   -- 333
      .choose "again" (.lit 2),   -- 334
      .jmp 4,   -- 335
      .choose "op" (.lit 13),   -- 336
      .br (.eq (.var "op") (.lit 0)) 350,   -- 337
      .br (.eq (.var "tab") (.lit 0)) 349,   -- 338
      .choose "nt" (.lit 4),   -- 339
      .br (.ne (.var "nt") (.lit 0)) 347,   -- 340
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 341
      .br (.eq (.var "ok") (.lit 0)) 345,   -- 342
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 343
      .jmp 346,   -- 344
      .assign "nt" (.lit 0),   -- 345
      .jmp 347,   -- 346
      .assign "tab" (.var "nt"),   -- 347
      .jmp 349,   -- 348
      .jmp 752,   -- 349
      .br (.eq (.var "op") (.lit 1)) 393,   -- 350
      .br (.ne (.var "tab") (.lit 0)) 392,   -- 351
      .assign "src" (.var "tab"),   -- 352
      .choose "nt" (.lit 4),   -- 353
      .br (.ne (.var "nt") (.lit 0)) 361,   -- 354
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 355
      .br (.eq (.var "ok") (.lit 0)) 359,   -- 356
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 357
      .jmp 360,   -- 358
      .assign "nt" (.lit 0),   -- 359
      .jmp 361,   -- 360
      .br (.eq (.var "nt") (.sym "NULL" 0)) 364,   -- 361
      .jmp 385,   -- 362
      .jmp 364,   -- 363
      .assign "l" (.var "src"),   -- 364
      .assign "me" .cpu,   -- 365
      .load "self" (Ref.at "current" (.var "me")),   -- 366
      .br .tt 373,   -- 367
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 368
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 372,   -- 369
      .jmp 373,   -- 370
      .jmp 372,   -- 371
      .jmp 367,   -- 372
      .assign "i" (.lit 0),   -- 373
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 384,   -- 374
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 375
      .br (.ne (.var "f") (.sym "NULL" 0)) 380,   -- 376
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 377
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 378
      .jmp 380,   -- 379
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 380
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "e"),   -- 381
      .assign "i" (.add (.var "i") (.lit 1)),   -- 382
      .jmp 374,   -- 383
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 384
      .br (.ne (.var "nt") (.lit 0)) 391,   -- 385
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 386
      .br (.ne (.var "bx") (.lit 0)) 390,   -- 387
      .assign "pt" (.var "nt"),   -- 388
      .jmp 390,   -- 389
      .jmp 391,   -- 390
      .jmp 392,   -- 391
      .jmp 752,   -- 392
      .br (.eq (.var "op") (.lit 2)) 403,   -- 393
      .br (.ne (.var "tab") (.lit 0)) 402,   -- 394
      .assign "fdt" (.var "tab"),   -- 395
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 396
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 397
      .br (.ne (.var "bx") (.lit 0)) 401,   -- 398
      .assign "pt" (.var "tab"),   -- 399
      .jmp 401,   -- 400
      .jmp 402,   -- 401
      .jmp 752,   -- 402
      .br (.eq (.var "op") (.lit 3)) 408,   -- 403
      .br (.eq (.var "tab") (.lit 0)) 407,   -- 404
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 405
      .jmp 407,   -- 406
      .jmp 752,   -- 407
      .br (.eq (.var "op") (.lit 4)) 414,   -- 408
      .br (.ne (.var "tab") (.lit 0)) 413,   -- 409
      .assign "pt" (.var "tab"),   -- 410
      .assign "tab" (.lit 0),   -- 411
      .jmp 413,   -- 412
      .jmp 752,   -- 413
      .br (.eq (.var "op") (.lit 5)) 457,   -- 414
      .br (.ne (.var "tab") (.lit 0)) 456,   -- 415
      .choose "nf" (.lit 3),   -- 416
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 417
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 418
      .br (.eq (.var "ok") (.lit 0)) 455,   -- 419
      .assign "fdt" (.var "tab"),   -- 420
      .assign "f" (.var "nf"),   -- 421
      .choose "cloexec" (.lit 2),   -- 422
      .choose "minfd" (.lit 129),   -- 423
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 424
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 450,   -- 425
      .assign "l" (.var "fdt"),   -- 426
      .assign "me" .cpu,   -- 427
      .load "self" (Ref.at "current" (.var "me")),   -- 428
      .br .tt 435,   -- 429
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 430
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 434,   -- 431
      .jmp 435,   -- 432
      .jmp 434,   -- 433
      .jmp 429,   -- 434
      .assign "i" (.var "minfd"),   -- 435
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 448,   -- 436
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 437
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 438
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 446,   -- 439
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 440
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 441
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 442
      .assign "r" (.var "i"),   -- 443
      .jmp 451,   -- 444
      .jmp 446,   -- 445
      .assign "i" (.add (.var "i") (.lit 1)),   -- 446
      .jmp 436,   -- 447
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 448
      .jmp 451,   -- 449
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 450
      .br (.lt (.var "r") (.sym "FD_MAX" 128)) 453,   -- 451
      .jmp 454,   -- 452
      .assign "pf" (.var "f"),   -- 453
      .jmp 455,   -- 454
      .jmp 456,   -- 455
      .jmp 752,   -- 456
      .br (.eq (.var "op") (.lit 6)) 481,   -- 457
      .br (.ne (.var "tab") (.lit 0)) 480,   -- 458
      .assign "fdt" (.var "tab"),   -- 459
      .choose "fd" (.lit 129),   -- 460
      .assign "f" (.sym "NULL" 0),   -- 461
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 478,   -- 462
      .assign "l" (.var "fdt"),   -- 463
      .assign "me" .cpu,   -- 464
      .load "self" (Ref.at "current" (.var "me")),   -- 465
      .br .tt 472,   -- 466
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 467
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 471,   -- 468
      .jmp 472,   -- 469
      .jmp 471,   -- 470
      .jmp 466,   -- 471
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 472
      .br (.ne (.var "f") (.sym "NULL" 0)) 476,   -- 473
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 474
      .jmp 476,   -- 475
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 476
      .jmp 478,   -- 477
      .assign "pf" (.var "f"),   -- 478
      .jmp 480,   -- 479
      .jmp 752,   -- 480
      .br (.eq (.var "op") (.lit 7)) 512,   -- 481
      .br (.ne (.var "tab") (.lit 0)) 511,   -- 482
      .assign "fdt" (.var "tab"),   -- 483
      .choose "fd" (.lit 129),   -- 484
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 485
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 510,   -- 486
      .assign "l" (.var "fdt"),   -- 487
      .assign "me" .cpu,   -- 488
      .load "self" (Ref.at "current" (.var "me")),   -- 489
      .br .tt 496,   -- 490
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 491
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 495,   -- 492
      .jmp 496,   -- 493
      .jmp 495,   -- 494
      .jmp 490,   -- 495
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 496
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 497
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 498
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 499
      .br (.ne (.var "f") (.sym "NULL" 0)) 509,   -- 500
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 501
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 502
      .br (.ne (.var "sn") (.var "ov")) 507,   -- 503
      .assign "ov" (.var "sn"),   -- 504
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 505
      .jmp 503,   -- 506
      .assign "r" (.lit 0),   -- 507
      .jmp 509,   -- 508
      .jmp 510,   -- 509
      .jmp 511,   -- 510
      .jmp 752,   -- 511
      .br (.eq (.var "op") (.lit 8)) 560,   -- 512
      .br (.ne (.var "tab") (.lit 0)) 559,   -- 513
      .assign "fdt" (.var "tab"),   -- 514
      .choose "oldfd" (.lit 129),   -- 515
      .choose "newfd" (.lit 129),   -- 516
      .choose "cloexec" (.lit 2),   -- 517
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 518
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 558,   -- 519
      .assign "l" (.var "fdt"),   -- 520
      .assign "me" .cpu,   -- 521
      .load "self" (Ref.at "current" (.var "me")),   -- 522
      .br .tt 529,   -- 523
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 524
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 528,   -- 525
      .jmp 529,   -- 526
      .jmp 528,   -- 527
      .jmp 523,   -- 528
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 529
      .br (.eq (.var "f") (.sym "NULL" 0)) 534,   -- 530
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 531
      .jmp 558,   -- 532
      .jmp 534,   -- 533
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 534
      .br (.ne (.var "rv") (.lit 0)) 540,   -- 535
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 536
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 537
      .jmp 558,   -- 538
      .jmp 540,   -- 539
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 540
      .br (.ne (.var "of") (.var "f")) 545,   -- 541
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 542
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 543
      .jmp 546,   -- 544
      .assign "of" (.sym "NULL" 0),   -- 545
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 546
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 547
      .br (.ne (.var "of") (.sym "NULL" 0)) 556,   -- 548
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 549
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 550
      .br (.ne (.var "sn") (.var "ov")) 555,   -- 551
      .assign "ov" (.var "sn"),   -- 552
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 553
      .jmp 551,   -- 554
      .jmp 556,   -- 555
      .assign "r" (.var "newfd"),   -- 556
      .jmp 558,   -- 557
      .jmp 559,   -- 558
      .jmp 752,   -- 559
      .br (.eq (.var "op") (.lit 9)) 583,   -- 560
      .br (.ne (.var "tab") (.lit 0)) 582,   -- 561
      .assign "fdt" (.var "tab"),   -- 562
      .choose "fd" (.lit 129),   -- 563
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 564
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 581,   -- 565
      .assign "l" (.var "fdt"),   -- 566
      .assign "me" .cpu,   -- 567
      .load "self" (Ref.at "current" (.var "me")),   -- 568
      .br .tt 575,   -- 569
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 570
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 574,   -- 571
      .jmp 575,   -- 572
      .jmp 574,   -- 573
      .jmp 569,   -- 574
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 575
      .br (.ne (.var "f") (.sym "NULL" 0)) 579,   -- 576
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 577
      .jmp 579,   -- 578
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 579
      .jmp 581,   -- 580
      .jmp 582,   -- 581
      .jmp 752,   -- 582
      .br (.eq (.var "op") (.lit 10)) 608,   -- 583
      .br (.ne (.var "tab") (.lit 0)) 607,   -- 584
      .assign "fdt" (.var "tab"),   -- 585
      .choose "fd" (.lit 129),   -- 586
      .choose "on" (.lit 2),   -- 587
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 588
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 606,   -- 589
      .assign "l" (.var "fdt"),   -- 590
      .assign "me" .cpu,   -- 591
      .load "self" (Ref.at "current" (.var "me")),   -- 592
      .br .tt 599,   -- 593
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 594
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 598,   -- 595
      .jmp 599,   -- 596
      .jmp 598,   -- 597
      .jmp 593,   -- 598
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 599
      .br (.ne (.var "f") (.sym "NULL" 0)) 604,   -- 600
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 601
      .assign "r" (.lit 0),   -- 602
      .jmp 604,   -- 603
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 604
      .jmp 606,   -- 605
      .jmp 607,   -- 606
      .jmp 752,   -- 607
      .br (.eq (.var "op") (.lit 11)) 717,   -- 608
      .br (.ne (.var "tab") (.lit 0)) 716,   -- 609
      .assign "fdt" (.var "tab"),   -- 610
      .assign "rb" (.sym "FD_MAX" 128),   -- 611
      .choose "minfd" (.lit 129),   -- 612
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 613
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 638,   -- 614
      .assign "l" (.var "fdt"),   -- 615
      .assign "me" .cpu,   -- 616
      .load "self" (Ref.at "current" (.var "me")),   -- 617
      .br .tt 624,   -- 618
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 619
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 623,   -- 620
      .jmp 624,   -- 621
      .jmp 623,   -- 622
      .jmp 618,   -- 623
      .assign "i" (.var "minfd"),   -- 624
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 636,   -- 625
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 626
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 627
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 634,   -- 628
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 629
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 630
      .assign "r" (.var "i"),   -- 631
      .jmp 639,   -- 632
      .jmp 634,   -- 633
      .assign "i" (.add (.var "i") (.lit 1)),   -- 634
      .jmp 625,   -- 635
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 636
      .jmp 639,   -- 637
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 638
      .assign "ra" (.var "r"),   -- 639
      .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 715,   -- 640
      .choose "two" (.lit 2),   -- 641
      .br (.ne (.var "two") (.lit 0)) 672,   -- 642
      .choose "minfd" (.lit 129),   -- 643
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 644
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 669,   -- 645
      .assign "l" (.var "fdt"),   -- 646
      .assign "me" .cpu,   -- 647
      .load "self" (Ref.at "current" (.var "me")),   -- 648
      .br .tt 655,   -- 649
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 650
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 654,   -- 651
      .jmp 655,   -- 652
      .jmp 654,   -- 653
      .jmp 649,   -- 654
      .assign "i" (.var "minfd"),   -- 655
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 667,   -- 656
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 657
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 658
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 665,   -- 659
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 660
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 661
      .assign "r" (.var "i"),   -- 662
      .jmp 670,   -- 663
      .jmp 665,   -- 664
      .assign "i" (.add (.var "i") (.lit 1)),   -- 665
      .jmp 656,   -- 666
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 667
      .jmp 670,   -- 668
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 669
      .assign "rb" (.var "r"),   -- 670
      .jmp 672,   -- 671
      .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 714,   -- 672
      .assign "fd" (.var "ra"),   -- 673
      .assign "f" (.sym "NULL" 0),   -- 674
      .choose "go" (.lit 2),   -- 675
      .br (.ne (.var "go") (.lit 0)) 684,   -- 676
      .choose "nf" (.lit 3),   -- 677
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 678
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 679
      .br (.eq (.var "ok") (.lit 0)) 683,   -- 680
      .assign "f" (.var "nf"),   -- 681
      .jmp 683,   -- 682
      .jmp 684,   -- 683
      .br (.ne (.var "f") (.sym "NULL" 0)) 700,   -- 684
      .choose "cloexec" (.lit 2),   -- 685
      .assign "l" (.var "fdt"),   -- 686
      .assign "me" .cpu,   -- 687
      .load "self" (Ref.at "current" (.var "me")),   -- 688
      .br .tt 695,   -- 689
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 690
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 694,   -- 691
      .jmp 695,   -- 692
      .jmp 694,   -- 693
      .jmp 689,   -- 694
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 695
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 696
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 697
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 698
      .jmp 711,   -- 699
      .assign "l" (.var "fdt"),   -- 700
      .assign "me" .cpu,   -- 701
      .load "self" (Ref.at "current" (.var "me")),   -- 702
      .br .tt 709,   -- 703
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 704
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 708,   -- 705
      .jmp 709,   -- 706
      .jmp 708,   -- 707
      .jmp 703,   -- 708
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 709
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 710
      .assign "ra" (.var "rb"),   -- 711
      .assign "rb" (.sym "FD_MAX" 128),   -- 712
      .jmp 672,   -- 713
      .jmp 715,   -- 714
      .jmp 716,   -- 715
      .jmp 752,   -- 716
      .br (.ne (.var "tab") (.lit 0)) 752,   -- 717
      .assign "fdt" (.var "tab"),   -- 718
      .assign "i" (.lit 0),   -- 719
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 751,   -- 720
      .assign "l" (.var "fdt"),   -- 721
      .assign "me" .cpu,   -- 722
      .load "self" (Ref.at "current" (.var "me")),   -- 723
      .br .tt 730,   -- 724
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 725
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 729,   -- 726
      .jmp 730,   -- 727
      .jmp 729,   -- 728
      .jmp 724,   -- 729
      .assign "f" (.sym "NULL" 0),   -- 730
      .br (.and (.lt (.var "i") (.sym "FD_MAX" 128)) (.eq (.var "f") (.sym "NULL" 0))) 741,   -- 731
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 732
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 733
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 739,   -- 734
      .assign "f" (.var "s"),   -- 735
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 736
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 737
      .jmp 739,   -- 738
      .assign "i" (.add (.var "i") (.lit 1)),   -- 739
      .jmp 731,   -- 740
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 741
      .br (.ne (.var "f") (.sym "NULL" 0)) 750,   -- 742
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 743
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 744
      .br (.ne (.var "sn") (.var "ov")) 749,   -- 745
      .assign "ov" (.var "sn"),   -- 746
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 747
      .jmp 745,   -- 748
      .jmp 750,   -- 749
      .jmp 720,   -- 750
      .jmp 752,   -- 751
      .br (.ne (.var "pt") (.lit 0)) 781,   -- 752
      .assign "fdt" (.var "pt"),   -- 753
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 754
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 755
      .br (.ne (.var "sn") (.var "ov")) 760,   -- 756
      .assign "ov" (.var "sn"),   -- 757
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 758
      .jmp 756,   -- 759
      .br (.ne (.var "ov") (.lit 1)) 763,   -- 760
      .jmp 779,   -- 761
      .jmp 763,   -- 762
      .assign "i" (.lit 0),   -- 763
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 778,   -- 764
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 765
      .br (.ne (.var "f") (.sym "NULL" 0)) 775,   -- 766
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 767
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 768
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 769
      .br (.ne (.var "sn") (.var "ov")) 774,   -- 770
      .assign "ov" (.var "sn"),   -- 771
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 772
      .jmp 770,   -- 773
      .jmp 775,   -- 774
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 775
      .assign "i" (.add (.var "i") (.lit 1)),   -- 776
      .jmp 764,   -- 777
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 778
      .assign "pt" (.lit 0),   -- 779
      .jmp 781,   -- 780
      .br (.ne (.var "pf") (.lit 0)) 791,   -- 781
      .assign "f" (.var "pf"),   -- 782
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 783
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 784
      .br (.ne (.var "sn") (.var "ov")) 789,   -- 785
      .assign "ov" (.var "sn"),   -- 786
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 787
      .jmp 785,   -- 788
      .assign "pf" (.lit 0),   -- 789
      .jmp 791,   -- 790
      .choose "op" (.lit 16),   -- 791
      .br (.eq (.var "op") (.lit 13)) 995,   -- 792
      .choose "fd" (.lit 129),   -- 793
      .choose "cloexec" (.lit 2),   -- 794
      .choose "minfd" (.lit 129),   -- 795
      .choose "on" (.lit 2),   -- 796
      .choose "kind" (.lit 2),   -- 797
      .br (.eq (.var "kind") (.lit 0)) 864,   -- 798
      .assign "cmd" (.lit 0),   -- 799
      .assign "fdt" (.var "tab"),   -- 800
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 804,   -- 801
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 802
      .jmp 863,   -- 803
      .assign "f" (.sym "NULL" 0),   -- 804
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 821,   -- 805
      .assign "l" (.var "fdt"),   -- 806
      .assign "me" .cpu,   -- 807
      .load "self" (Ref.at "current" (.var "me")),   -- 808
      .br .tt 815,   -- 809
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 810
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 814,   -- 811
      .jmp 815,   -- 812
      .jmp 814,   -- 813
      .jmp 809,   -- 814
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 815
      .br (.ne (.var "f") (.sym "NULL" 0)) 819,   -- 816
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 817
      .jmp 819,   -- 818
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 819
      .jmp 821,   -- 820
      .assign "hf" (.var "f"),   -- 821
      .br (.eq (.var "hf") (.sym "NULL" 0)) 825,   -- 822
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 823
      .jmp 863,   -- 824
      .assign "rf" (.lit 0),   -- 825
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 826
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 852,   -- 827
      .assign "l" (.var "fdt"),   -- 828
      .assign "me" .cpu,   -- 829
      .load "self" (Ref.at "current" (.var "me")),   -- 830
      .br .tt 837,   -- 831
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 832
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 836,   -- 833
      .jmp 837,   -- 834
      .jmp 836,   -- 835
      .jmp 831,   -- 836
      .assign "i" (.var "minfd"),   -- 837
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 850,   -- 838
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 839
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 840
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 848,   -- 841
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 842
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 843
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 844
      .assign "r" (.var "i"),   -- 845
      .jmp 853,   -- 846
      .jmp 848,   -- 847
      .assign "i" (.add (.var "i") (.lit 1)),   -- 848
      .jmp 838,   -- 849
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 850
      .jmp 853,   -- 851
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 852
      .assign "cr" (.var "r"),   -- 853
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 863,   -- 854
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 855
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 856
      .br (.ne (.var "sn") (.var "ov")) 861,   -- 857
      .assign "ov" (.var "sn"),   -- 858
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 859
      .jmp 857,   -- 860
      .assign "g_" (.lit 0),   -- 861
      .jmp 863,   -- 862
      .jmp 994,   -- 863
      .choose "cmd" (.lit 1031),   -- 864
      .assign "fdt" (.var "tab"),   -- 865
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 869,   -- 866
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 867
      .jmp 994,   -- 868
      .assign "f" (.sym "NULL" 0),   -- 869
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 886,   -- 870
      .assign "l" (.var "fdt"),   -- 871
      .assign "me" .cpu,   -- 872
      .load "self" (Ref.at "current" (.var "me")),   -- 873
      .br .tt 880,   -- 874
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 875
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 879,   -- 876
      .jmp 880,   -- 877
      .jmp 879,   -- 878
      .jmp 874,   -- 879
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 880
      .br (.ne (.var "f") (.sym "NULL" 0)) 884,   -- 881
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 882
      .jmp 884,   -- 883
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 884
      .jmp 886,   -- 885
      .assign "hf" (.var "f"),   -- 886
      .br (.eq (.var "hf") (.sym "NULL" 0)) 890,   -- 887
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 888
      .jmp 994,   -- 889
      .choose "rf" (.lit 2),   -- 890
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 900,   -- 891
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 892
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 893
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 894
      .br (.ne (.var "sn") (.var "ov")) 899,   -- 895
      .assign "ov" (.var "sn"),   -- 896
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 897
      .jmp 895,   -- 898
      .jmp 994,   -- 899
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 938,   -- 900
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 901
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 927,   -- 902
      .assign "l" (.var "fdt"),   -- 903
      .assign "me" .cpu,   -- 904
      .load "self" (Ref.at "current" (.var "me")),   -- 905
      .br .tt 912,   -- 906
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 907
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 911,   -- 908
      .jmp 912,   -- 909
      .jmp 911,   -- 910
      .jmp 906,   -- 911
      .assign "i" (.var "minfd"),   -- 912
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 925,   -- 913
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 914
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 915
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 923,   -- 916
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 917
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 918
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 919
      .assign "r" (.var "i"),   -- 920
      .jmp 928,   -- 921
      .jmp 923,   -- 922
      .assign "i" (.add (.var "i") (.lit 1)),   -- 923
      .jmp 913,   -- 924
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 925
      .jmp 928,   -- 926
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 927
      .assign "cr" (.var "r"),   -- 928
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 937,   -- 929
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 930
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 931
      .br (.ne (.var "sn") (.var "ov")) 936,   -- 932
      .assign "ov" (.var "sn"),   -- 933
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 934
      .jmp 932,   -- 935
      .jmp 937,   -- 936
      .jmp 994,   -- 937
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 958,   -- 938
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 939
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 956,   -- 940
      .assign "l" (.var "fdt"),   -- 941
      .assign "me" .cpu,   -- 942
      .load "self" (Ref.at "current" (.var "me")),   -- 943
      .br .tt 950,   -- 944
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 945
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 949,   -- 946
      .jmp 950,   -- 947
      .jmp 949,   -- 948
      .jmp 944,   -- 949
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 950
      .br (.ne (.var "f") (.sym "NULL" 0)) 954,   -- 951
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 952
      .jmp 954,   -- 953
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 954
      .jmp 956,   -- 955
      .assign "cr" (.var "r"),   -- 956
      .jmp 988,   -- 957
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 979,   -- 958
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 959
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 977,   -- 960
      .assign "l" (.var "fdt"),   -- 961
      .assign "me" .cpu,   -- 962
      .load "self" (Ref.at "current" (.var "me")),   -- 963
      .br .tt 970,   -- 964
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 965
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 969,   -- 966
      .jmp 970,   -- 967
      .jmp 969,   -- 968
      .jmp 964,   -- 969
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 970
      .br (.ne (.var "f") (.sym "NULL" 0)) 975,   -- 971
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 972
      .assign "r" (.lit 0),   -- 973
      .jmp 975,   -- 974
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 975
      .jmp 977,   -- 976
      .assign "cr" (.var "r"),   -- 977
      .jmp 988,   -- 978
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 982,   -- 979
      .load "cr" (Ref.at "aflags" (.var "hf")),   -- 980
      .jmp 988,   -- 981
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 987,   -- 982
      .assign "sets" (.add (.var "sets") (.lit 1)),   -- 983
      .assign "setf" (.var "hf"),   -- 984
      .assign "cr" (.lit 0),   -- 985
      .jmp 988,   -- 986
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 987
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 988
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 989
      .br (.ne (.var "sn") (.var "ov")) 994,   -- 990
      .assign "ov" (.var "sn"),   -- 991
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 992
      .jmp 990,   -- 993
      .jmp 1216,   -- 994
      .br (.eq (.var "op") (.lit 14)) 1216,   -- 995
      .assign "fdt" (.var "tab"),   -- 996
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1000,   -- 997
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 998
      .jmp 1131,   -- 999
      .choose "fl" (.lit 2),   -- 1000
      .br (.eq (.var "fl") (.lit 0)) 1004,   -- 1001
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1002
      .jmp 1131,   -- 1003
      .choose "nf" (.lit 3),   -- 1004
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1005
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1006
      .br (.eq (.var "ok") (.lit 0)) 1024,   -- 1007
      .assign "fa" (.var "nf"),   -- 1008
      .choose "nf" (.lit 3),   -- 1009
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1010
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1011
      .br (.eq (.var "ok") (.lit 0)) 1016,   -- 1012
      .assign "fb" (.var "nf"),   -- 1013
      .assign "pr" (.lit 0),   -- 1014
      .jmp 1023,   -- 1015
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1016
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1017
      .br (.ne (.var "sn") (.var "ov")) 1022,   -- 1018
      .assign "ov" (.var "sn"),   -- 1019
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1020
      .jmp 1018,   -- 1021
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1022
      .jmp 1025,   -- 1023
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1024
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1131,   -- 1025
      .assign "minfd" (.lit 0),   -- 1026
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1027
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1052,   -- 1028
      .assign "l" (.var "fdt"),   -- 1029
      .assign "me" .cpu,   -- 1030
      .load "self" (Ref.at "current" (.var "me")),   -- 1031
      .br .tt 1038,   -- 1032
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1033
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1037,   -- 1034
      .jmp 1038,   -- 1035
      .jmp 1037,   -- 1036
      .jmp 1032,   -- 1037
      .assign "i" (.var "minfd"),   -- 1038
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1050,   -- 1039
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1040
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1041
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1048,   -- 1042
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 1043
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1044
      .assign "r" (.var "i"),   -- 1045
      .jmp 1053,   -- 1046
      .jmp 1048,   -- 1047
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1048
      .jmp 1039,   -- 1049
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1050
      .jmp 1053,   -- 1051
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1052
      .assign "ra" (.var "r"),   -- 1053
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 1117,   -- 1054
      .assign "minfd" (.lit 0),   -- 1055
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1056
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1081,   -- 1057
      .assign "l" (.var "fdt"),   -- 1058
      .assign "me" .cpu,   -- 1059
      .load "self" (Ref.at "current" (.var "me")),   -- 1060
      .br .tt 1067,   -- 1061
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1062
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1066,   -- 1063
      .jmp 1067,   -- 1064
      .jmp 1066,   -- 1065
      .jmp 1061,   -- 1066
      .assign "i" (.var "minfd"),   -- 1067
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1079,   -- 1068
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1069
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1070
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1077,   -- 1071
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 1072
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1073
      .assign "r" (.var "i"),   -- 1074
      .jmp 1082,   -- 1075
      .jmp 1077,   -- 1076
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1077
      .jmp 1068,   -- 1078
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1079
      .jmp 1082,   -- 1080
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1081
      .assign "rb" (.var "r"),   -- 1082
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 1091,   -- 1083
      .assign "kT" (.var "fdt"),   -- 1084
      .assign "kA" (.var "ra"),   -- 1085
      .assign "kB" (.var "rb"),   -- 1086
      .assign "kRd" (.var "fa"),   -- 1087
      .assign "kWr" (.var "fb"),   -- 1088
      .assign "pr" (.lit 0),   -- 1089
      .jmp 1116,   -- 1090
      .assign "fd" (.var "ra"),   -- 1091
      .assign "l" (.var "fdt"),   -- 1092
      .assign "me" .cpu,   -- 1093
      .load "self" (Ref.at "current" (.var "me")),   -- 1094
      .br .tt 1101,   -- 1095
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1096
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1100,   -- 1097
      .jmp 1101,   -- 1098
      .jmp 1100,   -- 1099
      .jmp 1095,   -- 1100
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1101
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1102
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1103
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1104
      .br (.ne (.var "sn") (.var "ov")) 1109,   -- 1105
      .assign "ov" (.var "sn"),   -- 1106
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1107
      .jmp 1105,   -- 1108
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1109
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1110
      .br (.ne (.var "sn") (.var "ov")) 1115,   -- 1111
      .assign "ov" (.var "sn"),   -- 1112
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1113
      .jmp 1111,   -- 1114
      .assign "pr" (.var "rb"),   -- 1115
      .jmp 1130,   -- 1116
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1117
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1118
      .br (.ne (.var "sn") (.var "ov")) 1123,   -- 1119
      .assign "ov" (.var "sn"),   -- 1120
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1121
      .jmp 1119,   -- 1122
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1123
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1124
      .br (.ne (.var "sn") (.var "ov")) 1129,   -- 1125
      .assign "ov" (.var "sn"),   -- 1126
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1127
      .jmp 1125,   -- 1128
      .assign "pr" (.var "ra"),   -- 1129
      .jmp 1131,   -- 1130
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1215,   -- 1131
      .choose "go" (.lit 2),   -- 1132
      .br (.ne (.var "go") (.lit 0)) 1177,   -- 1133
      .assign "fdt" (.var "kT"),   -- 1134
      .assign "ra" (.var "kA"),   -- 1135
      .assign "rb" (.var "kB"),   -- 1136
      .assign "fa" (.var "kRd"),   -- 1137
      .assign "fb" (.var "kWr"),   -- 1138
      .assign "fd" (.var "ra"),   -- 1139
      .assign "l" (.var "fdt"),   -- 1140
      .assign "me" .cpu,   -- 1141
      .load "self" (Ref.at "current" (.var "me")),   -- 1142
      .br .tt 1149,   -- 1143
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1144
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1148,   -- 1145
      .jmp 1149,   -- 1146
      .jmp 1148,   -- 1147
      .jmp 1143,   -- 1148
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1149
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1150
      .assign "fd" (.var "rb"),   -- 1151
      .assign "l" (.var "fdt"),   -- 1152
      .assign "me" .cpu,   -- 1153
      .load "self" (Ref.at "current" (.var "me")),   -- 1154
      .br .tt 1161,   -- 1155
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1156
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1160,   -- 1157
      .jmp 1161,   -- 1158
      .jmp 1160,   -- 1159
      .jmp 1155,   -- 1160
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1161
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1162
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1163
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1164
      .br (.ne (.var "sn") (.var "ov")) 1169,   -- 1165
      .assign "ov" (.var "sn"),   -- 1166
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1167
      .jmp 1165,   -- 1168
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1169
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1170
      .br (.ne (.var "sn") (.var "ov")) 1175,   -- 1171
      .assign "ov" (.var "sn"),   -- 1172
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1173
      .jmp 1171,   -- 1174
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1175
      .jmp 1214,   -- 1176
      .assign "fdt" (.var "kT"),   -- 1177
      .assign "ra" (.var "kA"),   -- 1178
      .assign "rb" (.var "kB"),   -- 1179
      .assign "fa" (.var "kRd"),   -- 1180
      .assign "fb" (.var "kWr"),   -- 1181
      .assign "fd" (.var "ra"),   -- 1182
      .assign "f" (.var "fa"),   -- 1183
      .choose "cloexec" (.lit 2),   -- 1184
      .assign "l" (.var "fdt"),   -- 1185
      .assign "me" .cpu,   -- 1186
      .load "self" (Ref.at "current" (.var "me")),   -- 1187
      .br .tt 1194,   -- 1188
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1189
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1193,   -- 1190
      .jmp 1194,   -- 1191
      .jmp 1193,   -- 1192
      .jmp 1188,   -- 1193
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1194
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 1195
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 1196
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1197
      .assign "fd" (.var "rb"),   -- 1198
      .assign "f" (.var "fb"),   -- 1199
      .choose "cloexec" (.lit 2),   -- 1200
      .assign "l" (.var "fdt"),   -- 1201
      .assign "me" .cpu,   -- 1202
      .load "self" (Ref.at "current" (.var "me")),   -- 1203
      .br .tt 1210,   -- 1204
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1205
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1209,   -- 1206
      .jmp 1210,   -- 1207
      .jmp 1209,   -- 1208
      .jmp 1204,   -- 1209
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1210
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 1211
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 1212
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1213
      .jmp 1215,   -- 1214
      .jmp 1216,   -- 1215
      .jmp 2   -- 1216
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = 1217 := by decide +kernel

/-- The pc map, printed from `phiAll`. -/
def phiT : List Nat :=
  [0, 1, 2, 3, 3, 3, 3, 3, 125, 126, 127, 128, 128, 128, 129, 130, 131, 132, 133, 134, 135, 136,
   137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 3, 3, 450, 450, 450, 450, 450, 450, 450, 450,
   450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455, 456,
   457, 458, 2, 3, 128, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142,
   143, 144, 145, 146, 3, 3, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450,
   450, 450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 128, 128, 129,
   130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 3, 3, 450,
   450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450,
   450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 128, 128, 129, 130, 131, 132, 133, 134, 135,
   136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 3, 3, 450, 450, 450, 450, 450, 450, 450,
   450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455,
   456, 457, 458, 2, 3, 128, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141,
   142, 143, 144, 145, 146, 3, 3, 450, 450, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 128,
   129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 3, 3,
   450, 450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 3, 3, 149, 150,
   151, 152, 152, 30, 30, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166,
   167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 177, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11,
   12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
   36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
   60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83,
   84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105,
   106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124,
   125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
   144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162,
   163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181,
   182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200,
   201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219,
   220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238,
   239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257,
   258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276,
   277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295,
   296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314,
   315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333,
   334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352,
   353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371,
   372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390,
   391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409,
   410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428,
   429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447,
   448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 464, 464,
   465, 466, 467, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
   483, 484, 485, 486, 487, 487, 488, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509,
   510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 525, 526, 527,
   528, 529, 530, 531, 532, 533, 583, 464, 465, 466, 467, 467, 468, 469, 470, 471, 472, 473, 474,
   475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 487, 488, 489, 490, 490, 491,
   492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510,
   511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 525, 526, 527, 528,
   529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547,
   548, 549, 550, 551, 552, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565,
   566, 567, 568, 569, 570, 571, 572, 572, 573, 574, 574, 575, 576, 576, 576, 576, 577, 577, 578,
   579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597,
   598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616,
   617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635,
   636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654,
   655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673,
   674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692,
   693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711,
   712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730,
   731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749,
   750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768,
   769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787,
   788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805]

#guard phiT == phiAll

/-- The map: fd.lean's words and locals kept (files/fd_inv.lean's
`rmap` names them), the joined program's own dropped: a call's
results and answers, the test's choices. -/
def m : RMap :=
  { keepW := Fd.rmap.keepW, keepL := Fd.rmap.keepL, φ := fun p => phiT.getD p 806 }

/-- Where fd.lean's round begins. -/
def roundAt : Nat := 336

/-- The six calls' arm: where fd.lean's sixth operation is chosen
(the ghost), its test for a table, and each call's test for a file
after its get. -/
def glueOp6 : Nat := 7
def glueTab6 : Nat := 8
def glueNull : List Nat := [31, 84, 137, 190, 243, 277]

/-- sys_close's arm: where fd.lean's seventh operation is chosen, its
test for a table, the call's own assignment of the table, its test of
it, the branch that test never takes, and the round's end. -/
def glueOp7 : Nat := 298
def glueTab7 : Nat := 299
def glueSame : Nat := 302
def glueBrF : Nat := 303
def glueDead : List Nat := [304, 305]
def glueTail : Nat := 332
/-- sys_dup's and sys_fcntl's places. In sys_dup's arm: the ghost
that makes the request F_DUPFD, where fd.lean's operation chooses
its request; the ghost at the install, where it chooses that the
file refuses nothing and walks its two tests of the request to the
install. In each call, the test of the install's result. -/
def glueCmd0 : Nat := 799
def gluePa : Nat := 825
def glueBrJ : Nat := 854
def glueBr : Nat := 929
def glueBrs : List Nat := [glueBrJ, glueBr]
/-- In each of the six calls, after its put: where fd.lean's round
makes its second choice (the second of the three ghosts). -/
def glueXo : List Nat := [62, 115, 168, 221, 256, 294]

/-! The glue instructions are what the simulation's lemmas take them
to be, and stand where they say. -/

theorem roundAt_ok : progL[roundAt]? = some (.choose "op" (.lit 13)) ∧ m.φ roundAt = 3 := by
  decide +kernel

theorem glueOp6_ok :
    progL[glueOp6]? = some (.assign "op" (.lit 6)) ∧ m.φ glueOp6 = 3 ∧ m.φ (glueOp6 + 1) = 125 := by
  decide +kernel

theorem glueTab6_ok :
    ∃ q, progL[glueTab6]? = some (.br (.ne (.var "tab") (.lit 0)) q) ∧ m.φ glueTab6 = 125 ∧
      m.φ (glueTab6 + 1) = 126 ∧ m.φ q = 3 :=
  ⟨297, by decide +kernel⟩

def nullAt (p : Nat) : Bool :=
  match progL[p]? with
  | some (.br c q) =>
      c == .eq (.var "f") (.sym "NULL" 0) && m.φ p == 146 && m.φ (p + 1) == 3 && m.φ q == 450
  | _ => false

theorem glueNull_ok : glueNull.all nullAt = true := by decide +kernel

theorem glueOp7_ok :
    progL[glueOp7]? = some (.assign "op" (.lit 7)) ∧ m.φ glueOp7 = 3 ∧ m.φ (glueOp7 + 1) = 149 := by
  decide +kernel

theorem glueTab7_ok :
    ∃ q, progL[glueTab7]? = some (.br (.ne (.var "tab") (.lit 0)) q) ∧ m.φ glueTab7 = 149 ∧
      m.φ (glueTab7 + 1) = 150 ∧ m.φ q = 3 :=
  ⟨334, by decide +kernel⟩

theorem glueSame_ok :
    progL[glueSame]? = some (.assign "fdt" (.var "tab")) ∧ m.φ glueSame = 152 ∧
      m.φ (glueSame + 1) = 152 := by
  decide +kernel

theorem glueBrF_ok :
    ∃ q, progL[glueBrF]? = some (.br (.eq (.var "fdt") (.sym "NULL" 0)) q) ∧ m.φ glueBrF = 152 ∧
      m.φ q = 152 :=
  ⟨306, by decide +kernel⟩

theorem glueDead_ok : glueDead.all (fun p => m.φ p == 30) = true := by decide +kernel

theorem glueTail_ok :
    progL[glueTail]? = some (.assign "g_" (.lit 0)) ∧ m.φ glueTail = 177 ∧
      m.φ (glueTail + 1) = 3 := by
  decide +kernel

def xoAt (p : Nat) : Bool :=
  progL[p]? == some (.assign "g_" (.lit 0)) && m.φ p == 458 && m.φ (p + 1) == 2

theorem glueXo_ok : glueXo.all xoAt = true := by decide +kernel

theorem glueCmd0_ok :
    progL[glueCmd0]? = some (.assign "cmd" (.lit 0)) ∧ m.φ glueCmd0 = 464 ∧
      m.φ (glueCmd0 + 1) = 465 := by
  decide +kernel

theorem gluePa_ok :
    progL[gluePa]? = some (.assign "rf" (.lit 0)) ∧ m.φ gluePa = 488 ∧ m.φ (gluePa + 1) = 498 := by
  decide +kernel

/-- IS_ERR of the caller's result, fdtab.lean's `isErr`. -/
def isErrCr : Cond := .lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")

theorem glueBr_ok :
    ∃ q, progL[glueBr]? = some (.br isErrCr q) ∧ m.φ glueBr = 525 ∧ m.φ (glueBr + 1) = 526 ∧
      m.φ q = 533 :=
  ⟨937, by decide +kernel⟩

theorem glueBrJ_ok :
    ∃ q, progL[glueBrJ]? = some (.br isErrCr q) ∧ m.φ glueBrJ = 525 ∧ m.φ (glueBrJ + 1) = 526 ∧
      m.φ q = 583 :=
  ⟨863, by decide +kernel⟩

/-- One instruction's kind. -/
def cls (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
      stutterOK m p ins || matchOK m Fd.progAL p ins || p == glueOp6 || p == glueTab6 ||
        glueNull.contains p || p == glueOp7 || p == glueTab7 || p == glueSame || p == glueBrF ||
        p == glueTail || glueDead.contains p || glueXo.contains p || p == glueCmd0 ||
        p == gluePa || p == glueBr || p == glueBrJ
  | none => true

/-! ## Two facts of the joined program's own text

Checked here with the kinds, one evaluation for them all, and read
in files/calls_fd_sim.lean (`rec_inv`, `nz_inv`; for sys_dup and
sys_fcntl `cr_inv`, `cmd_inv`). -/

/-- An instruction's assignment to the local `x`, if it makes one. -/
def writesL (x : String) : Instr → Bool
  | .assign y _ | .load y _ | .fetchAdd y _ _ | .cas y _ _ _ | .xchg y _ _ | .choose y _ => y == x
  | _ => false

/-- The places `T` are reached only from the assignment `x = y`,
falling into them. -/
def recG (T : List Nat) (x y : String) (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
      ins.plain && (ins.succs p).all fun q =>
        !T.contains q || (ins == .assign x (.var y) && q == p + 1)
  | none => true

/-- Inside a call with a file: from the far side of the test for one
to the put's last exchange. -/
def inCall (p : Nat) : Bool := p < roundAt && 450 ≤ m.φ p && m.φ p ≤ 455

/-- That region is entered only by a test for a file that found one,
and no instruction in it assigns `f`. -/
def nzAt (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
      ins.plain && (ins.succs p).all fun q =>
        !inCall q || (inCall p && !writesL "f" ins) ||
          (match ins with
           | .br c t => c == .eq (.var "f") (.sym "NULL" 0) && q == t && t != p + 1
           | _ => false)
  | none => true

/-- sys_dup's instructions from its ghost to the install's. -/
def inDup (p : Nat) : Bool := glueCmd0 < p && p ≤ gluePa

/-- That stretch is entered only by the ghost `cmd = 0`, and no
instruction in it assigns `cmd`. -/
def cmdAt (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
      ins.plain && (ins.succs p).all fun q =>
        !inDup q || (inDup p && !writesL "cmd" ins) ||
          (ins == .assign "cmd" (.lit 0) && q == p + 1)
  | none => true

/-- Every check of one instruction. -/
def allAt (p : Nat) : Bool :=
  cls p && recG glueNull "pf" "f" p && nzAt p && recG glueBrs "cr" "r" p && cmdAt p

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation (files/fd_inv.lean's way). -/

set_option maxRecDepth 100000 in
theorem all_chunk0 : (List.range' 0 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk1 : (List.range' 100 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk2 : (List.range' 200 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk3 : (List.range' 300 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk4 : (List.range' 400 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk5 : (List.range' 500 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk6 : (List.range' 600 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk7 : (List.range' 700 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk8 : (List.range' 800 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk9 : (List.range' 900 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk10 : (List.range' 1000 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk11 : (List.range' 1100 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk12 : (List.range' 1200 17).all allAt = true := by decide +kernel

theorem all_at (p : Nat) (hp : p < 1217) : allAt p = true := by
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 all_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 all_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 all_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 all_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 all_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 all_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 all_chunk6 p (hmem 600 100 (by omega) (by omega))
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 all_chunk7 p (hmem 700 100 (by omega) (by omega))
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 all_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 all_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 all_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 all_chunk11 p (hmem 1100 100 (by omega) (by omega))
  exact List.all_eq_true.1 all_chunk12 p (hmem 1200 17 (by omega) (by omega))

theorem cls_all (p : Nat) (hp : p < 1217) : cls p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem rec_at (p : Nat) (hp : p < 1217) : recG glueNull "pf" "f" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem nz_at (p : Nat) (hp : p < 1217) : nzAt p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.2

theorem cr_at (p : Nat) (hp : p < 1217) : recG glueBrs "cr" "r" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.2

theorem cmd_at (p : Nat) (hp : p < 1217) : cmdAt p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.2

end Files.CallsFd
