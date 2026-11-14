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
* one of thirty-seven named places, argued in files/calls_fd_sim.lean.
  Where fd.lean's program takes steps the call's text does not have:
  the choice of its operation (`glueOp6`, `glueOp7`), the test for a
  table (`glueTab6`, `glueTab7`), each of the six calls' test for a
  file (`glueNull`), the end of its round after sys_close
  (`glueTail`), its round's second choice after each of the six calls'
  puts (`glueXo`), and in sys_dup, which fd.lean's operation takes as
  sys_fcntl's F_DUPFD arm, the two choices that text does not make
  (`glueCmd0`, `gluePa`). Where the two programs test different locals
  that are equal: the install's result in sys_dup and sys_fcntl
  (`glueBrJ`, `glueBr`). Where the call's text takes a step that
  changes nothing: sys_close's own assignment of the table
  (`glueSame`) and its test of it (`glueBrF`), with the branch that
  test never takes (`glueDead`). In sys_dup2 and sys_dup3 (grain c17),
  where fd.lean's program chooses its operation and passes its test
  for a table at the first call on the table (`glueW6`, `glueW8`),
  chooses the descriptors the call hands over (`glueCh`), and ends its
  round after fd_dup2 (`glueT225`); sys_dup2's lookup's test for a
  file and its put's second choice are the six calls' (`glueNull`,
  `glueXo`).

The check of the table's checks also reads two facts of regions of the
text (`regOK`): inside sys_dup2's and sys_dup3's arms the CPU has a
table (entered only by the arm's test for one, which nothing inside
writes), and the descriptors the test hands over are below their
choices' bound (only those choices assign them).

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
      .br .tt 1375,   -- 2
      .choose "again" (.lit 2),   -- 3
      .br (.ne (.var "again") (.lit 0)) 494,   -- 4
      .choose "kind" (.lit 4),   -- 5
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
      .jmp 492,   -- 297
      .br (.eq (.var "kind") (.lit 1)) 336,   -- 298
      .assign "op" (.lit 7),   -- 299
      .br (.ne (.var "tab") (.lit 0)) 335,   -- 300
      .assign "fdt" (.var "tab"),   -- 301
      .choose "fd" (.lit 129),   -- 302
      .assign "fdt" (.var "tab"),   -- 303
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 307,   -- 304
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 305
      .jmp 334,   -- 306
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 307
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 332,   -- 308
      .assign "l" (.var "fdt"),   -- 309
      .assign "me" .cpu,   -- 310
      .load "self" (Ref.at "current" (.var "me")),   -- 311
      .br .tt 318,   -- 312
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 313
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 317,   -- 314
      .jmp 318,   -- 315
      .jmp 317,   -- 316
      .jmp 312,   -- 317
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 318
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 319
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 320
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 321
      .br (.ne (.var "f") (.sym "NULL" 0)) 331,   -- 322
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 323
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 324
      .br (.ne (.var "sn") (.var "ov")) 329,   -- 325
      .assign "ov" (.var "sn"),   -- 326
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 327
      .jmp 325,   -- 328
      .assign "r" (.lit 0),   -- 329
      .jmp 331,   -- 330
      .jmp 332,   -- 331
      .assign "cr" (.var "r"),   -- 332
      .assign "g_" (.lit 0),   -- 333
      .jmp 335,   -- 334
      .jmp 492,   -- 335
      .br (.eq (.var "kind") (.lit 2)) 430,   -- 336
      .choose "xo" (.lit 129),   -- 337
      .choose "xn" (.lit 129),   -- 338
      .br (.ne (.var "tab") (.lit 0)) 429,   -- 339
      .assign "dt" (.var "tab"),   -- 340
      .br (.eq (.var "dt") (.sym "NULL" 0)) 344,   -- 341
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 342
      .jmp 428,   -- 343
      .br (.eq (.var "xo") (.var "xn")) 381,   -- 344
      .assign "op" (.lit 6),   -- 345
      .assign "fdt" (.var "tab"),   -- 346
      .assign "fd" (.var "xo"),   -- 347
      .assign "f" (.sym "NULL" 0),   -- 348
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 365,   -- 349
      .assign "l" (.var "fdt"),   -- 350
      .assign "me" .cpu,   -- 351
      .load "self" (Ref.at "current" (.var "me")),   -- 352
      .br .tt 359,   -- 353
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 354
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 358,   -- 355
      .jmp 359,   -- 356
      .jmp 358,   -- 357
      .jmp 353,   -- 358
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 359
      .br (.ne (.var "f") (.sym "NULL" 0)) 363,   -- 360
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 361
      .jmp 363,   -- 362
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 363
      .jmp 365,   -- 364
      .assign "pf" (.var "f"),   -- 365
      .br (.eq (.var "f") (.sym "NULL" 0)) 369,   -- 366
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 367
      .jmp 380,   -- 368
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 369
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 370
      .br (.ne (.var "sn") (.var "ov")) 375,   -- 371
      .assign "ov" (.var "sn"),   -- 372
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 373
      .jmp 371,   -- 374
      .assign "pf" (.lit 0),   -- 375
      .assign "g_" (.lit 0),   -- 376
      .assign "g_" (.lit 0),   -- 377
      .assign "g_" (.lit 0),   -- 378
      .assign "cr" (.var "xn"),   -- 379
      .jmp 428,   -- 380
      .assign "op" (.lit 8),   -- 381
      .assign "fdt" (.var "tab"),   -- 382
      .assign "oldfd" (.var "xo"),   -- 383
      .assign "newfd" (.var "xn"),   -- 384
      .choose "cloexec" (.lit 2),   -- 385
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 386
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 426,   -- 387
      .assign "l" (.var "fdt"),   -- 388
      .assign "me" .cpu,   -- 389
      .load "self" (Ref.at "current" (.var "me")),   -- 390
      .br .tt 397,   -- 391
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 392
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 396,   -- 393
      .jmp 397,   -- 394
      .jmp 396,   -- 395
      .jmp 391,   -- 396
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 397
      .br (.eq (.var "f") (.sym "NULL" 0)) 402,   -- 398
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 399
      .jmp 426,   -- 400
      .jmp 402,   -- 401
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 402
      .br (.ne (.var "rv") (.lit 0)) 408,   -- 403
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 404
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 405
      .jmp 426,   -- 406
      .jmp 408,   -- 407
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 408
      .br (.ne (.var "of") (.var "f")) 413,   -- 409
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 410
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 411
      .jmp 414,   -- 412
      .assign "of" (.sym "NULL" 0),   -- 413
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 414
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 415
      .br (.ne (.var "of") (.sym "NULL" 0)) 424,   -- 416
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 417
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 418
      .br (.ne (.var "sn") (.var "ov")) 423,   -- 419
      .assign "ov" (.var "sn"),   -- 420
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 421
      .jmp 419,   -- 422
      .jmp 424,   -- 423
      .assign "r" (.var "newfd"),   -- 424
      .jmp 426,   -- 425
      .assign "cr" (.var "r"),   -- 426
      .assign "g_" (.lit 0),   -- 427
      .jmp 429,   -- 428
      .jmp 492,   -- 429
      .choose "xo" (.lit 129),   -- 430
      .choose "xn" (.lit 129),   -- 431
      .choose "flags" (.lit 524289),   -- 432
      .br (.ne (.var "tab") (.lit 0)) 492,   -- 433
      .assign "dt" (.var "tab"),   -- 434
      .br (.eq (.var "dt") (.sym "NULL" 0)) 438,   -- 435
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 436
      .jmp 491,   -- 437
      .br (.eq (.var "xo") (.var "xn")) 441,   -- 438
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 439
      .jmp 491,   -- 440
      .br (.and (.ne (.var "flags") (.lit 0)) (.ne (.var "flags") (.sym "O_CLOEXEC" 524288))) 444,   -- 441
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 442
      .jmp 491,   -- 443
      .assign "op" (.lit 8),   -- 444
      .assign "fdt" (.var "tab"),   -- 445
      .assign "oldfd" (.var "xo"),   -- 446
      .assign "newfd" (.var "xn"),   -- 447
      .choose "cloexec" (.lit 2),   -- 448
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 449
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 489,   -- 450
      .assign "l" (.var "fdt"),   -- 451
      .assign "me" .cpu,   -- 452
      .load "self" (Ref.at "current" (.var "me")),   -- 453
      .br .tt 460,   -- 454
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 455
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 459,   -- 456
      .jmp 460,   -- 457
      .jmp 459,   -- 458
      .jmp 454,   -- 459
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 460
      .br (.eq (.var "f") (.sym "NULL" 0)) 465,   -- 461
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 462
      .jmp 489,   -- 463
      .jmp 465,   -- 464
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 465
      .br (.ne (.var "rv") (.lit 0)) 471,   -- 466
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 467
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 468
      .jmp 489,   -- 469
      .jmp 471,   -- 470
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 471
      .br (.ne (.var "of") (.var "f")) 476,   -- 472
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 473
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 474
      .jmp 477,   -- 475
      .assign "of" (.sym "NULL" 0),   -- 476
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 477
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 478
      .br (.ne (.var "of") (.sym "NULL" 0)) 487,   -- 479
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 480
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 481
      .br (.ne (.var "sn") (.var "ov")) 486,   -- 482
      .assign "ov" (.var "sn"),   -- 483
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 484
      .jmp 482,   -- 485
      .jmp 487,   -- 486
      .assign "r" (.var "newfd"),   -- 487
      .jmp 489,   -- 488
      .assign "cr" (.var "r"),   -- 489
      .assign "g_" (.lit 0),   -- 490
      .jmp 492,   -- 491
      .choose "again" (.lit 2),   -- 492
      .jmp 4,   -- 493
      .choose "op" (.lit 13),   -- 494
      .br (.eq (.var "op") (.lit 0)) 508,   -- 495
      .br (.eq (.var "tab") (.lit 0)) 507,   -- 496
      .choose "nt" (.lit 4),   -- 497
      .br (.ne (.var "nt") (.lit 0)) 505,   -- 498
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 499
      .br (.eq (.var "ok") (.lit 0)) 503,   -- 500
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 501
      .jmp 504,   -- 502
      .assign "nt" (.lit 0),   -- 503
      .jmp 505,   -- 504
      .assign "tab" (.var "nt"),   -- 505
      .jmp 507,   -- 506
      .jmp 910,   -- 507
      .br (.eq (.var "op") (.lit 1)) 551,   -- 508
      .br (.ne (.var "tab") (.lit 0)) 550,   -- 509
      .assign "src" (.var "tab"),   -- 510
      .choose "nt" (.lit 4),   -- 511
      .br (.ne (.var "nt") (.lit 0)) 519,   -- 512
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 513
      .br (.eq (.var "ok") (.lit 0)) 517,   -- 514
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 515
      .jmp 518,   -- 516
      .assign "nt" (.lit 0),   -- 517
      .jmp 519,   -- 518
      .br (.eq (.var "nt") (.sym "NULL" 0)) 522,   -- 519
      .jmp 543,   -- 520
      .jmp 522,   -- 521
      .assign "l" (.var "src"),   -- 522
      .assign "me" .cpu,   -- 523
      .load "self" (Ref.at "current" (.var "me")),   -- 524
      .br .tt 531,   -- 525
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 526
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 530,   -- 527
      .jmp 531,   -- 528
      .jmp 530,   -- 529
      .jmp 525,   -- 530
      .assign "i" (.lit 0),   -- 531
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 542,   -- 532
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 533
      .br (.ne (.var "f") (.sym "NULL" 0)) 538,   -- 534
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 535
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 536
      .jmp 538,   -- 537
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 538
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "e"),   -- 539
      .assign "i" (.add (.var "i") (.lit 1)),   -- 540
      .jmp 532,   -- 541
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 542
      .br (.ne (.var "nt") (.lit 0)) 549,   -- 543
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 544
      .br (.ne (.var "bx") (.lit 0)) 548,   -- 545
      .assign "pt" (.var "nt"),   -- 546
      .jmp 548,   -- 547
      .jmp 549,   -- 548
      .jmp 550,   -- 549
      .jmp 910,   -- 550
      .br (.eq (.var "op") (.lit 2)) 561,   -- 551
      .br (.ne (.var "tab") (.lit 0)) 560,   -- 552
      .assign "fdt" (.var "tab"),   -- 553
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 554
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 555
      .br (.ne (.var "bx") (.lit 0)) 559,   -- 556
      .assign "pt" (.var "tab"),   -- 557
      .jmp 559,   -- 558
      .jmp 560,   -- 559
      .jmp 910,   -- 560
      .br (.eq (.var "op") (.lit 3)) 566,   -- 561
      .br (.eq (.var "tab") (.lit 0)) 565,   -- 562
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 563
      .jmp 565,   -- 564
      .jmp 910,   -- 565
      .br (.eq (.var "op") (.lit 4)) 572,   -- 566
      .br (.ne (.var "tab") (.lit 0)) 571,   -- 567
      .assign "pt" (.var "tab"),   -- 568
      .assign "tab" (.lit 0),   -- 569
      .jmp 571,   -- 570
      .jmp 910,   -- 571
      .br (.eq (.var "op") (.lit 5)) 615,   -- 572
      .br (.ne (.var "tab") (.lit 0)) 614,   -- 573
      .choose "nf" (.lit 3),   -- 574
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 575
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 576
      .br (.eq (.var "ok") (.lit 0)) 613,   -- 577
      .assign "fdt" (.var "tab"),   -- 578
      .assign "f" (.var "nf"),   -- 579
      .choose "cloexec" (.lit 2),   -- 580
      .choose "minfd" (.lit 129),   -- 581
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 582
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 608,   -- 583
      .assign "l" (.var "fdt"),   -- 584
      .assign "me" .cpu,   -- 585
      .load "self" (Ref.at "current" (.var "me")),   -- 586
      .br .tt 593,   -- 587
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 588
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 592,   -- 589
      .jmp 593,   -- 590
      .jmp 592,   -- 591
      .jmp 587,   -- 592
      .assign "i" (.var "minfd"),   -- 593
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 606,   -- 594
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 595
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 596
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 604,   -- 597
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 598
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 599
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 600
      .assign "r" (.var "i"),   -- 601
      .jmp 609,   -- 602
      .jmp 604,   -- 603
      .assign "i" (.add (.var "i") (.lit 1)),   -- 604
      .jmp 594,   -- 605
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 606
      .jmp 609,   -- 607
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 608
      .br (.lt (.var "r") (.sym "FD_MAX" 128)) 611,   -- 609
      .jmp 612,   -- 610
      .assign "pf" (.var "f"),   -- 611
      .jmp 613,   -- 612
      .jmp 614,   -- 613
      .jmp 910,   -- 614
      .br (.eq (.var "op") (.lit 6)) 639,   -- 615
      .br (.ne (.var "tab") (.lit 0)) 638,   -- 616
      .assign "fdt" (.var "tab"),   -- 617
      .choose "fd" (.lit 129),   -- 618
      .assign "f" (.sym "NULL" 0),   -- 619
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 636,   -- 620
      .assign "l" (.var "fdt"),   -- 621
      .assign "me" .cpu,   -- 622
      .load "self" (Ref.at "current" (.var "me")),   -- 623
      .br .tt 630,   -- 624
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 625
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 629,   -- 626
      .jmp 630,   -- 627
      .jmp 629,   -- 628
      .jmp 624,   -- 629
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 630
      .br (.ne (.var "f") (.sym "NULL" 0)) 634,   -- 631
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 632
      .jmp 634,   -- 633
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 634
      .jmp 636,   -- 635
      .assign "pf" (.var "f"),   -- 636
      .jmp 638,   -- 637
      .jmp 910,   -- 638
      .br (.eq (.var "op") (.lit 7)) 670,   -- 639
      .br (.ne (.var "tab") (.lit 0)) 669,   -- 640
      .assign "fdt" (.var "tab"),   -- 641
      .choose "fd" (.lit 129),   -- 642
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 643
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 668,   -- 644
      .assign "l" (.var "fdt"),   -- 645
      .assign "me" .cpu,   -- 646
      .load "self" (Ref.at "current" (.var "me")),   -- 647
      .br .tt 654,   -- 648
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 649
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 653,   -- 650
      .jmp 654,   -- 651
      .jmp 653,   -- 652
      .jmp 648,   -- 653
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 654
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 655
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 656
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 657
      .br (.ne (.var "f") (.sym "NULL" 0)) 667,   -- 658
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 659
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 660
      .br (.ne (.var "sn") (.var "ov")) 665,   -- 661
      .assign "ov" (.var "sn"),   -- 662
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 663
      .jmp 661,   -- 664
      .assign "r" (.lit 0),   -- 665
      .jmp 667,   -- 666
      .jmp 668,   -- 667
      .jmp 669,   -- 668
      .jmp 910,   -- 669
      .br (.eq (.var "op") (.lit 8)) 718,   -- 670
      .br (.ne (.var "tab") (.lit 0)) 717,   -- 671
      .assign "fdt" (.var "tab"),   -- 672
      .choose "oldfd" (.lit 129),   -- 673
      .choose "newfd" (.lit 129),   -- 674
      .choose "cloexec" (.lit 2),   -- 675
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 676
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 716,   -- 677
      .assign "l" (.var "fdt"),   -- 678
      .assign "me" .cpu,   -- 679
      .load "self" (Ref.at "current" (.var "me")),   -- 680
      .br .tt 687,   -- 681
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 682
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 686,   -- 683
      .jmp 687,   -- 684
      .jmp 686,   -- 685
      .jmp 681,   -- 686
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 687
      .br (.eq (.var "f") (.sym "NULL" 0)) 692,   -- 688
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 689
      .jmp 716,   -- 690
      .jmp 692,   -- 691
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 692
      .br (.ne (.var "rv") (.lit 0)) 698,   -- 693
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 694
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 695
      .jmp 716,   -- 696
      .jmp 698,   -- 697
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 698
      .br (.ne (.var "of") (.var "f")) 703,   -- 699
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 700
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 701
      .jmp 704,   -- 702
      .assign "of" (.sym "NULL" 0),   -- 703
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 704
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 705
      .br (.ne (.var "of") (.sym "NULL" 0)) 714,   -- 706
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 707
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 708
      .br (.ne (.var "sn") (.var "ov")) 713,   -- 709
      .assign "ov" (.var "sn"),   -- 710
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 711
      .jmp 709,   -- 712
      .jmp 714,   -- 713
      .assign "r" (.var "newfd"),   -- 714
      .jmp 716,   -- 715
      .jmp 717,   -- 716
      .jmp 910,   -- 717
      .br (.eq (.var "op") (.lit 9)) 741,   -- 718
      .br (.ne (.var "tab") (.lit 0)) 740,   -- 719
      .assign "fdt" (.var "tab"),   -- 720
      .choose "fd" (.lit 129),   -- 721
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 722
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 739,   -- 723
      .assign "l" (.var "fdt"),   -- 724
      .assign "me" .cpu,   -- 725
      .load "self" (Ref.at "current" (.var "me")),   -- 726
      .br .tt 733,   -- 727
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 728
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 732,   -- 729
      .jmp 733,   -- 730
      .jmp 732,   -- 731
      .jmp 727,   -- 732
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 733
      .br (.ne (.var "f") (.sym "NULL" 0)) 737,   -- 734
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 735
      .jmp 737,   -- 736
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 737
      .jmp 739,   -- 738
      .jmp 740,   -- 739
      .jmp 910,   -- 740
      .br (.eq (.var "op") (.lit 10)) 766,   -- 741
      .br (.ne (.var "tab") (.lit 0)) 765,   -- 742
      .assign "fdt" (.var "tab"),   -- 743
      .choose "fd" (.lit 129),   -- 744
      .choose "on" (.lit 2),   -- 745
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 746
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 764,   -- 747
      .assign "l" (.var "fdt"),   -- 748
      .assign "me" .cpu,   -- 749
      .load "self" (Ref.at "current" (.var "me")),   -- 750
      .br .tt 757,   -- 751
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 752
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 756,   -- 753
      .jmp 757,   -- 754
      .jmp 756,   -- 755
      .jmp 751,   -- 756
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 757
      .br (.ne (.var "f") (.sym "NULL" 0)) 762,   -- 758
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 759
      .assign "r" (.lit 0),   -- 760
      .jmp 762,   -- 761
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 762
      .jmp 764,   -- 763
      .jmp 765,   -- 764
      .jmp 910,   -- 765
      .br (.eq (.var "op") (.lit 11)) 875,   -- 766
      .br (.ne (.var "tab") (.lit 0)) 874,   -- 767
      .assign "fdt" (.var "tab"),   -- 768
      .assign "rb" (.sym "FD_MAX" 128),   -- 769
      .choose "minfd" (.lit 129),   -- 770
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 771
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 796,   -- 772
      .assign "l" (.var "fdt"),   -- 773
      .assign "me" .cpu,   -- 774
      .load "self" (Ref.at "current" (.var "me")),   -- 775
      .br .tt 782,   -- 776
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 777
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 781,   -- 778
      .jmp 782,   -- 779
      .jmp 781,   -- 780
      .jmp 776,   -- 781
      .assign "i" (.var "minfd"),   -- 782
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 794,   -- 783
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 784
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 785
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 792,   -- 786
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 787
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 788
      .assign "r" (.var "i"),   -- 789
      .jmp 797,   -- 790
      .jmp 792,   -- 791
      .assign "i" (.add (.var "i") (.lit 1)),   -- 792
      .jmp 783,   -- 793
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 794
      .jmp 797,   -- 795
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 796
      .assign "ra" (.var "r"),   -- 797
      .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 873,   -- 798
      .choose "two" (.lit 2),   -- 799
      .br (.ne (.var "two") (.lit 0)) 830,   -- 800
      .choose "minfd" (.lit 129),   -- 801
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 802
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 827,   -- 803
      .assign "l" (.var "fdt"),   -- 804
      .assign "me" .cpu,   -- 805
      .load "self" (Ref.at "current" (.var "me")),   -- 806
      .br .tt 813,   -- 807
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 808
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 812,   -- 809
      .jmp 813,   -- 810
      .jmp 812,   -- 811
      .jmp 807,   -- 812
      .assign "i" (.var "minfd"),   -- 813
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 825,   -- 814
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 815
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 816
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 823,   -- 817
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 818
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 819
      .assign "r" (.var "i"),   -- 820
      .jmp 828,   -- 821
      .jmp 823,   -- 822
      .assign "i" (.add (.var "i") (.lit 1)),   -- 823
      .jmp 814,   -- 824
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 825
      .jmp 828,   -- 826
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 827
      .assign "rb" (.var "r"),   -- 828
      .jmp 830,   -- 829
      .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 872,   -- 830
      .assign "fd" (.var "ra"),   -- 831
      .assign "f" (.sym "NULL" 0),   -- 832
      .choose "go" (.lit 2),   -- 833
      .br (.ne (.var "go") (.lit 0)) 842,   -- 834
      .choose "nf" (.lit 3),   -- 835
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 836
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 837
      .br (.eq (.var "ok") (.lit 0)) 841,   -- 838
      .assign "f" (.var "nf"),   -- 839
      .jmp 841,   -- 840
      .jmp 842,   -- 841
      .br (.ne (.var "f") (.sym "NULL" 0)) 858,   -- 842
      .choose "cloexec" (.lit 2),   -- 843
      .assign "l" (.var "fdt"),   -- 844
      .assign "me" .cpu,   -- 845
      .load "self" (Ref.at "current" (.var "me")),   -- 846
      .br .tt 853,   -- 847
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 848
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 852,   -- 849
      .jmp 853,   -- 850
      .jmp 852,   -- 851
      .jmp 847,   -- 852
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 853
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 854
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 855
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 856
      .jmp 869,   -- 857
      .assign "l" (.var "fdt"),   -- 858
      .assign "me" .cpu,   -- 859
      .load "self" (Ref.at "current" (.var "me")),   -- 860
      .br .tt 867,   -- 861
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 862
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 866,   -- 863
      .jmp 867,   -- 864
      .jmp 866,   -- 865
      .jmp 861,   -- 866
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 867
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 868
      .assign "ra" (.var "rb"),   -- 869
      .assign "rb" (.sym "FD_MAX" 128),   -- 870
      .jmp 830,   -- 871
      .jmp 873,   -- 872
      .jmp 874,   -- 873
      .jmp 910,   -- 874
      .br (.ne (.var "tab") (.lit 0)) 910,   -- 875
      .assign "fdt" (.var "tab"),   -- 876
      .assign "i" (.lit 0),   -- 877
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 909,   -- 878
      .assign "l" (.var "fdt"),   -- 879
      .assign "me" .cpu,   -- 880
      .load "self" (Ref.at "current" (.var "me")),   -- 881
      .br .tt 888,   -- 882
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 883
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 887,   -- 884
      .jmp 888,   -- 885
      .jmp 887,   -- 886
      .jmp 882,   -- 887
      .assign "f" (.sym "NULL" 0),   -- 888
      .br (.and (.lt (.var "i") (.sym "FD_MAX" 128)) (.eq (.var "f") (.sym "NULL" 0))) 899,   -- 889
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 890
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 891
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 897,   -- 892
      .assign "f" (.var "s"),   -- 893
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 894
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 895
      .jmp 897,   -- 896
      .assign "i" (.add (.var "i") (.lit 1)),   -- 897
      .jmp 889,   -- 898
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 899
      .br (.ne (.var "f") (.sym "NULL" 0)) 908,   -- 900
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 901
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 902
      .br (.ne (.var "sn") (.var "ov")) 907,   -- 903
      .assign "ov" (.var "sn"),   -- 904
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 905
      .jmp 903,   -- 906
      .jmp 908,   -- 907
      .jmp 878,   -- 908
      .jmp 910,   -- 909
      .br (.ne (.var "pt") (.lit 0)) 939,   -- 910
      .assign "fdt" (.var "pt"),   -- 911
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 912
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 913
      .br (.ne (.var "sn") (.var "ov")) 918,   -- 914
      .assign "ov" (.var "sn"),   -- 915
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 916
      .jmp 914,   -- 917
      .br (.ne (.var "ov") (.lit 1)) 921,   -- 918
      .jmp 937,   -- 919
      .jmp 921,   -- 920
      .assign "i" (.lit 0),   -- 921
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 936,   -- 922
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 923
      .br (.ne (.var "f") (.sym "NULL" 0)) 933,   -- 924
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 925
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 926
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 927
      .br (.ne (.var "sn") (.var "ov")) 932,   -- 928
      .assign "ov" (.var "sn"),   -- 929
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 930
      .jmp 928,   -- 931
      .jmp 933,   -- 932
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 933
      .assign "i" (.add (.var "i") (.lit 1)),   -- 934
      .jmp 922,   -- 935
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 936
      .assign "pt" (.lit 0),   -- 937
      .jmp 939,   -- 938
      .br (.ne (.var "pf") (.lit 0)) 949,   -- 939
      .assign "f" (.var "pf"),   -- 940
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 941
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 942
      .br (.ne (.var "sn") (.var "ov")) 947,   -- 943
      .assign "ov" (.var "sn"),   -- 944
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 945
      .jmp 943,   -- 946
      .assign "pf" (.lit 0),   -- 947
      .jmp 949,   -- 948
      .choose "op" (.lit 16),   -- 949
      .br (.eq (.var "op") (.lit 13)) 1153,   -- 950
      .choose "fd" (.lit 129),   -- 951
      .choose "cloexec" (.lit 2),   -- 952
      .choose "minfd" (.lit 129),   -- 953
      .choose "on" (.lit 2),   -- 954
      .choose "kind" (.lit 2),   -- 955
      .br (.eq (.var "kind") (.lit 0)) 1022,   -- 956
      .assign "cmd" (.lit 0),   -- 957
      .assign "fdt" (.var "tab"),   -- 958
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 962,   -- 959
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 960
      .jmp 1021,   -- 961
      .assign "f" (.sym "NULL" 0),   -- 962
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 979,   -- 963
      .assign "l" (.var "fdt"),   -- 964
      .assign "me" .cpu,   -- 965
      .load "self" (Ref.at "current" (.var "me")),   -- 966
      .br .tt 973,   -- 967
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 968
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 972,   -- 969
      .jmp 973,   -- 970
      .jmp 972,   -- 971
      .jmp 967,   -- 972
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 973
      .br (.ne (.var "f") (.sym "NULL" 0)) 977,   -- 974
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 975
      .jmp 977,   -- 976
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 977
      .jmp 979,   -- 978
      .assign "hf" (.var "f"),   -- 979
      .br (.eq (.var "hf") (.sym "NULL" 0)) 983,   -- 980
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 981
      .jmp 1021,   -- 982
      .assign "rf" (.lit 0),   -- 983
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 984
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1010,   -- 985
      .assign "l" (.var "fdt"),   -- 986
      .assign "me" .cpu,   -- 987
      .load "self" (Ref.at "current" (.var "me")),   -- 988
      .br .tt 995,   -- 989
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 990
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 994,   -- 991
      .jmp 995,   -- 992
      .jmp 994,   -- 993
      .jmp 989,   -- 994
      .assign "i" (.var "minfd"),   -- 995
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1008,   -- 996
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 997
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 998
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1006,   -- 999
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 1000
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 1001
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1002
      .assign "r" (.var "i"),   -- 1003
      .jmp 1011,   -- 1004
      .jmp 1006,   -- 1005
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1006
      .jmp 996,   -- 1007
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1008
      .jmp 1011,   -- 1009
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1010
      .assign "cr" (.var "r"),   -- 1011
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1021,   -- 1012
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1013
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1014
      .br (.ne (.var "sn") (.var "ov")) 1019,   -- 1015
      .assign "ov" (.var "sn"),   -- 1016
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1017
      .jmp 1015,   -- 1018
      .assign "g_" (.lit 0),   -- 1019
      .jmp 1021,   -- 1020
      .jmp 1152,   -- 1021
      .choose "cmd" (.lit 1031),   -- 1022
      .assign "fdt" (.var "tab"),   -- 1023
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1027,   -- 1024
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1025
      .jmp 1152,   -- 1026
      .assign "f" (.sym "NULL" 0),   -- 1027
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 1044,   -- 1028
      .assign "l" (.var "fdt"),   -- 1029
      .assign "me" .cpu,   -- 1030
      .load "self" (Ref.at "current" (.var "me")),   -- 1031
      .br .tt 1038,   -- 1032
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1033
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1037,   -- 1034
      .jmp 1038,   -- 1035
      .jmp 1037,   -- 1036
      .jmp 1032,   -- 1037
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 1038
      .br (.ne (.var "f") (.sym "NULL" 0)) 1042,   -- 1039
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1040
      .jmp 1042,   -- 1041
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1042
      .jmp 1044,   -- 1043
      .assign "hf" (.var "f"),   -- 1044
      .br (.eq (.var "hf") (.sym "NULL" 0)) 1048,   -- 1045
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1046
      .jmp 1152,   -- 1047
      .choose "rf" (.lit 2),   -- 1048
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 1058,   -- 1049
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1050
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1051
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1052
      .br (.ne (.var "sn") (.var "ov")) 1057,   -- 1053
      .assign "ov" (.var "sn"),   -- 1054
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1055
      .jmp 1053,   -- 1056
      .jmp 1152,   -- 1057
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 1096,   -- 1058
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1059
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1085,   -- 1060
      .assign "l" (.var "fdt"),   -- 1061
      .assign "me" .cpu,   -- 1062
      .load "self" (Ref.at "current" (.var "me")),   -- 1063
      .br .tt 1070,   -- 1064
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1065
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1069,   -- 1066
      .jmp 1070,   -- 1067
      .jmp 1069,   -- 1068
      .jmp 1064,   -- 1069
      .assign "i" (.var "minfd"),   -- 1070
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1083,   -- 1071
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1072
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1073
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1081,   -- 1074
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 1075
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 1076
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1077
      .assign "r" (.var "i"),   -- 1078
      .jmp 1086,   -- 1079
      .jmp 1081,   -- 1080
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1081
      .jmp 1071,   -- 1082
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1083
      .jmp 1086,   -- 1084
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1085
      .assign "cr" (.var "r"),   -- 1086
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1095,   -- 1087
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1088
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1089
      .br (.ne (.var "sn") (.var "ov")) 1094,   -- 1090
      .assign "ov" (.var "sn"),   -- 1091
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1092
      .jmp 1090,   -- 1093
      .jmp 1095,   -- 1094
      .jmp 1152,   -- 1095
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 1116,   -- 1096
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1097
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 1114,   -- 1098
      .assign "l" (.var "fdt"),   -- 1099
      .assign "me" .cpu,   -- 1100
      .load "self" (Ref.at "current" (.var "me")),   -- 1101
      .br .tt 1108,   -- 1102
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1103
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1107,   -- 1104
      .jmp 1108,   -- 1105
      .jmp 1107,   -- 1106
      .jmp 1102,   -- 1107
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 1108
      .br (.ne (.var "f") (.sym "NULL" 0)) 1112,   -- 1109
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 1110
      .jmp 1112,   -- 1111
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1112
      .jmp 1114,   -- 1113
      .assign "cr" (.var "r"),   -- 1114
      .jmp 1146,   -- 1115
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 1137,   -- 1116
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1117
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 1135,   -- 1118
      .assign "l" (.var "fdt"),   -- 1119
      .assign "me" .cpu,   -- 1120
      .load "self" (Ref.at "current" (.var "me")),   -- 1121
      .br .tt 1128,   -- 1122
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1123
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1127,   -- 1124
      .jmp 1128,   -- 1125
      .jmp 1127,   -- 1126
      .jmp 1122,   -- 1127
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 1128
      .br (.ne (.var "f") (.sym "NULL" 0)) 1133,   -- 1129
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 1130
      .assign "r" (.lit 0),   -- 1131
      .jmp 1133,   -- 1132
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1133
      .jmp 1135,   -- 1134
      .assign "cr" (.var "r"),   -- 1135
      .jmp 1146,   -- 1136
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 1140,   -- 1137
      .load "cr" (Ref.at "aflags" (.var "hf")),   -- 1138
      .jmp 1146,   -- 1139
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 1145,   -- 1140
      .assign "sets" (.add (.var "sets") (.lit 1)),   -- 1141
      .assign "setf" (.var "hf"),   -- 1142
      .assign "cr" (.lit 0),   -- 1143
      .jmp 1146,   -- 1144
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1145
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1146
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1147
      .br (.ne (.var "sn") (.var "ov")) 1152,   -- 1148
      .assign "ov" (.var "sn"),   -- 1149
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1150
      .jmp 1148,   -- 1151
      .jmp 1374,   -- 1152
      .br (.eq (.var "op") (.lit 14)) 1374,   -- 1153
      .assign "fdt" (.var "tab"),   -- 1154
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1158,   -- 1155
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 1156
      .jmp 1289,   -- 1157
      .choose "fl" (.lit 2),   -- 1158
      .br (.eq (.var "fl") (.lit 0)) 1162,   -- 1159
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1160
      .jmp 1289,   -- 1161
      .choose "nf" (.lit 3),   -- 1162
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1163
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1164
      .br (.eq (.var "ok") (.lit 0)) 1182,   -- 1165
      .assign "fa" (.var "nf"),   -- 1166
      .choose "nf" (.lit 3),   -- 1167
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1168
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1169
      .br (.eq (.var "ok") (.lit 0)) 1174,   -- 1170
      .assign "fb" (.var "nf"),   -- 1171
      .assign "pr" (.lit 0),   -- 1172
      .jmp 1181,   -- 1173
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1174
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1175
      .br (.ne (.var "sn") (.var "ov")) 1180,   -- 1176
      .assign "ov" (.var "sn"),   -- 1177
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1178
      .jmp 1176,   -- 1179
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1180
      .jmp 1183,   -- 1181
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1182
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1289,   -- 1183
      .assign "minfd" (.lit 0),   -- 1184
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1185
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1210,   -- 1186
      .assign "l" (.var "fdt"),   -- 1187
      .assign "me" .cpu,   -- 1188
      .load "self" (Ref.at "current" (.var "me")),   -- 1189
      .br .tt 1196,   -- 1190
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1191
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1195,   -- 1192
      .jmp 1196,   -- 1193
      .jmp 1195,   -- 1194
      .jmp 1190,   -- 1195
      .assign "i" (.var "minfd"),   -- 1196
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1208,   -- 1197
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1198
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1199
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1206,   -- 1200
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 1201
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1202
      .assign "r" (.var "i"),   -- 1203
      .jmp 1211,   -- 1204
      .jmp 1206,   -- 1205
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1206
      .jmp 1197,   -- 1207
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1208
      .jmp 1211,   -- 1209
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1210
      .assign "ra" (.var "r"),   -- 1211
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 1275,   -- 1212
      .assign "minfd" (.lit 0),   -- 1213
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1214
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1239,   -- 1215
      .assign "l" (.var "fdt"),   -- 1216
      .assign "me" .cpu,   -- 1217
      .load "self" (Ref.at "current" (.var "me")),   -- 1218
      .br .tt 1225,   -- 1219
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1220
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1224,   -- 1221
      .jmp 1225,   -- 1222
      .jmp 1224,   -- 1223
      .jmp 1219,   -- 1224
      .assign "i" (.var "minfd"),   -- 1225
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1237,   -- 1226
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1227
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1228
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1235,   -- 1229
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 1230
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1231
      .assign "r" (.var "i"),   -- 1232
      .jmp 1240,   -- 1233
      .jmp 1235,   -- 1234
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1235
      .jmp 1226,   -- 1236
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1237
      .jmp 1240,   -- 1238
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1239
      .assign "rb" (.var "r"),   -- 1240
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 1249,   -- 1241
      .assign "kT" (.var "fdt"),   -- 1242
      .assign "kA" (.var "ra"),   -- 1243
      .assign "kB" (.var "rb"),   -- 1244
      .assign "kRd" (.var "fa"),   -- 1245
      .assign "kWr" (.var "fb"),   -- 1246
      .assign "pr" (.lit 0),   -- 1247
      .jmp 1274,   -- 1248
      .assign "fd" (.var "ra"),   -- 1249
      .assign "l" (.var "fdt"),   -- 1250
      .assign "me" .cpu,   -- 1251
      .load "self" (Ref.at "current" (.var "me")),   -- 1252
      .br .tt 1259,   -- 1253
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1254
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1258,   -- 1255
      .jmp 1259,   -- 1256
      .jmp 1258,   -- 1257
      .jmp 1253,   -- 1258
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1259
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1260
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1261
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1262
      .br (.ne (.var "sn") (.var "ov")) 1267,   -- 1263
      .assign "ov" (.var "sn"),   -- 1264
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1265
      .jmp 1263,   -- 1266
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1267
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1268
      .br (.ne (.var "sn") (.var "ov")) 1273,   -- 1269
      .assign "ov" (.var "sn"),   -- 1270
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1271
      .jmp 1269,   -- 1272
      .assign "pr" (.var "rb"),   -- 1273
      .jmp 1288,   -- 1274
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1275
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1276
      .br (.ne (.var "sn") (.var "ov")) 1281,   -- 1277
      .assign "ov" (.var "sn"),   -- 1278
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1279
      .jmp 1277,   -- 1280
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1281
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1282
      .br (.ne (.var "sn") (.var "ov")) 1287,   -- 1283
      .assign "ov" (.var "sn"),   -- 1284
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1285
      .jmp 1283,   -- 1286
      .assign "pr" (.var "ra"),   -- 1287
      .jmp 1289,   -- 1288
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1373,   -- 1289
      .choose "go" (.lit 2),   -- 1290
      .br (.ne (.var "go") (.lit 0)) 1335,   -- 1291
      .assign "fdt" (.var "kT"),   -- 1292
      .assign "ra" (.var "kA"),   -- 1293
      .assign "rb" (.var "kB"),   -- 1294
      .assign "fa" (.var "kRd"),   -- 1295
      .assign "fb" (.var "kWr"),   -- 1296
      .assign "fd" (.var "ra"),   -- 1297
      .assign "l" (.var "fdt"),   -- 1298
      .assign "me" .cpu,   -- 1299
      .load "self" (Ref.at "current" (.var "me")),   -- 1300
      .br .tt 1307,   -- 1301
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1302
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1306,   -- 1303
      .jmp 1307,   -- 1304
      .jmp 1306,   -- 1305
      .jmp 1301,   -- 1306
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1307
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1308
      .assign "fd" (.var "rb"),   -- 1309
      .assign "l" (.var "fdt"),   -- 1310
      .assign "me" .cpu,   -- 1311
      .load "self" (Ref.at "current" (.var "me")),   -- 1312
      .br .tt 1319,   -- 1313
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1314
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1318,   -- 1315
      .jmp 1319,   -- 1316
      .jmp 1318,   -- 1317
      .jmp 1313,   -- 1318
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1319
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1320
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1321
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1322
      .br (.ne (.var "sn") (.var "ov")) 1327,   -- 1323
      .assign "ov" (.var "sn"),   -- 1324
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1325
      .jmp 1323,   -- 1326
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1327
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1328
      .br (.ne (.var "sn") (.var "ov")) 1333,   -- 1329
      .assign "ov" (.var "sn"),   -- 1330
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1331
      .jmp 1329,   -- 1332
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1333
      .jmp 1372,   -- 1334
      .assign "fdt" (.var "kT"),   -- 1335
      .assign "ra" (.var "kA"),   -- 1336
      .assign "rb" (.var "kB"),   -- 1337
      .assign "fa" (.var "kRd"),   -- 1338
      .assign "fb" (.var "kWr"),   -- 1339
      .assign "fd" (.var "ra"),   -- 1340
      .assign "f" (.var "fa"),   -- 1341
      .choose "cloexec" (.lit 2),   -- 1342
      .assign "l" (.var "fdt"),   -- 1343
      .assign "me" .cpu,   -- 1344
      .load "self" (Ref.at "current" (.var "me")),   -- 1345
      .br .tt 1352,   -- 1346
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1347
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1351,   -- 1348
      .jmp 1352,   -- 1349
      .jmp 1351,   -- 1350
      .jmp 1346,   -- 1351
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1352
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 1353
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 1354
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1355
      .assign "fd" (.var "rb"),   -- 1356
      .assign "f" (.var "fb"),   -- 1357
      .choose "cloexec" (.lit 2),   -- 1358
      .assign "l" (.var "fdt"),   -- 1359
      .assign "me" .cpu,   -- 1360
      .load "self" (Ref.at "current" (.var "me")),   -- 1361
      .br .tt 1368,   -- 1362
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1363
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1367,   -- 1364
      .jmp 1368,   -- 1365
      .jmp 1367,   -- 1366
      .jmp 1362,   -- 1367
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1368
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 1369
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 1370
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1371
      .jmp 1373,   -- 1372
      .jmp 1374,   -- 1373
      .jmp 2   -- 1374
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = 1375 := by decide +kernel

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
   450, 450, 450, 450, 450, 450, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 3, 3, 3, 149,
   150, 151, 152, 152, 30, 30, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165,
   166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 177, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
   3, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144,
   145, 146, 3, 3, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 3, 3, 181, 182, 183, 184, 185,
   186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204,
   205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
   224, 225, 225, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 181, 182, 183, 184, 185, 186,
   187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205,
   206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
   225, 225, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
   72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
   96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
   116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
   154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172,
   173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
   192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210,
   211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229,
   230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
   249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267,
   268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286,
   287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305,
   306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324,
   325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343,
   344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362,
   363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381,
   382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400,
   401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419,
   420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438,
   439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457,
   458, 459, 460, 461, 462, 463, 464, 464, 464, 465, 466, 467, 467, 468, 469, 470, 471, 472, 473,
   474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 487, 488, 498, 499, 500,
   501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519,
   520, 521, 522, 523, 524, 525, 525, 526, 527, 528, 529, 530, 531, 532, 533, 583, 464, 465, 466,
   467, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484,
   485, 486, 487, 487, 488, 489, 490, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501,
   502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520,
   521, 522, 523, 524, 525, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538,
   539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 552, 553, 554, 555, 556,
   557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 572, 573, 574,
   574, 575, 576, 576, 576, 576, 577, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588,
   589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607,
   608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626,
   627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645,
   646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664,
   665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683,
   684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702,
   703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721,
   722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740,
   741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759,
   760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778,
   779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797,
   798, 799, 800, 801, 802, 803, 804, 805]

#guard phiT == phiAll

/-- The map: fd.lean's words and locals kept (files/fd_inv.lean's
`rmap` names them), the joined program's own dropped: a call's
results and answers, the test's choices. -/
def m : RMap :=
  { keepW := Fd.rmap.keepW, keepL := Fd.rmap.keepL, φ := fun p => phiT.getD p 806 }

/-- Where fd.lean's round begins. -/
def roundAt : Nat := 494

/-- The six calls' arm: where fd.lean's sixth operation is chosen
(the ghost), its test for a table, and each call's test for a file
after its get. -/
def glueOp6 : Nat := 7
def glueTab6 : Nat := 8
def glueNull : List Nat := [31, 84, 137, 190, 243, 277, 366]

/-- sys_close's arm: where fd.lean's seventh operation is chosen, its
test for a table, the call's own assignment of the table, its test of
it, the branch that test never takes, and the round's end. -/
def glueOp7 : Nat := 299
def glueTab7 : Nat := 300
def glueSame : Nat := 303
def glueBrF : Nat := 304
def glueDead : List Nat := [305, 306]
def glueTail : Nat := 333
/-- sys_dup's and sys_fcntl's places. In sys_dup's arm: the ghost
that makes the request F_DUPFD, where fd.lean's operation chooses
its request; the ghost at the install, where it chooses that the
file refuses nothing and walks its two tests of the request to the
install. In each call, the test of the install's result. -/
def glueCmd0 : Nat := 957
def gluePa : Nat := 983
def glueBrJ : Nat := 1012
def glueBr : Nat := 1087
def glueBrs : List Nat := [glueBrJ, glueBr]
/-- In each of the six calls, after its put: where fd.lean's round
makes its second choice (the second of the three ghosts). -/
def glueXo : List Nat := [62, 115, 168, 221, 256, 294, 377]

/-- sys_dup2's and sys_dup3's places (grain c17). At the first call on the table,
the ghost where fd.lean's program chooses its sixth operation (the
lookup, when the descriptors are equal) or its eighth (fd_dup2); the
assignments that hand over the descriptors the call compared, where
that operation chooses them; the round's end after fd_dup2. The test
for a file after the lookup and the second choice after the put are
the six calls' (`glueNull`, `glueXo`). -/
def glueW6 : List Nat := [345]
def glueW8 : List Nat := [381, 444]
def glueCh : List Nat := [347, 383, 384, 446, 447]
def glueT225 : List Nat := [427, 490]

/-- Inside the arms of the calls that first take the table in the
middle of their text, past the arm's test for one. -/
def inTab (p : Nat) : Bool := (340 ≤ p && p ≤ 428) || (434 ≤ p && p ≤ 491)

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
  ⟨335, by decide +kernel⟩

theorem glueSame_ok :
    progL[glueSame]? = some (.assign "fdt" (.var "tab")) ∧ m.φ glueSame = 152 ∧
      m.φ (glueSame + 1) = 152 := by
  decide +kernel

theorem glueBrF_ok :
    ∃ q, progL[glueBrF]? = some (.br (.eq (.var "fdt") (.sym "NULL" 0)) q) ∧ m.φ glueBrF = 152 ∧
      m.φ q = 152 :=
  ⟨307, by decide +kernel⟩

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
  ⟨1095, by decide +kernel⟩

theorem glueBrJ_ok :
    ∃ q, progL[glueBrJ]? = some (.br isErrCr q) ∧ m.φ glueBrJ = 525 ∧ m.φ (glueBrJ + 1) = 526 ∧
      m.φ q = 583 :=
  ⟨1021, by decide +kernel⟩

def walkAt (j q : Nat) (p : Nat) : Bool :=
  progL[p]? == some (.assign "op" (.lit j)) && m.φ p == 3 && m.φ (p + 1) == q && inTab p

theorem glueW6_ok : glueW6.all (walkAt 6 126) = true := by decide +kernel
theorem glueW8_ok : glueW8.all (walkAt 8 181) = true := by decide +kernel

/-- A descriptor the test picked, handed to the place where fd.lean's
operation chooses one. -/
def chAt (p : Nat) : Bool :=
  match progL[p]? with
  | some (.assign x (.var y)) =>
      (y == "xo" || y == "xn") && Fd.progAL[m.φ p]? == some (.choose x (.lit 129)) &&
        m.φ (p + 1) == m.φ p + 1 && m.keepL x
  | _ => false

theorem glueCh_ok : glueCh.all chAt = true := by decide +kernel

def t225At (p : Nat) : Bool :=
  progL[p]? == some (.assign "g_" (.lit 0)) && m.φ p == 225 && m.φ (p + 1) == 3

theorem glueT225_ok : glueT225.all t225At = true := by decide +kernel

/-- One instruction's kind. -/
def cls (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
      stutterOK m p ins || matchOK m Fd.progAL p ins || p == glueOp6 || p == glueTab6 ||
        glueNull.contains p || p == glueOp7 || p == glueTab7 || p == glueSame || p == glueBrF ||
        p == glueTail || glueDead.contains p || glueXo.contains p || p == glueCmd0 ||
        p == gluePa || p == glueBr || p == glueBrJ || glueW6.contains p || glueW8.contains p ||
        glueCh.contains p || glueT225.contains p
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

/-- The places `R` are entered only by an instruction `E` admits, or
from inside by one that writes none of `xs` (grain c17;
files/calls_fd_sim.lean's `region_gen` reads a fact of the locals
`xs` at `R` from it). -/
def regOK (P : List Instr) (R : Nat → Bool) (xs : List String)
    (E : Nat → Instr → Nat → Bool) (p : Nat) : Bool :=
  match P[p]? with
  | some ins =>
      ins.plain && (ins.succs p).all fun q =>
        !R q || (R p && xs.all (fun x => !writesL x ins)) || E p ins q
  | none => true

/-- The arm's test for a table, falling through into the call. -/
def eTab (p : Nat) (ins : Instr) (q : Nat) : Bool :=
  match ins with
  | .br c t => c == .ne (.var "tab") (.lit 0) && q == p + 1 && t != p + 1
  | _ => false

/-- The test's choices of the descriptors it hands over. -/
def eCh (_ : Nat) (ins : Instr) (_ : Nat) : Bool :=
  ins == .choose "xo" (.lit 129) || ins == .choose "xn" (.lit 129)

/-- Every check of one instruction. -/
def allAt (p : Nat) : Bool :=
  cls p && recG glueNull "pf" "f" p && nzAt p && recG glueBrs "cr" "r" p && cmdAt p &&
    regOK progL inTab ["tab"] eTab p && regOK progL (fun _ => true) ["xo", "xn"] eCh p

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
theorem all_chunk12 : (List.range' 1200 100).all allAt = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem all_chunk13 : (List.range' 1300 75).all allAt = true := by decide +kernel

theorem all_at (p : Nat) (hp : p < 1375) : allAt p = true := by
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
  by_cases h12 : p < 1300
  · exact List.all_eq_true.1 all_chunk12 p (hmem 1200 100 (by omega) (by omega))
  exact List.all_eq_true.1 all_chunk13 p (hmem 1300 75 (by omega) (by omega))

theorem cls_all (p : Nat) (hp : p < 1375) : cls p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem rec_at (p : Nat) (hp : p < 1375) : recG glueNull "pf" "f" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem nz_at (p : Nat) (hp : p < 1375) : nzAt p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem cr_at (p : Nat) (hp : p < 1375) : recG glueBrs "cr" "r" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem cmd_at (p : Nat) (hp : p < 1375) : cmdAt p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.2

theorem tab_at (p : Nat) (hp : p < 1375) : regOK progL inTab ["tab"] eTab p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.2

theorem xo_at (p : Nat) (hp : p < 1375) : regOK progL (fun _ => true) ["xo", "xn"] eCh p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.2

end Files.CallsFd
