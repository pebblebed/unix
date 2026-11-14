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
* one of thirty-three named places, argued in files/calls_fd_sim.lean.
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
  (`glueDead`). In sys_dup2 (grain c17), where fd.lean's program
  chooses its operation and passes its test for a table at the first
  call on the table (`glueW6`, `glueW8`), chooses the descriptors the
  call hands over (`glueCh`), and ends its round after fd_dup2
  (`glueT225`); its lookup's test for a file and its put's second
  choice are the six calls' (`glueNull`, `glueXo`).

The check of the table's checks also reads two facts of regions of
the text (`regOK`): inside sys_dup2's arm the CPU has a table
(entered only by the arm's test for one, which nothing inside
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
      .br .tt 1311,   -- 2
      .choose "again" (.lit 2),   -- 3
      .br (.ne (.var "again") (.lit 0)) 430,   -- 4
      .choose "kind" (.lit 3),   -- 5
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
      .jmp 428,   -- 297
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
      .jmp 428,   -- 335
      .choose "xo" (.lit 129),   -- 336
      .choose "xn" (.lit 129),   -- 337
      .br (.ne (.var "tab") (.lit 0)) 428,   -- 338
      .assign "dt" (.var "tab"),   -- 339
      .br (.eq (.var "dt") (.sym "NULL" 0)) 343,   -- 340
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 341
      .jmp 427,   -- 342
      .br (.eq (.var "xo") (.var "xn")) 380,   -- 343
      .assign "op" (.lit 6),   -- 344
      .assign "fdt" (.var "tab"),   -- 345
      .assign "fd" (.var "xo"),   -- 346
      .assign "f" (.sym "NULL" 0),   -- 347
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 364,   -- 348
      .assign "l" (.var "fdt"),   -- 349
      .assign "me" .cpu,   -- 350
      .load "self" (Ref.at "current" (.var "me")),   -- 351
      .br .tt 358,   -- 352
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 353
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 357,   -- 354
      .jmp 358,   -- 355
      .jmp 357,   -- 356
      .jmp 352,   -- 357
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 358
      .br (.ne (.var "f") (.sym "NULL" 0)) 362,   -- 359
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 360
      .jmp 362,   -- 361
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 362
      .jmp 364,   -- 363
      .assign "pf" (.var "f"),   -- 364
      .br (.eq (.var "f") (.sym "NULL" 0)) 368,   -- 365
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 366
      .jmp 379,   -- 367
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 368
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 369
      .br (.ne (.var "sn") (.var "ov")) 374,   -- 370
      .assign "ov" (.var "sn"),   -- 371
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 372
      .jmp 370,   -- 373
      .assign "pf" (.lit 0),   -- 374
      .assign "g_" (.lit 0),   -- 375
      .assign "g_" (.lit 0),   -- 376
      .assign "g_" (.lit 0),   -- 377
      .assign "cr" (.var "xn"),   -- 378
      .jmp 427,   -- 379
      .assign "op" (.lit 8),   -- 380
      .assign "fdt" (.var "tab"),   -- 381
      .assign "oldfd" (.var "xo"),   -- 382
      .assign "newfd" (.var "xn"),   -- 383
      .choose "cloexec" (.lit 2),   -- 384
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 385
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 425,   -- 386
      .assign "l" (.var "fdt"),   -- 387
      .assign "me" .cpu,   -- 388
      .load "self" (Ref.at "current" (.var "me")),   -- 389
      .br .tt 396,   -- 390
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 391
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 395,   -- 392
      .jmp 396,   -- 393
      .jmp 395,   -- 394
      .jmp 390,   -- 395
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 396
      .br (.eq (.var "f") (.sym "NULL" 0)) 401,   -- 397
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 398
      .jmp 425,   -- 399
      .jmp 401,   -- 400
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 401
      .br (.ne (.var "rv") (.lit 0)) 407,   -- 402
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 403
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 404
      .jmp 425,   -- 405
      .jmp 407,   -- 406
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 407
      .br (.ne (.var "of") (.var "f")) 412,   -- 408
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 409
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 410
      .jmp 413,   -- 411
      .assign "of" (.sym "NULL" 0),   -- 412
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 413
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 414
      .br (.ne (.var "of") (.sym "NULL" 0)) 423,   -- 415
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 416
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 417
      .br (.ne (.var "sn") (.var "ov")) 422,   -- 418
      .assign "ov" (.var "sn"),   -- 419
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 420
      .jmp 418,   -- 421
      .jmp 423,   -- 422
      .assign "r" (.var "newfd"),   -- 423
      .jmp 425,   -- 424
      .assign "cr" (.var "r"),   -- 425
      .assign "g_" (.lit 0),   -- 426
      .jmp 428,   -- 427
      .choose "again" (.lit 2),   -- 428
      .jmp 4,   -- 429
      .choose "op" (.lit 13),   -- 430
      .br (.eq (.var "op") (.lit 0)) 444,   -- 431
      .br (.eq (.var "tab") (.lit 0)) 443,   -- 432
      .choose "nt" (.lit 4),   -- 433
      .br (.ne (.var "nt") (.lit 0)) 441,   -- 434
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 435
      .br (.eq (.var "ok") (.lit 0)) 439,   -- 436
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 437
      .jmp 440,   -- 438
      .assign "nt" (.lit 0),   -- 439
      .jmp 441,   -- 440
      .assign "tab" (.var "nt"),   -- 441
      .jmp 443,   -- 442
      .jmp 846,   -- 443
      .br (.eq (.var "op") (.lit 1)) 487,   -- 444
      .br (.ne (.var "tab") (.lit 0)) 486,   -- 445
      .assign "src" (.var "tab"),   -- 446
      .choose "nt" (.lit 4),   -- 447
      .br (.ne (.var "nt") (.lit 0)) 455,   -- 448
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 449
      .br (.eq (.var "ok") (.lit 0)) 453,   -- 450
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 451
      .jmp 454,   -- 452
      .assign "nt" (.lit 0),   -- 453
      .jmp 455,   -- 454
      .br (.eq (.var "nt") (.sym "NULL" 0)) 458,   -- 455
      .jmp 479,   -- 456
      .jmp 458,   -- 457
      .assign "l" (.var "src"),   -- 458
      .assign "me" .cpu,   -- 459
      .load "self" (Ref.at "current" (.var "me")),   -- 460
      .br .tt 467,   -- 461
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 462
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 466,   -- 463
      .jmp 467,   -- 464
      .jmp 466,   -- 465
      .jmp 461,   -- 466
      .assign "i" (.lit 0),   -- 467
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 478,   -- 468
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 469
      .br (.ne (.var "f") (.sym "NULL" 0)) 474,   -- 470
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 471
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 472
      .jmp 474,   -- 473
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 128)) (.var "i"))),   -- 474
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "e"),   -- 475
      .assign "i" (.add (.var "i") (.lit 1)),   -- 476
      .jmp 468,   -- 477
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 478
      .br (.ne (.var "nt") (.lit 0)) 485,   -- 479
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 480
      .br (.ne (.var "bx") (.lit 0)) 484,   -- 481
      .assign "pt" (.var "nt"),   -- 482
      .jmp 484,   -- 483
      .jmp 485,   -- 484
      .jmp 486,   -- 485
      .jmp 846,   -- 486
      .br (.eq (.var "op") (.lit 2)) 497,   -- 487
      .br (.ne (.var "tab") (.lit 0)) 496,   -- 488
      .assign "fdt" (.var "tab"),   -- 489
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 490
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 491
      .br (.ne (.var "bx") (.lit 0)) 495,   -- 492
      .assign "pt" (.var "tab"),   -- 493
      .jmp 495,   -- 494
      .jmp 496,   -- 495
      .jmp 846,   -- 496
      .br (.eq (.var "op") (.lit 3)) 502,   -- 497
      .br (.eq (.var "tab") (.lit 0)) 501,   -- 498
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 499
      .jmp 501,   -- 500
      .jmp 846,   -- 501
      .br (.eq (.var "op") (.lit 4)) 508,   -- 502
      .br (.ne (.var "tab") (.lit 0)) 507,   -- 503
      .assign "pt" (.var "tab"),   -- 504
      .assign "tab" (.lit 0),   -- 505
      .jmp 507,   -- 506
      .jmp 846,   -- 507
      .br (.eq (.var "op") (.lit 5)) 551,   -- 508
      .br (.ne (.var "tab") (.lit 0)) 550,   -- 509
      .choose "nf" (.lit 3),   -- 510
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 511
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 512
      .br (.eq (.var "ok") (.lit 0)) 549,   -- 513
      .assign "fdt" (.var "tab"),   -- 514
      .assign "f" (.var "nf"),   -- 515
      .choose "cloexec" (.lit 2),   -- 516
      .choose "minfd" (.lit 129),   -- 517
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 518
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 544,   -- 519
      .assign "l" (.var "fdt"),   -- 520
      .assign "me" .cpu,   -- 521
      .load "self" (Ref.at "current" (.var "me")),   -- 522
      .br .tt 529,   -- 523
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 524
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 528,   -- 525
      .jmp 529,   -- 526
      .jmp 528,   -- 527
      .jmp 523,   -- 528
      .assign "i" (.var "minfd"),   -- 529
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 542,   -- 530
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 531
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 532
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 540,   -- 533
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 534
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 535
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 536
      .assign "r" (.var "i"),   -- 537
      .jmp 545,   -- 538
      .jmp 540,   -- 539
      .assign "i" (.add (.var "i") (.lit 1)),   -- 540
      .jmp 530,   -- 541
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 542
      .jmp 545,   -- 543
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 544
      .br (.lt (.var "r") (.sym "FD_MAX" 128)) 547,   -- 545
      .jmp 548,   -- 546
      .assign "pf" (.var "f"),   -- 547
      .jmp 549,   -- 548
      .jmp 550,   -- 549
      .jmp 846,   -- 550
      .br (.eq (.var "op") (.lit 6)) 575,   -- 551
      .br (.ne (.var "tab") (.lit 0)) 574,   -- 552
      .assign "fdt" (.var "tab"),   -- 553
      .choose "fd" (.lit 129),   -- 554
      .assign "f" (.sym "NULL" 0),   -- 555
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 572,   -- 556
      .assign "l" (.var "fdt"),   -- 557
      .assign "me" .cpu,   -- 558
      .load "self" (Ref.at "current" (.var "me")),   -- 559
      .br .tt 566,   -- 560
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 561
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 565,   -- 562
      .jmp 566,   -- 563
      .jmp 565,   -- 564
      .jmp 560,   -- 565
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 566
      .br (.ne (.var "f") (.sym "NULL" 0)) 570,   -- 567
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 568
      .jmp 570,   -- 569
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 570
      .jmp 572,   -- 571
      .assign "pf" (.var "f"),   -- 572
      .jmp 574,   -- 573
      .jmp 846,   -- 574
      .br (.eq (.var "op") (.lit 7)) 606,   -- 575
      .br (.ne (.var "tab") (.lit 0)) 605,   -- 576
      .assign "fdt" (.var "tab"),   -- 577
      .choose "fd" (.lit 129),   -- 578
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 579
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 604,   -- 580
      .assign "l" (.var "fdt"),   -- 581
      .assign "me" .cpu,   -- 582
      .load "self" (Ref.at "current" (.var "me")),   -- 583
      .br .tt 590,   -- 584
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 585
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 589,   -- 586
      .jmp 590,   -- 587
      .jmp 589,   -- 588
      .jmp 584,   -- 589
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 590
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.sym "NULL" 0),   -- 591
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 592
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 593
      .br (.ne (.var "f") (.sym "NULL" 0)) 603,   -- 594
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 595
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 596
      .br (.ne (.var "sn") (.var "ov")) 601,   -- 597
      .assign "ov" (.var "sn"),   -- 598
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 599
      .jmp 597,   -- 600
      .assign "r" (.lit 0),   -- 601
      .jmp 603,   -- 602
      .jmp 604,   -- 603
      .jmp 605,   -- 604
      .jmp 846,   -- 605
      .br (.eq (.var "op") (.lit 8)) 654,   -- 606
      .br (.ne (.var "tab") (.lit 0)) 653,   -- 607
      .assign "fdt" (.var "tab"),   -- 608
      .choose "oldfd" (.lit 129),   -- 609
      .choose "newfd" (.lit 129),   -- 610
      .choose "cloexec" (.lit 2),   -- 611
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 612
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 128)) (.lt (.var "newfd") (.sym "FD_MAX" 128))) 652,   -- 613
      .assign "l" (.var "fdt"),   -- 614
      .assign "me" .cpu,   -- 615
      .load "self" (Ref.at "current" (.var "me")),   -- 616
      .br .tt 623,   -- 617
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 618
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 622,   -- 619
      .jmp 623,   -- 620
      .jmp 622,   -- 621
      .jmp 617,   -- 622
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "oldfd"))),   -- 623
      .br (.eq (.var "f") (.sym "NULL" 0)) 628,   -- 624
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 625
      .jmp 652,   -- 626
      .jmp 628,   -- 627
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 628
      .br (.ne (.var "rv") (.lit 0)) 634,   -- 629
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 630
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 631
      .jmp 652,   -- 632
      .jmp 634,   -- 633
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))),   -- 634
      .br (.ne (.var "of") (.var "f")) 639,   -- 635
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 636
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "f"),   -- 637
      .jmp 640,   -- 638
      .assign "of" (.sym "NULL" 0),   -- 639
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "newfd"))) (.var "cloexec"),   -- 640
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 641
      .br (.ne (.var "of") (.sym "NULL" 0)) 650,   -- 642
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 643
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 644
      .br (.ne (.var "sn") (.var "ov")) 649,   -- 645
      .assign "ov" (.var "sn"),   -- 646
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 647
      .jmp 645,   -- 648
      .jmp 650,   -- 649
      .assign "r" (.var "newfd"),   -- 650
      .jmp 652,   -- 651
      .jmp 653,   -- 652
      .jmp 846,   -- 653
      .br (.eq (.var "op") (.lit 9)) 677,   -- 654
      .br (.ne (.var "tab") (.lit 0)) 676,   -- 655
      .assign "fdt" (.var "tab"),   -- 656
      .choose "fd" (.lit 129),   -- 657
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 658
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 675,   -- 659
      .assign "l" (.var "fdt"),   -- 660
      .assign "me" .cpu,   -- 661
      .load "self" (Ref.at "current" (.var "me")),   -- 662
      .br .tt 669,   -- 663
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 664
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 668,   -- 665
      .jmp 669,   -- 666
      .jmp 668,   -- 667
      .jmp 663,   -- 668
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 669
      .br (.ne (.var "f") (.sym "NULL" 0)) 673,   -- 670
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 671
      .jmp 673,   -- 672
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 673
      .jmp 675,   -- 674
      .jmp 676,   -- 675
      .jmp 846,   -- 676
      .br (.eq (.var "op") (.lit 10)) 702,   -- 677
      .br (.ne (.var "tab") (.lit 0)) 701,   -- 678
      .assign "fdt" (.var "tab"),   -- 679
      .choose "fd" (.lit 129),   -- 680
      .choose "on" (.lit 2),   -- 681
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 682
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 700,   -- 683
      .assign "l" (.var "fdt"),   -- 684
      .assign "me" .cpu,   -- 685
      .load "self" (Ref.at "current" (.var "me")),   -- 686
      .br .tt 693,   -- 687
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 688
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 692,   -- 689
      .jmp 693,   -- 690
      .jmp 692,   -- 691
      .jmp 687,   -- 692
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 693
      .br (.ne (.var "f") (.sym "NULL" 0)) 698,   -- 694
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 695
      .assign "r" (.lit 0),   -- 696
      .jmp 698,   -- 697
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 698
      .jmp 700,   -- 699
      .jmp 701,   -- 700
      .jmp 846,   -- 701
      .br (.eq (.var "op") (.lit 11)) 811,   -- 702
      .br (.ne (.var "tab") (.lit 0)) 810,   -- 703
      .assign "fdt" (.var "tab"),   -- 704
      .assign "rb" (.sym "FD_MAX" 128),   -- 705
      .choose "minfd" (.lit 129),   -- 706
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 707
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 732,   -- 708
      .assign "l" (.var "fdt"),   -- 709
      .assign "me" .cpu,   -- 710
      .load "self" (Ref.at "current" (.var "me")),   -- 711
      .br .tt 718,   -- 712
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 713
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 717,   -- 714
      .jmp 718,   -- 715
      .jmp 717,   -- 716
      .jmp 712,   -- 717
      .assign "i" (.var "minfd"),   -- 718
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 730,   -- 719
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 720
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 721
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 728,   -- 722
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 723
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 724
      .assign "r" (.var "i"),   -- 725
      .jmp 733,   -- 726
      .jmp 728,   -- 727
      .assign "i" (.add (.var "i") (.lit 1)),   -- 728
      .jmp 719,   -- 729
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 730
      .jmp 733,   -- 731
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 732
      .assign "ra" (.var "r"),   -- 733
      .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 809,   -- 734
      .choose "two" (.lit 2),   -- 735
      .br (.ne (.var "two") (.lit 0)) 766,   -- 736
      .choose "minfd" (.lit 129),   -- 737
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 738
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 763,   -- 739
      .assign "l" (.var "fdt"),   -- 740
      .assign "me" .cpu,   -- 741
      .load "self" (Ref.at "current" (.var "me")),   -- 742
      .br .tt 749,   -- 743
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 744
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 748,   -- 745
      .jmp 749,   -- 746
      .jmp 748,   -- 747
      .jmp 743,   -- 748
      .assign "i" (.var "minfd"),   -- 749
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 761,   -- 750
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 751
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 752
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 759,   -- 753
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 754
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 755
      .assign "r" (.var "i"),   -- 756
      .jmp 764,   -- 757
      .jmp 759,   -- 758
      .assign "i" (.add (.var "i") (.lit 1)),   -- 759
      .jmp 750,   -- 760
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 761
      .jmp 764,   -- 762
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 763
      .assign "rb" (.var "r"),   -- 764
      .jmp 766,   -- 765
      .br (.lt (.var "ra") (.sym "FD_MAX" 128)) 808,   -- 766
      .assign "fd" (.var "ra"),   -- 767
      .assign "f" (.sym "NULL" 0),   -- 768
      .choose "go" (.lit 2),   -- 769
      .br (.ne (.var "go") (.lit 0)) 778,   -- 770
      .choose "nf" (.lit 3),   -- 771
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 772
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 773
      .br (.eq (.var "ok") (.lit 0)) 777,   -- 774
      .assign "f" (.var "nf"),   -- 775
      .jmp 777,   -- 776
      .jmp 778,   -- 777
      .br (.ne (.var "f") (.sym "NULL" 0)) 794,   -- 778
      .choose "cloexec" (.lit 2),   -- 779
      .assign "l" (.var "fdt"),   -- 780
      .assign "me" .cpu,   -- 781
      .load "self" (Ref.at "current" (.var "me")),   -- 782
      .br .tt 789,   -- 783
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 784
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 788,   -- 785
      .jmp 789,   -- 786
      .jmp 788,   -- 787
      .jmp 783,   -- 788
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 789
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 790
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 791
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 792
      .jmp 805,   -- 793
      .assign "l" (.var "fdt"),   -- 794
      .assign "me" .cpu,   -- 795
      .load "self" (Ref.at "current" (.var "me")),   -- 796
      .br .tt 803,   -- 797
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 798
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 802,   -- 799
      .jmp 803,   -- 800
      .jmp 802,   -- 801
      .jmp 797,   -- 802
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 803
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 804
      .assign "ra" (.var "rb"),   -- 805
      .assign "rb" (.sym "FD_MAX" 128),   -- 806
      .jmp 766,   -- 807
      .jmp 809,   -- 808
      .jmp 810,   -- 809
      .jmp 846,   -- 810
      .br (.ne (.var "tab") (.lit 0)) 846,   -- 811
      .assign "fdt" (.var "tab"),   -- 812
      .assign "i" (.lit 0),   -- 813
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 845,   -- 814
      .assign "l" (.var "fdt"),   -- 815
      .assign "me" .cpu,   -- 816
      .load "self" (Ref.at "current" (.var "me")),   -- 817
      .br .tt 824,   -- 818
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 819
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 823,   -- 820
      .jmp 824,   -- 821
      .jmp 823,   -- 822
      .jmp 818,   -- 823
      .assign "f" (.sym "NULL" 0),   -- 824
      .br (.and (.lt (.var "i") (.sym "FD_MAX" 128)) (.eq (.var "f") (.sym "NULL" 0))) 835,   -- 825
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 826
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 827
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 833,   -- 828
      .assign "f" (.var "s"),   -- 829
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 830
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 831
      .jmp 833,   -- 832
      .assign "i" (.add (.var "i") (.lit 1)),   -- 833
      .jmp 825,   -- 834
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 835
      .br (.ne (.var "f") (.sym "NULL" 0)) 844,   -- 836
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 837
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 838
      .br (.ne (.var "sn") (.var "ov")) 843,   -- 839
      .assign "ov" (.var "sn"),   -- 840
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 841
      .jmp 839,   -- 842
      .jmp 844,   -- 843
      .jmp 814,   -- 844
      .jmp 846,   -- 845
      .br (.ne (.var "pt") (.lit 0)) 875,   -- 846
      .assign "fdt" (.var "pt"),   -- 847
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 848
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 849
      .br (.ne (.var "sn") (.var "ov")) 854,   -- 850
      .assign "ov" (.var "sn"),   -- 851
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 852
      .jmp 850,   -- 853
      .br (.ne (.var "ov") (.lit 1)) 857,   -- 854
      .jmp 873,   -- 855
      .jmp 857,   -- 856
      .assign "i" (.lit 0),   -- 857
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 872,   -- 858
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 859
      .br (.ne (.var "f") (.sym "NULL" 0)) 869,   -- 860
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.sym "NULL" 0),   -- 861
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 862
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 863
      .br (.ne (.var "sn") (.var "ov")) 868,   -- 864
      .assign "ov" (.var "sn"),   -- 865
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 866
      .jmp 864,   -- 867
      .jmp 869,   -- 868
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 0),   -- 869
      .assign "i" (.add (.var "i") (.lit 1)),   -- 870
      .jmp 858,   -- 871
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 872
      .assign "pt" (.lit 0),   -- 873
      .jmp 875,   -- 874
      .br (.ne (.var "pf") (.lit 0)) 885,   -- 875
      .assign "f" (.var "pf"),   -- 876
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 877
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 878
      .br (.ne (.var "sn") (.var "ov")) 883,   -- 879
      .assign "ov" (.var "sn"),   -- 880
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 881
      .jmp 879,   -- 882
      .assign "pf" (.lit 0),   -- 883
      .jmp 885,   -- 884
      .choose "op" (.lit 16),   -- 885
      .br (.eq (.var "op") (.lit 13)) 1089,   -- 886
      .choose "fd" (.lit 129),   -- 887
      .choose "cloexec" (.lit 2),   -- 888
      .choose "minfd" (.lit 129),   -- 889
      .choose "on" (.lit 2),   -- 890
      .choose "kind" (.lit 2),   -- 891
      .br (.eq (.var "kind") (.lit 0)) 958,   -- 892
      .assign "cmd" (.lit 0),   -- 893
      .assign "fdt" (.var "tab"),   -- 894
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 898,   -- 895
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 896
      .jmp 957,   -- 897
      .assign "f" (.sym "NULL" 0),   -- 898
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 915,   -- 899
      .assign "l" (.var "fdt"),   -- 900
      .assign "me" .cpu,   -- 901
      .load "self" (Ref.at "current" (.var "me")),   -- 902
      .br .tt 909,   -- 903
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 904
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 908,   -- 905
      .jmp 909,   -- 906
      .jmp 908,   -- 907
      .jmp 903,   -- 908
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 909
      .br (.ne (.var "f") (.sym "NULL" 0)) 913,   -- 910
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 911
      .jmp 913,   -- 912
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 913
      .jmp 915,   -- 914
      .assign "hf" (.var "f"),   -- 915
      .br (.eq (.var "hf") (.sym "NULL" 0)) 919,   -- 916
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 917
      .jmp 957,   -- 918
      .assign "rf" (.lit 0),   -- 919
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 920
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 946,   -- 921
      .assign "l" (.var "fdt"),   -- 922
      .assign "me" .cpu,   -- 923
      .load "self" (Ref.at "current" (.var "me")),   -- 924
      .br .tt 931,   -- 925
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 926
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 930,   -- 927
      .jmp 931,   -- 928
      .jmp 930,   -- 929
      .jmp 925,   -- 930
      .assign "i" (.var "minfd"),   -- 931
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 944,   -- 932
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 933
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 934
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 942,   -- 935
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 936
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 937
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 938
      .assign "r" (.var "i"),   -- 939
      .jmp 947,   -- 940
      .jmp 942,   -- 941
      .assign "i" (.add (.var "i") (.lit 1)),   -- 942
      .jmp 932,   -- 943
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 944
      .jmp 947,   -- 945
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 946
      .assign "cr" (.var "r"),   -- 947
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 957,   -- 948
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 949
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 950
      .br (.ne (.var "sn") (.var "ov")) 955,   -- 951
      .assign "ov" (.var "sn"),   -- 952
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 953
      .jmp 951,   -- 954
      .assign "g_" (.lit 0),   -- 955
      .jmp 957,   -- 956
      .jmp 1088,   -- 957
      .choose "cmd" (.lit 1031),   -- 958
      .assign "fdt" (.var "tab"),   -- 959
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 963,   -- 960
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 961
      .jmp 1088,   -- 962
      .assign "f" (.sym "NULL" 0),   -- 963
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 980,   -- 964
      .assign "l" (.var "fdt"),   -- 965
      .assign "me" .cpu,   -- 966
      .load "self" (Ref.at "current" (.var "me")),   -- 967
      .br .tt 974,   -- 968
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 969
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 973,   -- 970
      .jmp 974,   -- 971
      .jmp 973,   -- 972
      .jmp 968,   -- 973
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 974
      .br (.ne (.var "f") (.sym "NULL" 0)) 978,   -- 975
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 976
      .jmp 978,   -- 977
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 978
      .jmp 980,   -- 979
      .assign "hf" (.var "f"),   -- 980
      .br (.eq (.var "hf") (.sym "NULL" 0)) 984,   -- 981
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 982
      .jmp 1088,   -- 983
      .choose "rf" (.lit 2),   -- 984
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 994,   -- 985
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 986
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 987
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 988
      .br (.ne (.var "sn") (.var "ov")) 993,   -- 989
      .assign "ov" (.var "sn"),   -- 990
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 991
      .jmp 989,   -- 992
      .jmp 1088,   -- 993
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 1032,   -- 994
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 995
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1021,   -- 996
      .assign "l" (.var "fdt"),   -- 997
      .assign "me" .cpu,   -- 998
      .load "self" (Ref.at "current" (.var "me")),   -- 999
      .br .tt 1006,   -- 1000
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1001
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1005,   -- 1002
      .jmp 1006,   -- 1003
      .jmp 1005,   -- 1004
      .jmp 1000,   -- 1005
      .assign "i" (.var "minfd"),   -- 1006
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1019,   -- 1007
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1008
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1009
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1017,   -- 1010
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "f"),   -- 1011
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.var "cloexec"),   -- 1012
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1013
      .assign "r" (.var "i"),   -- 1014
      .jmp 1022,   -- 1015
      .jmp 1017,   -- 1016
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1017
      .jmp 1007,   -- 1018
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1019
      .jmp 1022,   -- 1020
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1021
      .assign "cr" (.var "r"),   -- 1022
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1031,   -- 1023
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1024
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1025
      .br (.ne (.var "sn") (.var "ov")) 1030,   -- 1026
      .assign "ov" (.var "sn"),   -- 1027
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1028
      .jmp 1026,   -- 1029
      .jmp 1031,   -- 1030
      .jmp 1088,   -- 1031
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 1052,   -- 1032
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1033
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 1050,   -- 1034
      .assign "l" (.var "fdt"),   -- 1035
      .assign "me" .cpu,   -- 1036
      .load "self" (Ref.at "current" (.var "me")),   -- 1037
      .br .tt 1044,   -- 1038
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1039
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1043,   -- 1040
      .jmp 1044,   -- 1041
      .jmp 1043,   -- 1042
      .jmp 1038,   -- 1043
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 1044
      .br (.ne (.var "f") (.sym "NULL" 0)) 1048,   -- 1045
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 1046
      .jmp 1048,   -- 1047
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1048
      .jmp 1050,   -- 1049
      .assign "cr" (.var "r"),   -- 1050
      .jmp 1082,   -- 1051
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 1073,   -- 1052
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1053
      .br (.lt (.var "fd") (.sym "FD_MAX" 128)) 1071,   -- 1054
      .assign "l" (.var "fdt"),   -- 1055
      .assign "me" .cpu,   -- 1056
      .load "self" (Ref.at "current" (.var "me")),   -- 1057
      .br .tt 1064,   -- 1058
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1059
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1063,   -- 1060
      .jmp 1064,   -- 1061
      .jmp 1063,   -- 1062
      .jmp 1058,   -- 1063
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))),   -- 1064
      .br (.ne (.var "f") (.sym "NULL" 0)) 1069,   -- 1065
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "on"),   -- 1066
      .assign "r" (.lit 0),   -- 1067
      .jmp 1069,   -- 1068
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1069
      .jmp 1071,   -- 1070
      .assign "cr" (.var "r"),   -- 1071
      .jmp 1082,   -- 1072
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 1076,   -- 1073
      .load "cr" (Ref.at "aflags" (.var "hf")),   -- 1074
      .jmp 1082,   -- 1075
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 1081,   -- 1076
      .assign "sets" (.add (.var "sets") (.lit 1)),   -- 1077
      .assign "setf" (.var "hf"),   -- 1078
      .assign "cr" (.lit 0),   -- 1079
      .jmp 1082,   -- 1080
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1081
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1082
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1083
      .br (.ne (.var "sn") (.var "ov")) 1088,   -- 1084
      .assign "ov" (.var "sn"),   -- 1085
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1086
      .jmp 1084,   -- 1087
      .jmp 1310,   -- 1088
      .br (.eq (.var "op") (.lit 14)) 1310,   -- 1089
      .assign "fdt" (.var "tab"),   -- 1090
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1094,   -- 1091
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 1092
      .jmp 1225,   -- 1093
      .choose "fl" (.lit 2),   -- 1094
      .br (.eq (.var "fl") (.lit 0)) 1098,   -- 1095
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1096
      .jmp 1225,   -- 1097
      .choose "nf" (.lit 3),   -- 1098
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1099
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1100
      .br (.eq (.var "ok") (.lit 0)) 1118,   -- 1101
      .assign "fa" (.var "nf"),   -- 1102
      .choose "nf" (.lit 3),   -- 1103
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1104
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1105
      .br (.eq (.var "ok") (.lit 0)) 1110,   -- 1106
      .assign "fb" (.var "nf"),   -- 1107
      .assign "pr" (.lit 0),   -- 1108
      .jmp 1117,   -- 1109
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1110
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1111
      .br (.ne (.var "sn") (.var "ov")) 1116,   -- 1112
      .assign "ov" (.var "sn"),   -- 1113
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1114
      .jmp 1112,   -- 1115
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1116
      .jmp 1119,   -- 1117
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1118
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1225,   -- 1119
      .assign "minfd" (.lit 0),   -- 1120
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1121
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1146,   -- 1122
      .assign "l" (.var "fdt"),   -- 1123
      .assign "me" .cpu,   -- 1124
      .load "self" (Ref.at "current" (.var "me")),   -- 1125
      .br .tt 1132,   -- 1126
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1127
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1131,   -- 1128
      .jmp 1132,   -- 1129
      .jmp 1131,   -- 1130
      .jmp 1126,   -- 1131
      .assign "i" (.var "minfd"),   -- 1132
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1144,   -- 1133
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1134
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1135
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1142,   -- 1136
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 1137
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1138
      .assign "r" (.var "i"),   -- 1139
      .jmp 1147,   -- 1140
      .jmp 1142,   -- 1141
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1142
      .jmp 1133,   -- 1143
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1144
      .jmp 1147,   -- 1145
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1146
      .assign "ra" (.var "r"),   -- 1147
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 1211,   -- 1148
      .assign "minfd" (.lit 0),   -- 1149
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1150
      .br (.lt (.var "minfd") (.sym "FD_MAX" 128)) 1175,   -- 1151
      .assign "l" (.var "fdt"),   -- 1152
      .assign "me" .cpu,   -- 1153
      .load "self" (Ref.at "current" (.var "me")),   -- 1154
      .br .tt 1161,   -- 1155
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1156
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1160,   -- 1157
      .jmp 1161,   -- 1158
      .jmp 1160,   -- 1159
      .jmp 1155,   -- 1160
      .assign "i" (.var "minfd"),   -- 1161
      .br (.lt (.var "i") (.sym "FD_MAX" 128)) 1173,   -- 1162
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1163
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))),   -- 1164
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1171,   -- 1165
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "i"))) (.lit 1),   -- 1166
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1167
      .assign "r" (.var "i"),   -- 1168
      .jmp 1176,   -- 1169
      .jmp 1171,   -- 1170
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1171
      .jmp 1162,   -- 1172
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1173
      .jmp 1176,   -- 1174
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1175
      .assign "rb" (.var "r"),   -- 1176
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 1185,   -- 1177
      .assign "kT" (.var "fdt"),   -- 1178
      .assign "kA" (.var "ra"),   -- 1179
      .assign "kB" (.var "rb"),   -- 1180
      .assign "kRd" (.var "fa"),   -- 1181
      .assign "kWr" (.var "fb"),   -- 1182
      .assign "pr" (.lit 0),   -- 1183
      .jmp 1210,   -- 1184
      .assign "fd" (.var "ra"),   -- 1185
      .assign "l" (.var "fdt"),   -- 1186
      .assign "me" .cpu,   -- 1187
      .load "self" (Ref.at "current" (.var "me")),   -- 1188
      .br .tt 1195,   -- 1189
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1190
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1194,   -- 1191
      .jmp 1195,   -- 1192
      .jmp 1194,   -- 1193
      .jmp 1189,   -- 1194
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1195
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1196
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1197
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1198
      .br (.ne (.var "sn") (.var "ov")) 1203,   -- 1199
      .assign "ov" (.var "sn"),   -- 1200
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1201
      .jmp 1199,   -- 1202
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1203
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1204
      .br (.ne (.var "sn") (.var "ov")) 1209,   -- 1205
      .assign "ov" (.var "sn"),   -- 1206
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1207
      .jmp 1205,   -- 1208
      .assign "pr" (.var "rb"),   -- 1209
      .jmp 1224,   -- 1210
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1211
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1212
      .br (.ne (.var "sn") (.var "ov")) 1217,   -- 1213
      .assign "ov" (.var "sn"),   -- 1214
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1215
      .jmp 1213,   -- 1216
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1217
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1218
      .br (.ne (.var "sn") (.var "ov")) 1223,   -- 1219
      .assign "ov" (.var "sn"),   -- 1220
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1221
      .jmp 1219,   -- 1222
      .assign "pr" (.var "ra"),   -- 1223
      .jmp 1225,   -- 1224
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1309,   -- 1225
      .choose "go" (.lit 2),   -- 1226
      .br (.ne (.var "go") (.lit 0)) 1271,   -- 1227
      .assign "fdt" (.var "kT"),   -- 1228
      .assign "ra" (.var "kA"),   -- 1229
      .assign "rb" (.var "kB"),   -- 1230
      .assign "fa" (.var "kRd"),   -- 1231
      .assign "fb" (.var "kWr"),   -- 1232
      .assign "fd" (.var "ra"),   -- 1233
      .assign "l" (.var "fdt"),   -- 1234
      .assign "me" .cpu,   -- 1235
      .load "self" (Ref.at "current" (.var "me")),   -- 1236
      .br .tt 1243,   -- 1237
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1238
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1242,   -- 1239
      .jmp 1243,   -- 1240
      .jmp 1242,   -- 1241
      .jmp 1237,   -- 1242
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1243
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1244
      .assign "fd" (.var "rb"),   -- 1245
      .assign "l" (.var "fdt"),   -- 1246
      .assign "me" .cpu,   -- 1247
      .load "self" (Ref.at "current" (.var "me")),   -- 1248
      .br .tt 1255,   -- 1249
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1250
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1254,   -- 1251
      .jmp 1255,   -- 1252
      .jmp 1254,   -- 1253
      .jmp 1249,   -- 1254
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1255
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1256
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1257
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1258
      .br (.ne (.var "sn") (.var "ov")) 1263,   -- 1259
      .assign "ov" (.var "sn"),   -- 1260
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1261
      .jmp 1259,   -- 1262
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1263
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1264
      .br (.ne (.var "sn") (.var "ov")) 1269,   -- 1265
      .assign "ov" (.var "sn"),   -- 1266
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1267
      .jmp 1265,   -- 1268
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1269
      .jmp 1308,   -- 1270
      .assign "fdt" (.var "kT"),   -- 1271
      .assign "ra" (.var "kA"),   -- 1272
      .assign "rb" (.var "kB"),   -- 1273
      .assign "fa" (.var "kRd"),   -- 1274
      .assign "fb" (.var "kWr"),   -- 1275
      .assign "fd" (.var "ra"),   -- 1276
      .assign "f" (.var "fa"),   -- 1277
      .choose "cloexec" (.lit 2),   -- 1278
      .assign "l" (.var "fdt"),   -- 1279
      .assign "me" .cpu,   -- 1280
      .load "self" (Ref.at "current" (.var "me")),   -- 1281
      .br .tt 1288,   -- 1282
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1283
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1287,   -- 1284
      .jmp 1288,   -- 1285
      .jmp 1287,   -- 1286
      .jmp 1282,   -- 1287
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1288
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 1289
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 1290
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1291
      .assign "fd" (.var "rb"),   -- 1292
      .assign "f" (.var "fb"),   -- 1293
      .choose "cloexec" (.lit 2),   -- 1294
      .assign "l" (.var "fdt"),   -- 1295
      .assign "me" .cpu,   -- 1296
      .load "self" (Ref.at "current" (.var "me")),   -- 1297
      .br .tt 1304,   -- 1298
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1299
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1303,   -- 1300
      .jmp 1304,   -- 1301
      .jmp 1303,   -- 1302
      .jmp 1298,   -- 1303
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.lit 0),   -- 1304
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "f"),   -- 1305
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 128)) (.var "fd"))) (.var "cloexec"),   -- 1306
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1307
      .jmp 1309,   -- 1308
      .jmp 1310,   -- 1309
      .jmp 2   -- 1310
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = 1311 := by decide +kernel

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
   126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144,
   145, 146, 3, 3, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 3, 3, 181, 182, 183, 184, 185,
   186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204,
   205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
   224, 225, 225, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
   23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
   47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
   71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
   95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
   115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
   134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171,
   172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190,
   191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209,
   210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228,
   229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247,
   248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266,
   267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285,
   286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304,
   305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323,
   324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342,
   343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361,
   362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380,
   381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399,
   400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418,
   419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437,
   438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456,
   457, 458, 459, 460, 461, 462, 463, 464, 464, 464, 465, 466, 467, 467, 468, 469, 470, 471, 472,
   473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 487, 488, 498, 499,
   500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518,
   519, 520, 521, 522, 523, 524, 525, 525, 526, 527, 528, 529, 530, 531, 532, 533, 583, 464, 465,
   466, 467, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483,
   484, 485, 486, 487, 487, 488, 489, 490, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500,
   501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519,
   520, 521, 522, 523, 524, 525, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537,
   538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 552, 553, 554, 555,
   556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 572, 573,
   574, 574, 575, 576, 576, 576, 576, 577, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587,
   588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606,
   607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625,
   626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644,
   645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663,
   664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682,
   683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701,
   702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720,
   721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 739,
   740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758,
   759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777,
   778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796,
   797, 798, 799, 800, 801, 802, 803, 804, 805]

#guard phiT == phiAll

/-- The map: fd.lean's words and locals kept (files/fd_inv.lean's
`rmap` names them), the joined program's own dropped: a call's
results and answers, the test's choices. -/
def m : RMap :=
  { keepW := Fd.rmap.keepW, keepL := Fd.rmap.keepL, φ := fun p => phiT.getD p 806 }

/-- Where fd.lean's round begins. -/
def roundAt : Nat := 430

/-- The six calls' arm: where fd.lean's sixth operation is chosen
(the ghost), its test for a table, and each call's test for a file
after its get. -/
def glueOp6 : Nat := 7
def glueTab6 : Nat := 8
def glueNull : List Nat := [31, 84, 137, 190, 243, 277, 365]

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
def glueCmd0 : Nat := 893
def gluePa : Nat := 919
def glueBrJ : Nat := 948
def glueBr : Nat := 1023
def glueBrs : List Nat := [glueBrJ, glueBr]
/-- In each of the six calls, after its put: where fd.lean's round
makes its second choice (the second of the three ghosts). -/
def glueXo : List Nat := [62, 115, 168, 221, 256, 294, 376]

/-- sys_dup2's places (grain c17). At the first call on the table,
the ghost where fd.lean's program chooses its sixth operation (the
lookup, when the descriptors are equal) or its eighth (fd_dup2); the
assignments that hand over the descriptors the call compared, where
that operation chooses them; the round's end after fd_dup2. The test
for a file after the lookup and the second choice after the put are
the six calls' (`glueNull`, `glueXo`). -/
def glueW6 : List Nat := [344]
def glueW8 : List Nat := [380]
def glueCh : List Nat := [346, 382, 383]
def glueT225 : List Nat := [426]

/-- Inside the arms of the calls that first take the table in the
middle of their text, past the arm's test for one. -/
def inTab (p : Nat) : Bool := 339 ≤ p && p ≤ 427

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
  ⟨1031, by decide +kernel⟩

theorem glueBrJ_ok :
    ∃ q, progL[glueBrJ]? = some (.br isErrCr q) ∧ m.φ glueBrJ = 525 ∧ m.φ (glueBrJ + 1) = 526 ∧
      m.φ q = 583 :=
  ⟨957, by decide +kernel⟩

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
theorem all_chunk13 : (List.range' 1300 11).all allAt = true := by decide +kernel

theorem all_at (p : Nat) (hp : p < 1311) : allAt p = true := by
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
  exact List.all_eq_true.1 all_chunk13 p (hmem 1300 11 (by omega) (by omega))

theorem cls_all (p : Nat) (hp : p < 1311) : cls p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem rec_at (p : Nat) (hp : p < 1311) : recG glueNull "pf" "f" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem nz_at (p : Nat) (hp : p < 1311) : nzAt p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem cr_at (p : Nat) (hp : p < 1311) : recG glueBrs "cr" "r" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem cmd_at (p : Nat) (hp : p < 1311) : cmdAt p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.2

theorem tab_at (p : Nat) (hp : p < 1311) : regOK progL inTab ["tab"] eTab p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.2

theorem xo_at (p : Nat) (hp : p < 1311) : regOK progL (fun _ => true) ["xo", "xn"] eCh p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.2

end Files.CallsFd
