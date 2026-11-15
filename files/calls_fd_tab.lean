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

* a stutter (model/Refine.lean's `stutterOK`): it writes no word and no
  local fd.lean's program has, and stays at the same place of that
  program. The calls' own instructions between the get and the put are
  these: the O_PATH test, the check, the position lock, the use, the
  results. So that those bodies touch nothing the table's invariant
  reads is checked here, of each instruction;
* a match (`matchOK`): it is the instruction fd.lean's program has at
  the mapped place, with its successors mapped to that instruction's.
  The lookup, the put's decrement, fd.lean's close, and the whole of
  fd.lean's round are these; and so are sys_pipe2's three whole, and
  sys_dup's and sys_fcntl's but for four instructions: the table's
  calls, the making of the two files, the record's keeping and its
  reading back, every test and every put;
* one of forty-two named places, argued in files/calls_fd_sim.lean.
  Where fd.lean's program takes steps the call's text does not have: the
  choice of its operation (`glueOp6`, `glueOp7`), the test for a table
  (`glueTab6`, `glueTab7`), each of the six calls' test for a file
  (`glueNull`), the end of its round after sys_close (`glueTail`), its
  round's second choice after each of the six calls' puts (`glueXo`),
  and in sys_dup, which fd.lean's operation takes as sys_fcntl's F_DUPFD
  arm, the two choices that text does not make (`glueCmd0`, `gluePa`).
  Where the two programs test different locals that are equal: the
  install's result in sys_dup and sys_fcntl (`glueBrJ`, `glueBr`). Where
  the call's text takes a step that changes nothing: sys_close's own
  assignment of the table (`glueSame`) and its test of it (`glueBrF`),
  with the branch that test never takes (`glueDead`). In sys_dup2 and
  sys_dup3 (grain c17), where fd.lean's program chooses its operation
  and passes its test for a table at the first call on the table
  (`glueW6`, `glueW8`), chooses the descriptors the call hands over
  (`glueCh`), and ends its round after fd_dup2 (`glueT225`); sys_dup2's
  lookup's test for a file and its put's second choice are the six
  calls' (`glueNull`, `glueXo`). In sys_openat, where fd.lean's program
  chooses its fifth operation at the open (`glueW5`), tests its exchange
  where the text tests the open's answer (`glueGO`), tests the install's
  answer against FD_MAX where the text tests it for an error (`glueGI`),
  and walks to its round's drop after the put's record of the file
  (`glueGN`); its put's second choice is the six calls'.

The check of the table's checks also reads two facts of regions of the
text (`regOK`): inside sys_dup2's and sys_dup3's arms the CPU has a
table (entered only by the arm's test for one, which nothing inside
writes), and the descriptors the test hands over are below their
choices' bound (only those choices assign them); in sys_openat, from
the open's answer to the text's test of it, the answer is a function
of the making's exchange (one assignment, `enfI`). And three of
fd.lean's own text (`absAt`), read with its invariant where the
regions are entered: the install's answer where its ways out meet in
the fifth operation, the file from that operation's `f = nf` on, and
the file to drop through the round's drop.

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
      .br .tt 1477,   -- 2
      .choose "again" (.lit 2),   -- 3
      .br (.ne (.var "again") (.lit 0)) 596,   -- 4
      .choose "kind" (.lit 5),   -- 5
      .br (.eq (.var "kind") (.lit 0)) 298,   -- 6
      .assign "op" (.lit 6),   -- 7
      .br (.ne (.var "tab") (.lit 0)) 297,   -- 8
      .assign "fdt" (.var "tab"),   -- 9
      .choose "fd" (.lit 1025),   -- 10
      .choose "which" (.lit 6),   -- 11
      .br (.eq (.var "which") (.lit 0)) 65,   -- 12
      .assign "f" (.sym "NULL" 0),   -- 13
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 30,   -- 14
      .assign "l" (.var "fdt"),   -- 15
      .assign "me" .cpu,   -- 16
      .load "self" (Ref.at "current" (.var "me")),   -- 17
      .br .tt 24,   -- 18
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 19
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 23,   -- 20
      .jmp 24,   -- 21
      .jmp 23,   -- 22
      .jmp 18,   -- 23
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 24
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
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 83,   -- 67
      .assign "l" (.var "fdt"),   -- 68
      .assign "me" .cpu,   -- 69
      .load "self" (Ref.at "current" (.var "me")),   -- 70
      .br .tt 77,   -- 71
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 72
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 76,   -- 73
      .jmp 77,   -- 74
      .jmp 76,   -- 75
      .jmp 71,   -- 76
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 77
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
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 136,   -- 120
      .assign "l" (.var "fdt"),   -- 121
      .assign "me" .cpu,   -- 122
      .load "self" (Ref.at "current" (.var "me")),   -- 123
      .br .tt 130,   -- 124
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 125
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 129,   -- 126
      .jmp 130,   -- 127
      .jmp 129,   -- 128
      .jmp 124,   -- 129
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 130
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
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 189,   -- 173
      .assign "l" (.var "fdt"),   -- 174
      .assign "me" .cpu,   -- 175
      .load "self" (Ref.at "current" (.var "me")),   -- 176
      .br .tt 183,   -- 177
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 178
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 182,   -- 179
      .jmp 183,   -- 180
      .jmp 182,   -- 181
      .jmp 177,   -- 182
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 183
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
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 242,   -- 226
      .assign "l" (.var "fdt"),   -- 227
      .assign "me" .cpu,   -- 228
      .load "self" (Ref.at "current" (.var "me")),   -- 229
      .br .tt 236,   -- 230
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 231
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 235,   -- 232
      .jmp 236,   -- 233
      .jmp 235,   -- 234
      .jmp 230,   -- 235
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 236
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
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 276,   -- 260
      .assign "l" (.var "fdt"),   -- 261
      .assign "me" .cpu,   -- 262
      .load "self" (Ref.at "current" (.var "me")),   -- 263
      .br .tt 270,   -- 264
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 265
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 269,   -- 266
      .jmp 270,   -- 267
      .jmp 269,   -- 268
      .jmp 264,   -- 269
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 270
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
      .jmp 594,   -- 297
      .br (.eq (.var "kind") (.lit 1)) 336,   -- 298
      .assign "op" (.lit 7),   -- 299
      .br (.ne (.var "tab") (.lit 0)) 335,   -- 300
      .assign "fdt" (.var "tab"),   -- 301
      .choose "fd" (.lit 1025),   -- 302
      .assign "fdt" (.var "tab"),   -- 303
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 307,   -- 304
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 305
      .jmp 334,   -- 306
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 307
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 332,   -- 308
      .assign "l" (.var "fdt"),   -- 309
      .assign "me" .cpu,   -- 310
      .load "self" (Ref.at "current" (.var "me")),   -- 311
      .br .tt 318,   -- 312
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 313
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 317,   -- 314
      .jmp 318,   -- 315
      .jmp 317,   -- 316
      .jmp 312,   -- 317
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 318
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 319
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 320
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
      .jmp 594,   -- 335
      .br (.eq (.var "kind") (.lit 2)) 430,   -- 336
      .choose "xo" (.lit 1025),   -- 337
      .choose "xn" (.lit 1025),   -- 338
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
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 365,   -- 349
      .assign "l" (.var "fdt"),   -- 350
      .assign "me" .cpu,   -- 351
      .load "self" (Ref.at "current" (.var "me")),   -- 352
      .br .tt 359,   -- 353
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 354
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 358,   -- 355
      .jmp 359,   -- 356
      .jmp 358,   -- 357
      .jmp 353,   -- 358
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 359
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
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 426,   -- 387
      .assign "l" (.var "fdt"),   -- 388
      .assign "me" .cpu,   -- 389
      .load "self" (Ref.at "current" (.var "me")),   -- 390
      .br .tt 397,   -- 391
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 392
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 396,   -- 393
      .jmp 397,   -- 394
      .jmp 396,   -- 395
      .jmp 391,   -- 396
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 397
      .br (.eq (.var "f") (.sym "NULL" 0)) 402,   -- 398
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 399
      .jmp 426,   -- 400
      .jmp 402,   -- 401
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 402
      .br (.ne (.var "rv") (.lit 0)) 408,   -- 403
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 404
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 405
      .jmp 426,   -- 406
      .jmp 408,   -- 407
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 408
      .br (.ne (.var "of") (.var "f")) 413,   -- 409
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 410
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 411
      .jmp 414,   -- 412
      .assign "of" (.sym "NULL" 0),   -- 413
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 414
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
      .jmp 594,   -- 429
      .br (.eq (.var "kind") (.lit 3)) 494,   -- 430
      .choose "xo" (.lit 1025),   -- 431
      .choose "xn" (.lit 1025),   -- 432
      .choose "flags" (.lit 524289),   -- 433
      .br (.ne (.var "tab") (.lit 0)) 493,   -- 434
      .assign "dt" (.var "tab"),   -- 435
      .br (.eq (.var "dt") (.sym "NULL" 0)) 439,   -- 436
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 437
      .jmp 492,   -- 438
      .br (.eq (.var "xo") (.var "xn")) 442,   -- 439
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 440
      .jmp 492,   -- 441
      .br (.and (.ne (.var "flags") (.lit 0)) (.ne (.var "flags") (.sym "O_CLOEXEC" 524288))) 445,   -- 442
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 443
      .jmp 492,   -- 444
      .assign "op" (.lit 8),   -- 445
      .assign "fdt" (.var "tab"),   -- 446
      .assign "oldfd" (.var "xo"),   -- 447
      .assign "newfd" (.var "xn"),   -- 448
      .choose "cloexec" (.lit 2),   -- 449
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 450
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 490,   -- 451
      .assign "l" (.var "fdt"),   -- 452
      .assign "me" .cpu,   -- 453
      .load "self" (Ref.at "current" (.var "me")),   -- 454
      .br .tt 461,   -- 455
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 456
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 460,   -- 457
      .jmp 461,   -- 458
      .jmp 460,   -- 459
      .jmp 455,   -- 460
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 461
      .br (.eq (.var "f") (.sym "NULL" 0)) 466,   -- 462
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 463
      .jmp 490,   -- 464
      .jmp 466,   -- 465
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 466
      .br (.ne (.var "rv") (.lit 0)) 472,   -- 467
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 468
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 469
      .jmp 490,   -- 470
      .jmp 472,   -- 471
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 472
      .br (.ne (.var "of") (.var "f")) 477,   -- 473
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 474
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 475
      .jmp 478,   -- 476
      .assign "of" (.sym "NULL" 0),   -- 477
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 478
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 479
      .br (.ne (.var "of") (.sym "NULL" 0)) 488,   -- 480
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 481
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 482
      .br (.ne (.var "sn") (.var "ov")) 487,   -- 483
      .assign "ov" (.var "sn"),   -- 484
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 485
      .jmp 483,   -- 486
      .jmp 488,   -- 487
      .assign "r" (.var "newfd"),   -- 488
      .jmp 490,   -- 489
      .assign "cr" (.var "r"),   -- 490
      .assign "g_" (.lit 0),   -- 491
      .jmp 493,   -- 492
      .jmp 594,   -- 493
      .br (.ne (.var "tab") (.lit 0)) 594,   -- 494
      .prim "(void)mode",   -- 495
      .assign "ot" (.var "tab"),   -- 496
      .br (.eq (.var "ot") (.sym "NULL" 0)) 500,   -- 497
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 498
      .jmp 593,   -- 499
      .choose "v" (.lit 2),   -- 500
      .choose "cr" (.lit 18446744073709551616),   -- 501
      .br (.ne (.var "v") (.sym "NULL" 0)) 587,   -- 502
      .choose "cok" (.lit 2),   -- 503
      .br (.ne (.var "cok") (.lit 0)) 509,   -- 504
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 505
      .assign "vputv" (.var "v"),   -- 506
      .assign "cr" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 507
      .jmp 586,   -- 508
      .choose "cok" (.lit 2),   -- 509
      .br (.ne (.var "cok") (.lit 0)) 515,   -- 510
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 511
      .assign "vputv" (.var "v"),   -- 512
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 513
      .jmp 586,   -- 514
      .choose "cok" (.lit 2),   -- 515
      .br (.ne (.var "cok") (.lit 0)) 521,   -- 516
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 517
      .assign "vputv" (.var "v"),   -- 518
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 519
      .jmp 586,   -- 520
      .choose "cok" (.lit 2),   -- 521
      .br (.ne (.var "cok") (.lit 0)) 527,   -- 522
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 523
      .assign "vputv" (.var "v"),   -- 524
      .assign "cr" (.sym "ERR(EISDIR)" 18446744073709551595),   -- 525
      .jmp 586,   -- 526
      .assign "ff" (.sym "NULL" 0),   -- 527
      .assign "op" (.lit 5),   -- 528
      .choose "nf" (.lit 3),   -- 529
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 530
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 531
      .assign "cr" (.mul (.sym "ERR(ENFILE)" 18446744073709551593) (.sub (.lit 1) (.sub (.lit 1) (.var "ok")))),   -- 532
      .br (.eq (.var "ok") (.lit 0)) 536,   -- 533
      .assign "ff" (.var "nf"),   -- 534
      .jmp 536,   -- 535
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 536
      .assign "vputv" (.var "v"),   -- 537
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 586,   -- 538
      .assign "fdt" (.var "tab"),   -- 539
      .assign "f" (.var "nf"),   -- 540
      .choose "cloexec" (.lit 2),   -- 541
      .choose "minfd" (.lit 1025),   -- 542
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 543
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 569,   -- 544
      .assign "l" (.var "fdt"),   -- 545
      .assign "me" .cpu,   -- 546
      .load "self" (Ref.at "current" (.var "me")),   -- 547
      .br .tt 554,   -- 548
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 549
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 553,   -- 550
      .jmp 554,   -- 551
      .jmp 553,   -- 552
      .jmp 548,   -- 553
      .assign "i" (.var "minfd"),   -- 554
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 567,   -- 555
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 556
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 557
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 565,   -- 558
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 559
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 560
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 561
      .assign "r" (.var "i"),   -- 562
      .jmp 570,   -- 563
      .jmp 565,   -- 564
      .assign "i" (.add (.var "i") (.lit 1)),   -- 565
      .jmp 555,   -- 566
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 567
      .jmp 570,   -- 568
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 569
      .assign "cr" (.var "r"),   -- 570
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 585,   -- 571
      .assign "pf" (.var "f"),   -- 572
      .assign "g_" (.lit 0),   -- 573
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 574
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 575
      .br (.ne (.var "sn") (.var "ov")) 580,   -- 576
      .assign "ov" (.var "sn"),   -- 577
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 578
      .jmp 576,   -- 579
      .assign "pf" (.lit 0),   -- 580
      .assign "g_" (.lit 0),   -- 581
      .assign "g_" (.lit 0),   -- 582
      .assign "g_" (.lit 0),   -- 583
      .jmp 585,   -- 584
      .jmp 586,   -- 585
      .jmp 593,   -- 586
      .br (.eq (.var "cr") (.sym "ERR(ENOENT)" 18446744073709551614)) 593,   -- 587
      .choose "cok" (.lit 2),   -- 588
      .br (.ne (.var "cok") (.lit 0)) 592,   -- 589
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 590
      .jmp 592,   -- 591
      .jmp 593,   -- 592
      .jmp 594,   -- 593
      .choose "again" (.lit 2),   -- 594
      .jmp 4,   -- 595
      .choose "op" (.lit 13),   -- 596
      .br (.eq (.var "op") (.lit 0)) 610,   -- 597
      .br (.eq (.var "tab") (.lit 0)) 609,   -- 598
      .choose "nt" (.lit 4),   -- 599
      .br (.ne (.var "nt") (.lit 0)) 607,   -- 600
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 601
      .br (.eq (.var "ok") (.lit 0)) 605,   -- 602
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 603
      .jmp 606,   -- 604
      .assign "nt" (.lit 0),   -- 605
      .jmp 607,   -- 606
      .assign "tab" (.var "nt"),   -- 607
      .jmp 609,   -- 608
      .jmp 1012,   -- 609
      .br (.eq (.var "op") (.lit 1)) 653,   -- 610
      .br (.ne (.var "tab") (.lit 0)) 652,   -- 611
      .assign "src" (.var "tab"),   -- 612
      .choose "nt" (.lit 4),   -- 613
      .br (.ne (.var "nt") (.lit 0)) 621,   -- 614
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 615
      .br (.eq (.var "ok") (.lit 0)) 619,   -- 616
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 617
      .jmp 620,   -- 618
      .assign "nt" (.lit 0),   -- 619
      .jmp 621,   -- 620
      .br (.eq (.var "nt") (.sym "NULL" 0)) 624,   -- 621
      .jmp 645,   -- 622
      .jmp 624,   -- 623
      .assign "l" (.var "src"),   -- 624
      .assign "me" .cpu,   -- 625
      .load "self" (Ref.at "current" (.var "me")),   -- 626
      .br .tt 633,   -- 627
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 628
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 632,   -- 629
      .jmp 633,   -- 630
      .jmp 632,   -- 631
      .jmp 627,   -- 632
      .assign "i" (.lit 0),   -- 633
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 644,   -- 634
      .load "f" (Ref.at "slot" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 635
      .br (.ne (.var "f") (.sym "NULL" 0)) 640,   -- 636
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 637
      .store (Ref.at "slot" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 638
      .jmp 640,   -- 639
      .load "e" (Ref.at "cloex" (.add (.mul (.var "src") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 640
      .store (Ref.at "cloex" (.add (.mul (.var "nt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 641
      .assign "i" (.add (.var "i") (.lit 1)),   -- 642
      .jmp 634,   -- 643
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 644
      .br (.ne (.var "nt") (.lit 0)) 651,   -- 645
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 646
      .br (.ne (.var "bx") (.lit 0)) 650,   -- 647
      .assign "pt" (.var "nt"),   -- 648
      .jmp 650,   -- 649
      .jmp 651,   -- 650
      .jmp 652,   -- 651
      .jmp 1012,   -- 652
      .br (.eq (.var "op") (.lit 2)) 663,   -- 653
      .br (.ne (.var "tab") (.lit 0)) 662,   -- 654
      .assign "fdt" (.var "tab"),   -- 655
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 656
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 657
      .br (.ne (.var "bx") (.lit 0)) 661,   -- 658
      .assign "pt" (.var "tab"),   -- 659
      .jmp 661,   -- 660
      .jmp 662,   -- 661
      .jmp 1012,   -- 662
      .br (.eq (.var "op") (.lit 3)) 668,   -- 663
      .br (.eq (.var "tab") (.lit 0)) 667,   -- 664
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 665
      .jmp 667,   -- 666
      .jmp 1012,   -- 667
      .br (.eq (.var "op") (.lit 4)) 674,   -- 668
      .br (.ne (.var "tab") (.lit 0)) 673,   -- 669
      .assign "pt" (.var "tab"),   -- 670
      .assign "tab" (.lit 0),   -- 671
      .jmp 673,   -- 672
      .jmp 1012,   -- 673
      .br (.eq (.var "op") (.lit 5)) 717,   -- 674
      .br (.ne (.var "tab") (.lit 0)) 716,   -- 675
      .choose "nf" (.lit 3),   -- 676
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 677
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 678
      .br (.eq (.var "ok") (.lit 0)) 715,   -- 679
      .assign "fdt" (.var "tab"),   -- 680
      .assign "f" (.var "nf"),   -- 681
      .choose "cloexec" (.lit 2),   -- 682
      .choose "minfd" (.lit 1025),   -- 683
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 684
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 710,   -- 685
      .assign "l" (.var "fdt"),   -- 686
      .assign "me" .cpu,   -- 687
      .load "self" (Ref.at "current" (.var "me")),   -- 688
      .br .tt 695,   -- 689
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 690
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 694,   -- 691
      .jmp 695,   -- 692
      .jmp 694,   -- 693
      .jmp 689,   -- 694
      .assign "i" (.var "minfd"),   -- 695
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 708,   -- 696
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 697
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 698
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 706,   -- 699
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 700
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 701
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 702
      .assign "r" (.var "i"),   -- 703
      .jmp 711,   -- 704
      .jmp 706,   -- 705
      .assign "i" (.add (.var "i") (.lit 1)),   -- 706
      .jmp 696,   -- 707
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 708
      .jmp 711,   -- 709
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 710
      .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 713,   -- 711
      .jmp 714,   -- 712
      .assign "pf" (.var "f"),   -- 713
      .jmp 715,   -- 714
      .jmp 716,   -- 715
      .jmp 1012,   -- 716
      .br (.eq (.var "op") (.lit 6)) 741,   -- 717
      .br (.ne (.var "tab") (.lit 0)) 740,   -- 718
      .assign "fdt" (.var "tab"),   -- 719
      .choose "fd" (.lit 1025),   -- 720
      .assign "f" (.sym "NULL" 0),   -- 721
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 738,   -- 722
      .assign "l" (.var "fdt"),   -- 723
      .assign "me" .cpu,   -- 724
      .load "self" (Ref.at "current" (.var "me")),   -- 725
      .br .tt 732,   -- 726
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 727
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 731,   -- 728
      .jmp 732,   -- 729
      .jmp 731,   -- 730
      .jmp 726,   -- 731
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 732
      .br (.ne (.var "f") (.sym "NULL" 0)) 736,   -- 733
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 734
      .jmp 736,   -- 735
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 736
      .jmp 738,   -- 737
      .assign "pf" (.var "f"),   -- 738
      .jmp 740,   -- 739
      .jmp 1012,   -- 740
      .br (.eq (.var "op") (.lit 7)) 772,   -- 741
      .br (.ne (.var "tab") (.lit 0)) 771,   -- 742
      .assign "fdt" (.var "tab"),   -- 743
      .choose "fd" (.lit 1025),   -- 744
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 745
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 770,   -- 746
      .assign "l" (.var "fdt"),   -- 747
      .assign "me" .cpu,   -- 748
      .load "self" (Ref.at "current" (.var "me")),   -- 749
      .br .tt 756,   -- 750
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 751
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 755,   -- 752
      .jmp 756,   -- 753
      .jmp 755,   -- 754
      .jmp 750,   -- 755
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 756
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 757
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 758
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 759
      .br (.ne (.var "f") (.sym "NULL" 0)) 769,   -- 760
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 761
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 762
      .br (.ne (.var "sn") (.var "ov")) 767,   -- 763
      .assign "ov" (.var "sn"),   -- 764
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 765
      .jmp 763,   -- 766
      .assign "r" (.lit 0),   -- 767
      .jmp 769,   -- 768
      .jmp 770,   -- 769
      .jmp 771,   -- 770
      .jmp 1012,   -- 771
      .br (.eq (.var "op") (.lit 8)) 820,   -- 772
      .br (.ne (.var "tab") (.lit 0)) 819,   -- 773
      .assign "fdt" (.var "tab"),   -- 774
      .choose "oldfd" (.lit 1025),   -- 775
      .choose "newfd" (.lit 1025),   -- 776
      .choose "cloexec" (.lit 2),   -- 777
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 778
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 818,   -- 779
      .assign "l" (.var "fdt"),   -- 780
      .assign "me" .cpu,   -- 781
      .load "self" (Ref.at "current" (.var "me")),   -- 782
      .br .tt 789,   -- 783
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 784
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 788,   -- 785
      .jmp 789,   -- 786
      .jmp 788,   -- 787
      .jmp 783,   -- 788
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 789
      .br (.eq (.var "f") (.sym "NULL" 0)) 794,   -- 790
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 791
      .jmp 818,   -- 792
      .jmp 794,   -- 793
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 794
      .br (.ne (.var "rv") (.lit 0)) 800,   -- 795
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 796
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 797
      .jmp 818,   -- 798
      .jmp 800,   -- 799
      .load "of" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 800
      .br (.ne (.var "of") (.var "f")) 805,   -- 801
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 802
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 803
      .jmp 806,   -- 804
      .assign "of" (.sym "NULL" 0),   -- 805
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 806
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 807
      .br (.ne (.var "of") (.sym "NULL" 0)) 816,   -- 808
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 809
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 810
      .br (.ne (.var "sn") (.var "ov")) 815,   -- 811
      .assign "ov" (.var "sn"),   -- 812
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 813
      .jmp 811,   -- 814
      .jmp 816,   -- 815
      .assign "r" (.var "newfd"),   -- 816
      .jmp 818,   -- 817
      .jmp 819,   -- 818
      .jmp 1012,   -- 819
      .br (.eq (.var "op") (.lit 9)) 843,   -- 820
      .br (.ne (.var "tab") (.lit 0)) 842,   -- 821
      .assign "fdt" (.var "tab"),   -- 822
      .choose "fd" (.lit 1025),   -- 823
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 824
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 841,   -- 825
      .assign "l" (.var "fdt"),   -- 826
      .assign "me" .cpu,   -- 827
      .load "self" (Ref.at "current" (.var "me")),   -- 828
      .br .tt 835,   -- 829
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 830
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 834,   -- 831
      .jmp 835,   -- 832
      .jmp 834,   -- 833
      .jmp 829,   -- 834
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 835
      .br (.ne (.var "f") (.sym "NULL" 0)) 839,   -- 836
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 837
      .jmp 839,   -- 838
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 839
      .jmp 841,   -- 840
      .jmp 842,   -- 841
      .jmp 1012,   -- 842
      .br (.eq (.var "op") (.lit 10)) 868,   -- 843
      .br (.ne (.var "tab") (.lit 0)) 867,   -- 844
      .assign "fdt" (.var "tab"),   -- 845
      .choose "fd" (.lit 1025),   -- 846
      .choose "on" (.lit 2),   -- 847
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 848
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 866,   -- 849
      .assign "l" (.var "fdt"),   -- 850
      .assign "me" .cpu,   -- 851
      .load "self" (Ref.at "current" (.var "me")),   -- 852
      .br .tt 859,   -- 853
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 854
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 858,   -- 855
      .jmp 859,   -- 856
      .jmp 858,   -- 857
      .jmp 853,   -- 858
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 859
      .br (.ne (.var "f") (.sym "NULL" 0)) 864,   -- 860
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 861
      .assign "r" (.lit 0),   -- 862
      .jmp 864,   -- 863
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 864
      .jmp 866,   -- 865
      .jmp 867,   -- 866
      .jmp 1012,   -- 867
      .br (.eq (.var "op") (.lit 11)) 977,   -- 868
      .br (.ne (.var "tab") (.lit 0)) 976,   -- 869
      .assign "fdt" (.var "tab"),   -- 870
      .assign "rb" (.sym "FD_MAX" 1024),   -- 871
      .choose "minfd" (.lit 1025),   -- 872
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 873
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 898,   -- 874
      .assign "l" (.var "fdt"),   -- 875
      .assign "me" .cpu,   -- 876
      .load "self" (Ref.at "current" (.var "me")),   -- 877
      .br .tt 884,   -- 878
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 879
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 883,   -- 880
      .jmp 884,   -- 881
      .jmp 883,   -- 882
      .jmp 878,   -- 883
      .assign "i" (.var "minfd"),   -- 884
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 896,   -- 885
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 886
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 887
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 894,   -- 888
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 889
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 890
      .assign "r" (.var "i"),   -- 891
      .jmp 899,   -- 892
      .jmp 894,   -- 893
      .assign "i" (.add (.var "i") (.lit 1)),   -- 894
      .jmp 885,   -- 895
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 896
      .jmp 899,   -- 897
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 898
      .assign "ra" (.var "r"),   -- 899
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 975,   -- 900
      .choose "two" (.lit 2),   -- 901
      .br (.ne (.var "two") (.lit 0)) 932,   -- 902
      .choose "minfd" (.lit 1025),   -- 903
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 904
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 929,   -- 905
      .assign "l" (.var "fdt"),   -- 906
      .assign "me" .cpu,   -- 907
      .load "self" (Ref.at "current" (.var "me")),   -- 908
      .br .tt 915,   -- 909
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 910
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 914,   -- 911
      .jmp 915,   -- 912
      .jmp 914,   -- 913
      .jmp 909,   -- 914
      .assign "i" (.var "minfd"),   -- 915
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 927,   -- 916
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 917
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 918
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 925,   -- 919
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 920
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 921
      .assign "r" (.var "i"),   -- 922
      .jmp 930,   -- 923
      .jmp 925,   -- 924
      .assign "i" (.add (.var "i") (.lit 1)),   -- 925
      .jmp 916,   -- 926
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 927
      .jmp 930,   -- 928
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 929
      .assign "rb" (.var "r"),   -- 930
      .jmp 932,   -- 931
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 974,   -- 932
      .assign "fd" (.var "ra"),   -- 933
      .assign "f" (.sym "NULL" 0),   -- 934
      .choose "go" (.lit 2),   -- 935
      .br (.ne (.var "go") (.lit 0)) 944,   -- 936
      .choose "nf" (.lit 3),   -- 937
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 938
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 939
      .br (.eq (.var "ok") (.lit 0)) 943,   -- 940
      .assign "f" (.var "nf"),   -- 941
      .jmp 943,   -- 942
      .jmp 944,   -- 943
      .br (.ne (.var "f") (.sym "NULL" 0)) 960,   -- 944
      .choose "cloexec" (.lit 2),   -- 945
      .assign "l" (.var "fdt"),   -- 946
      .assign "me" .cpu,   -- 947
      .load "self" (Ref.at "current" (.var "me")),   -- 948
      .br .tt 955,   -- 949
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 950
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 954,   -- 951
      .jmp 955,   -- 952
      .jmp 954,   -- 953
      .jmp 949,   -- 954
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 955
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 956
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 957
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 958
      .jmp 971,   -- 959
      .assign "l" (.var "fdt"),   -- 960
      .assign "me" .cpu,   -- 961
      .load "self" (Ref.at "current" (.var "me")),   -- 962
      .br .tt 969,   -- 963
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 964
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 968,   -- 965
      .jmp 969,   -- 966
      .jmp 968,   -- 967
      .jmp 963,   -- 968
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 969
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 970
      .assign "ra" (.var "rb"),   -- 971
      .assign "rb" (.sym "FD_MAX" 1024),   -- 972
      .jmp 932,   -- 973
      .jmp 975,   -- 974
      .jmp 976,   -- 975
      .jmp 1012,   -- 976
      .br (.ne (.var "tab") (.lit 0)) 1012,   -- 977
      .assign "fdt" (.var "tab"),   -- 978
      .assign "i" (.lit 0),   -- 979
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1011,   -- 980
      .assign "l" (.var "fdt"),   -- 981
      .assign "me" .cpu,   -- 982
      .load "self" (Ref.at "current" (.var "me")),   -- 983
      .br .tt 990,   -- 984
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 985
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 989,   -- 986
      .jmp 990,   -- 987
      .jmp 989,   -- 988
      .jmp 984,   -- 989
      .assign "f" (.sym "NULL" 0),   -- 990
      .br (.and (.lt (.var "i") (.sym "FD_MAX" 1024)) (.eq (.var "f") (.sym "NULL" 0))) 1001,   -- 991
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 992
      .load "e" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 993
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 999,   -- 994
      .assign "f" (.var "s"),   -- 995
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 996
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 997
      .jmp 999,   -- 998
      .assign "i" (.add (.var "i") (.lit 1)),   -- 999
      .jmp 991,   -- 1000
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1001
      .br (.ne (.var "f") (.sym "NULL" 0)) 1010,   -- 1002
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1003
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1004
      .br (.ne (.var "sn") (.var "ov")) 1009,   -- 1005
      .assign "ov" (.var "sn"),   -- 1006
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1007
      .jmp 1005,   -- 1008
      .jmp 1010,   -- 1009
      .jmp 980,   -- 1010
      .jmp 1012,   -- 1011
      .br (.ne (.var "pt") (.lit 0)) 1041,   -- 1012
      .assign "fdt" (.var "pt"),   -- 1013
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 1014
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1015
      .br (.ne (.var "sn") (.var "ov")) 1020,   -- 1016
      .assign "ov" (.var "sn"),   -- 1017
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1018
      .jmp 1016,   -- 1019
      .br (.ne (.var "ov") (.lit 1)) 1023,   -- 1020
      .jmp 1039,   -- 1021
      .jmp 1023,   -- 1022
      .assign "i" (.lit 0),   -- 1023
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1038,   -- 1024
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1025
      .br (.ne (.var "f") (.sym "NULL" 0)) 1035,   -- 1026
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 1027
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1028
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1029
      .br (.ne (.var "sn") (.var "ov")) 1034,   -- 1030
      .assign "ov" (.var "sn"),   -- 1031
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1032
      .jmp 1030,   -- 1033
      .jmp 1035,   -- 1034
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 1035
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1036
      .jmp 1024,   -- 1037
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 1038
      .assign "pt" (.lit 0),   -- 1039
      .jmp 1041,   -- 1040
      .br (.ne (.var "pf") (.lit 0)) 1051,   -- 1041
      .assign "f" (.var "pf"),   -- 1042
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1043
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1044
      .br (.ne (.var "sn") (.var "ov")) 1049,   -- 1045
      .assign "ov" (.var "sn"),   -- 1046
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1047
      .jmp 1045,   -- 1048
      .assign "pf" (.lit 0),   -- 1049
      .jmp 1051,   -- 1050
      .choose "op" (.lit 16),   -- 1051
      .br (.eq (.var "op") (.lit 13)) 1255,   -- 1052
      .choose "fd" (.lit 1025),   -- 1053
      .choose "cloexec" (.lit 2),   -- 1054
      .choose "minfd" (.lit 1025),   -- 1055
      .choose "on" (.lit 2),   -- 1056
      .choose "kind" (.lit 2),   -- 1057
      .br (.eq (.var "kind") (.lit 0)) 1124,   -- 1058
      .assign "cmd" (.lit 0),   -- 1059
      .assign "fdt" (.var "tab"),   -- 1060
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1064,   -- 1061
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1062
      .jmp 1123,   -- 1063
      .assign "f" (.sym "NULL" 0),   -- 1064
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1081,   -- 1065
      .assign "l" (.var "fdt"),   -- 1066
      .assign "me" .cpu,   -- 1067
      .load "self" (Ref.at "current" (.var "me")),   -- 1068
      .br .tt 1075,   -- 1069
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1070
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1074,   -- 1071
      .jmp 1075,   -- 1072
      .jmp 1074,   -- 1073
      .jmp 1069,   -- 1074
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1075
      .br (.ne (.var "f") (.sym "NULL" 0)) 1079,   -- 1076
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1077
      .jmp 1079,   -- 1078
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1079
      .jmp 1081,   -- 1080
      .assign "hf" (.var "f"),   -- 1081
      .br (.eq (.var "hf") (.sym "NULL" 0)) 1085,   -- 1082
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1083
      .jmp 1123,   -- 1084
      .assign "rf" (.lit 0),   -- 1085
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1086
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1112,   -- 1087
      .assign "l" (.var "fdt"),   -- 1088
      .assign "me" .cpu,   -- 1089
      .load "self" (Ref.at "current" (.var "me")),   -- 1090
      .br .tt 1097,   -- 1091
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1092
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1096,   -- 1093
      .jmp 1097,   -- 1094
      .jmp 1096,   -- 1095
      .jmp 1091,   -- 1096
      .assign "i" (.var "minfd"),   -- 1097
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1110,   -- 1098
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1099
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1100
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1108,   -- 1101
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1102
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1103
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1104
      .assign "r" (.var "i"),   -- 1105
      .jmp 1113,   -- 1106
      .jmp 1108,   -- 1107
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1108
      .jmp 1098,   -- 1109
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1110
      .jmp 1113,   -- 1111
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1112
      .assign "cr" (.var "r"),   -- 1113
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1123,   -- 1114
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1115
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1116
      .br (.ne (.var "sn") (.var "ov")) 1121,   -- 1117
      .assign "ov" (.var "sn"),   -- 1118
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1119
      .jmp 1117,   -- 1120
      .assign "g_" (.lit 0),   -- 1121
      .jmp 1123,   -- 1122
      .jmp 1254,   -- 1123
      .choose "cmd" (.lit 1031),   -- 1124
      .assign "fdt" (.var "tab"),   -- 1125
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1129,   -- 1126
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1127
      .jmp 1254,   -- 1128
      .assign "f" (.sym "NULL" 0),   -- 1129
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1146,   -- 1130
      .assign "l" (.var "fdt"),   -- 1131
      .assign "me" .cpu,   -- 1132
      .load "self" (Ref.at "current" (.var "me")),   -- 1133
      .br .tt 1140,   -- 1134
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1135
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1139,   -- 1136
      .jmp 1140,   -- 1137
      .jmp 1139,   -- 1138
      .jmp 1134,   -- 1139
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1140
      .br (.ne (.var "f") (.sym "NULL" 0)) 1144,   -- 1141
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1142
      .jmp 1144,   -- 1143
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1144
      .jmp 1146,   -- 1145
      .assign "hf" (.var "f"),   -- 1146
      .br (.eq (.var "hf") (.sym "NULL" 0)) 1150,   -- 1147
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1148
      .jmp 1254,   -- 1149
      .choose "rf" (.lit 2),   -- 1150
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 1160,   -- 1151
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1152
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1153
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1154
      .br (.ne (.var "sn") (.var "ov")) 1159,   -- 1155
      .assign "ov" (.var "sn"),   -- 1156
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1157
      .jmp 1155,   -- 1158
      .jmp 1254,   -- 1159
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 1198,   -- 1160
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1161
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1187,   -- 1162
      .assign "l" (.var "fdt"),   -- 1163
      .assign "me" .cpu,   -- 1164
      .load "self" (Ref.at "current" (.var "me")),   -- 1165
      .br .tt 1172,   -- 1166
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1167
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1171,   -- 1168
      .jmp 1172,   -- 1169
      .jmp 1171,   -- 1170
      .jmp 1166,   -- 1171
      .assign "i" (.var "minfd"),   -- 1172
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1185,   -- 1173
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1174
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1175
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1183,   -- 1176
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1177
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1178
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1179
      .assign "r" (.var "i"),   -- 1180
      .jmp 1188,   -- 1181
      .jmp 1183,   -- 1182
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1183
      .jmp 1173,   -- 1184
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1185
      .jmp 1188,   -- 1186
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1187
      .assign "cr" (.var "r"),   -- 1188
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1197,   -- 1189
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1190
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1191
      .br (.ne (.var "sn") (.var "ov")) 1196,   -- 1192
      .assign "ov" (.var "sn"),   -- 1193
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1194
      .jmp 1192,   -- 1195
      .jmp 1197,   -- 1196
      .jmp 1254,   -- 1197
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 1218,   -- 1198
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1199
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1216,   -- 1200
      .assign "l" (.var "fdt"),   -- 1201
      .assign "me" .cpu,   -- 1202
      .load "self" (Ref.at "current" (.var "me")),   -- 1203
      .br .tt 1210,   -- 1204
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1205
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1209,   -- 1206
      .jmp 1210,   -- 1207
      .jmp 1209,   -- 1208
      .jmp 1204,   -- 1209
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1210
      .br (.ne (.var "f") (.sym "NULL" 0)) 1214,   -- 1211
      .load "r" (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1212
      .jmp 1214,   -- 1213
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1214
      .jmp 1216,   -- 1215
      .assign "cr" (.var "r"),   -- 1216
      .jmp 1248,   -- 1217
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 1239,   -- 1218
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1219
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1237,   -- 1220
      .assign "l" (.var "fdt"),   -- 1221
      .assign "me" .cpu,   -- 1222
      .load "self" (Ref.at "current" (.var "me")),   -- 1223
      .br .tt 1230,   -- 1224
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1225
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1229,   -- 1226
      .jmp 1230,   -- 1227
      .jmp 1229,   -- 1228
      .jmp 1224,   -- 1229
      .load "f" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1230
      .br (.ne (.var "f") (.sym "NULL" 0)) 1235,   -- 1231
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 1232
      .assign "r" (.lit 0),   -- 1233
      .jmp 1235,   -- 1234
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1235
      .jmp 1237,   -- 1236
      .assign "cr" (.var "r"),   -- 1237
      .jmp 1248,   -- 1238
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 1242,   -- 1239
      .load "cr" (Ref.at "aflags" (.var "hf")),   -- 1240
      .jmp 1248,   -- 1241
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 1247,   -- 1242
      .assign "sets" (.add (.var "sets") (.lit 1)),   -- 1243
      .assign "setf" (.var "hf"),   -- 1244
      .assign "cr" (.lit 0),   -- 1245
      .jmp 1248,   -- 1246
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1247
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1248
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1249
      .br (.ne (.var "sn") (.var "ov")) 1254,   -- 1250
      .assign "ov" (.var "sn"),   -- 1251
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1252
      .jmp 1250,   -- 1253
      .jmp 1476,   -- 1254
      .br (.eq (.var "op") (.lit 14)) 1476,   -- 1255
      .assign "fdt" (.var "tab"),   -- 1256
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1260,   -- 1257
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 1258
      .jmp 1391,   -- 1259
      .choose "fl" (.lit 2),   -- 1260
      .br (.eq (.var "fl") (.lit 0)) 1264,   -- 1261
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1262
      .jmp 1391,   -- 1263
      .choose "nf" (.lit 3),   -- 1264
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1265
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1266
      .br (.eq (.var "ok") (.lit 0)) 1284,   -- 1267
      .assign "fa" (.var "nf"),   -- 1268
      .choose "nf" (.lit 3),   -- 1269
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1270
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1271
      .br (.eq (.var "ok") (.lit 0)) 1276,   -- 1272
      .assign "fb" (.var "nf"),   -- 1273
      .assign "pr" (.lit 0),   -- 1274
      .jmp 1283,   -- 1275
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1276
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1277
      .br (.ne (.var "sn") (.var "ov")) 1282,   -- 1278
      .assign "ov" (.var "sn"),   -- 1279
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1280
      .jmp 1278,   -- 1281
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1282
      .jmp 1285,   -- 1283
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1284
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1391,   -- 1285
      .assign "minfd" (.lit 0),   -- 1286
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1287
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1312,   -- 1288
      .assign "l" (.var "fdt"),   -- 1289
      .assign "me" .cpu,   -- 1290
      .load "self" (Ref.at "current" (.var "me")),   -- 1291
      .br .tt 1298,   -- 1292
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1293
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1297,   -- 1294
      .jmp 1298,   -- 1295
      .jmp 1297,   -- 1296
      .jmp 1292,   -- 1297
      .assign "i" (.var "minfd"),   -- 1298
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1310,   -- 1299
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1300
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1301
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1308,   -- 1302
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1303
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1304
      .assign "r" (.var "i"),   -- 1305
      .jmp 1313,   -- 1306
      .jmp 1308,   -- 1307
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1308
      .jmp 1299,   -- 1309
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1310
      .jmp 1313,   -- 1311
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1312
      .assign "ra" (.var "r"),   -- 1313
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 1377,   -- 1314
      .assign "minfd" (.lit 0),   -- 1315
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1316
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1341,   -- 1317
      .assign "l" (.var "fdt"),   -- 1318
      .assign "me" .cpu,   -- 1319
      .load "self" (Ref.at "current" (.var "me")),   -- 1320
      .br .tt 1327,   -- 1321
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1322
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1326,   -- 1323
      .jmp 1327,   -- 1324
      .jmp 1326,   -- 1325
      .jmp 1321,   -- 1326
      .assign "i" (.var "minfd"),   -- 1327
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1339,   -- 1328
      .load "s" (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1329
      .load "rv" (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1330
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1337,   -- 1331
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1332
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1333
      .assign "r" (.var "i"),   -- 1334
      .jmp 1342,   -- 1335
      .jmp 1337,   -- 1336
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1337
      .jmp 1328,   -- 1338
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1339
      .jmp 1342,   -- 1340
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1341
      .assign "rb" (.var "r"),   -- 1342
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 1351,   -- 1343
      .assign "kT" (.var "fdt"),   -- 1344
      .assign "kA" (.var "ra"),   -- 1345
      .assign "kB" (.var "rb"),   -- 1346
      .assign "kRd" (.var "fa"),   -- 1347
      .assign "kWr" (.var "fb"),   -- 1348
      .assign "pr" (.lit 0),   -- 1349
      .jmp 1376,   -- 1350
      .assign "fd" (.var "ra"),   -- 1351
      .assign "l" (.var "fdt"),   -- 1352
      .assign "me" .cpu,   -- 1353
      .load "self" (Ref.at "current" (.var "me")),   -- 1354
      .br .tt 1361,   -- 1355
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1356
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1360,   -- 1357
      .jmp 1361,   -- 1358
      .jmp 1360,   -- 1359
      .jmp 1355,   -- 1360
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1361
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1362
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1363
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1364
      .br (.ne (.var "sn") (.var "ov")) 1369,   -- 1365
      .assign "ov" (.var "sn"),   -- 1366
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1367
      .jmp 1365,   -- 1368
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1369
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1370
      .br (.ne (.var "sn") (.var "ov")) 1375,   -- 1371
      .assign "ov" (.var "sn"),   -- 1372
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1373
      .jmp 1371,   -- 1374
      .assign "pr" (.var "rb"),   -- 1375
      .jmp 1390,   -- 1376
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1377
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1378
      .br (.ne (.var "sn") (.var "ov")) 1383,   -- 1379
      .assign "ov" (.var "sn"),   -- 1380
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1381
      .jmp 1379,   -- 1382
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1383
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1384
      .br (.ne (.var "sn") (.var "ov")) 1389,   -- 1385
      .assign "ov" (.var "sn"),   -- 1386
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1387
      .jmp 1385,   -- 1388
      .assign "pr" (.var "ra"),   -- 1389
      .jmp 1391,   -- 1390
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 1475,   -- 1391
      .choose "go" (.lit 2),   -- 1392
      .br (.ne (.var "go") (.lit 0)) 1437,   -- 1393
      .assign "fdt" (.var "kT"),   -- 1394
      .assign "ra" (.var "kA"),   -- 1395
      .assign "rb" (.var "kB"),   -- 1396
      .assign "fa" (.var "kRd"),   -- 1397
      .assign "fb" (.var "kWr"),   -- 1398
      .assign "fd" (.var "ra"),   -- 1399
      .assign "l" (.var "fdt"),   -- 1400
      .assign "me" .cpu,   -- 1401
      .load "self" (Ref.at "current" (.var "me")),   -- 1402
      .br .tt 1409,   -- 1403
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1404
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1408,   -- 1405
      .jmp 1409,   -- 1406
      .jmp 1408,   -- 1407
      .jmp 1403,   -- 1408
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1409
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1410
      .assign "fd" (.var "rb"),   -- 1411
      .assign "l" (.var "fdt"),   -- 1412
      .assign "me" .cpu,   -- 1413
      .load "self" (Ref.at "current" (.var "me")),   -- 1414
      .br .tt 1421,   -- 1415
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1416
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1420,   -- 1417
      .jmp 1421,   -- 1418
      .jmp 1420,   -- 1419
      .jmp 1415,   -- 1420
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1421
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1422
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1423
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1424
      .br (.ne (.var "sn") (.var "ov")) 1429,   -- 1425
      .assign "ov" (.var "sn"),   -- 1426
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1427
      .jmp 1425,   -- 1428
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 1429
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1430
      .br (.ne (.var "sn") (.var "ov")) 1435,   -- 1431
      .assign "ov" (.var "sn"),   -- 1432
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1433
      .jmp 1431,   -- 1434
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 1435
      .jmp 1474,   -- 1436
      .assign "fdt" (.var "kT"),   -- 1437
      .assign "ra" (.var "kA"),   -- 1438
      .assign "rb" (.var "kB"),   -- 1439
      .assign "fa" (.var "kRd"),   -- 1440
      .assign "fb" (.var "kWr"),   -- 1441
      .assign "fd" (.var "ra"),   -- 1442
      .assign "f" (.var "fa"),   -- 1443
      .choose "cloexec" (.lit 2),   -- 1444
      .assign "l" (.var "fdt"),   -- 1445
      .assign "me" .cpu,   -- 1446
      .load "self" (Ref.at "current" (.var "me")),   -- 1447
      .br .tt 1454,   -- 1448
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1449
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1453,   -- 1450
      .jmp 1454,   -- 1451
      .jmp 1453,   -- 1452
      .jmp 1448,   -- 1453
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1454
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1455
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1456
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1457
      .assign "fd" (.var "rb"),   -- 1458
      .assign "f" (.var "fb"),   -- 1459
      .choose "cloexec" (.lit 2),   -- 1460
      .assign "l" (.var "fdt"),   -- 1461
      .assign "me" .cpu,   -- 1462
      .load "self" (Ref.at "current" (.var "me")),   -- 1463
      .br .tt 1470,   -- 1464
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1465
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1469,   -- 1466
      .jmp 1470,   -- 1467
      .jmp 1469,   -- 1468
      .jmp 1464,   -- 1469
      .store (Ref.at "resv" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1470
      .store (Ref.at "slot" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1471
      .store (Ref.at "cloex" (.add (.mul (.var "fdt") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1472
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1473
      .jmp 1475,   -- 1474
      .jmp 1476,   -- 1475
      .jmp 2   -- 1476
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = 1477 := by decide +kernel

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
   224, 225, 225, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 181, 182, 183, 184, 185,
   186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204,
   205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223,
   224, 225, 225, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 83, 84, 85, 86, 86, 86, 86, 86, 86, 86, 87, 88, 89, 90, 91, 92, 93,
   94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
   114, 115, 116, 117, 118, 118, 120, 121, 450, 451, 452, 453, 454, 455, 456, 457, 458, 2, 3, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
   22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
   46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
   70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93,
   94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
   114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132,
   133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151,
   152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170,
   171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189,
   190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208,
   209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227,
   228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246,
   247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265,
   266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284,
   285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303,
   304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322,
   323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341,
   342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360,
   361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379,
   380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398,
   399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417,
   418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436,
   437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455,
   456, 457, 458, 459, 460, 461, 462, 463, 464, 464, 464, 465, 466, 467, 467, 468, 469, 470, 471,
   472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 487, 488, 498,
   499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517,
   518, 519, 520, 521, 522, 523, 524, 525, 525, 526, 527, 528, 529, 530, 531, 532, 533, 583, 464,
   465, 466, 467, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
   483, 484, 485, 486, 487, 487, 488, 489, 490, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499,
   500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518,
   519, 520, 521, 522, 523, 524, 525, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536,
   537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 552, 553, 554,
   555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 572,
   573, 574, 574, 575, 576, 576, 576, 576, 577, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586,
   587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605,
   606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624,
   625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643,
   644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662,
   663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681,
   682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700,
   701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719,
   720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738,
   739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757,
   758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776,
   777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795,
   796, 797, 798, 799, 800, 801, 802, 803, 804, 805]

#guard phiT == phiAll

/-- The map: fd.lean's words and locals kept (files/fd_inv.lean's
`rmap` names them), the joined program's own dropped: a call's
results and answers, the test's choices. -/
def m : RMap :=
  { keepW := Fd.rmap.keepW, keepL := Fd.rmap.keepL, φ := fun p => phiT.getD p 806 }

/-- `phiT` as a trie (model/Trie.lean), so the kernel reads the pc
map in a dozen steps and not by a walk down the list at every pc of
the checks below. Printed by `#eval IO.println (Tr.ofList
phiT.toArray).src`; `mT_ok` is the check that it is the list. -/
def mT : Tr Nat :=
  (.node (some 0) (.node (some 1) (.node (some 3) (.node (some 3) (.node (some 130) (.node (some
  146) (.node (some 2) (.node (some 136) (.node (some 457) (.node (some 3) (.node (some 430) .nil
  .nil) .nil) (.node (some 174) (.node (some 608) .nil .nil) .nil)) (.node (some 182) (.node (some
  46) (.node (some 489) .nil .nil) .nil) (.node (some 302) (.node (some 736) .nil .nil) .nil)))
  (.node (some 3) (.node (some 164) (.node (some 451) (.node (some 499) .nil .nil) .nil) (.node
  (some 238) (.node (some 672) .nil .nil) .nil)) (.node (some 182) (.node (some 110) (.node (some
  551) .nil .nil) .nil) (.node (some 366) (.node (some 800) .nil .nil) .nil)))) (.node (some 450)
  (.node (some 450) (.node (some 451) (.node (some 91) (.node (some 462) .nil .nil) .nil) (.node
  (some 206) (.node (some 640) .nil .nil) .nil)) (.node (some 214) (.node (some 78) (.node (some
  520) .nil .nil) .nil) (.node (some 334) (.node (some 768) .nil .nil) .nil))) (.node (some 3)
  (.node (some 131) (.node (some 14) (.node (some 530) .nil .nil) .nil) (.node (some 270) (.node
  (some 704) .nil .nil) .nil)) (.node (some 214) (.node (some 142) (.node (some 577) .nil .nil)
  .nil) (.node (some 398) .nil .nil))))) (.node (some 450) (.node (some 141) (.node (some 450)
  (.node (some 140) (.node (some 3) (.node (some 446) .nil .nil) .nil) (.node (some 190) (.node
  (some 624) .nil .nil) .nil)) (.node (some 198) (.node (some 62) (.node (some 504) .nil .nil) .nil)
  (.node (some 318) (.node (some 752) .nil .nil) .nil))) (.node (some 450) (.node (some 3) (.node
  (some 3) (.node (some 515) .nil .nil) .nil) (.node (some 254) (.node (some 688) .nil .nil) .nil))
  (.node (some 198) (.node (some 126) (.node (some 566) .nil .nil) .nil) (.node (some 382) .nil
  .nil)))) (.node (some 454) (.node (some 131) (.node (some 152) (.node (some 107) (.node (some 475)
  .nil .nil) .nil) (.node (some 222) (.node (some 656) .nil .nil) .nil)) (.node (some 3) (.node
  (some 94) (.node (some 535) .nil .nil) .nil) (.node (some 350) (.node (some 784) .nil .nil)
  .nil))) (.node (some 142) (.node (some 3) (.node (some 30) (.node (some 474) .nil .nil) .nil)
  (.node (some 286) (.node (some 720) .nil .nil) .nil)) (.node (some 3) (.node (some 158) (.node
  (some 592) .nil .nil) .nil) (.node (some 414) .nil .nil)))))) (.node (some 138) (.node (some 450)
  (.node (some 133) (.node (some 144) (.node (some 132) (.node (some 3) (.node (some 438) .nil .nil)
  .nil) (.node (some 182) (.node (some 616) .nil .nil) .nil)) (.node (some 190) (.node (some 54)
  (.node (some 496) .nil .nil) .nil) (.node (some 310) (.node (some 744) .nil .nil) .nil))) (.node
  (some 450) (.node (some 172) (.node (some 2) (.node (some 507) .nil .nil) .nil) (.node (some 246)
  (.node (some 680) .nil .nil) .nil)) (.node (some 190) (.node (some 118) (.node (some 558) .nil
  .nil) .nil) (.node (some 374) .nil .nil)))) (.node (some 450) (.node (some 457) (.node (some 2)
  (.node (some 99) (.node (some 467) .nil .nil) .nil) (.node (some 214) (.node (some 648) .nil .nil)
  .nil)) (.node (some 222) (.node (some 86) (.node (some 527) .nil .nil) .nil) (.node (some 342)
  (.node (some 776) .nil .nil) .nil))) (.node (some 134) (.node (some 139) (.node (some 22) (.node
  (some 467) .nil .nil) .nil) (.node (some 278) (.node (some 712) .nil .nil) .nil)) (.node (some
  222) (.node (some 150) (.node (some 584) .nil .nil) .nil) (.node (some 406) .nil .nil))))) (.node
  (some 451) (.node (some 450) (.node (some 450) (.node (some 3) (.node (some 86) (.node (some 454)
  .nil .nil) .nil) (.node (some 198) (.node (some 632) .nil .nil) .nil)) (.node (some 206) (.node
  (some 70) (.node (some 512) .nil .nil) .nil) (.node (some 326) (.node (some 760) .nil .nil)
  .nil))) (.node (some 452) (.node (some 3) (.node (some 6) (.node (some 523) .nil .nil) .nil)
  (.node (some 262) (.node (some 696) .nil .nil) .nil)) (.node (some 206) (.node (some 134) (.node
  (some 573) .nil .nil) .nil) (.node (some 390) .nil .nil)))) (.node (some 128) (.node (some 139)
  (.node (some 156) (.node (some 115) (.node (some 483) .nil .nil) .nil) (.node (some 230) (.node
  (some 664) .nil .nil) .nil)) (.node (some 3) (.node (some 102) (.node (some 543) .nil .nil) .nil)
  (.node (some 358) (.node (some 792) .nil .nil) .nil))) (.node (some 450) (.node (some 456) (.node
  (some 38) (.node (some 482) .nil .nil) .nil) (.node (some 294) (.node (some 728) .nil .nil) .nil))
  (.node (some 3) (.node (some 166) (.node (some 600) .nil .nil) .nil) (.node (some 422) .nil
  .nil))))))) (.node (some 128) (.node (some 134) (.node (some 450) (.node (some 129) (.node (some
  140) (.node (some 128) (.node (some 3) (.node (some 434) .nil .nil) .nil) (.node (some 178) (.node
  (some 612) .nil .nil) .nil)) (.node (some 186) (.node (some 50) (.node (some 492) .nil .nil) .nil)
  (.node (some 306) (.node (some 740) .nil .nil) .nil))) (.node (some 450) (.node (some 168) (.node
  (some 455) (.node (some 503) .nil .nil) .nil) (.node (some 242) (.node (some 676) .nil .nil)
  .nil)) (.node (some 186) (.node (some 114) (.node (some 554) .nil .nil) .nil) (.node (some 370)
  (.node (some 804) .nil .nil) .nil)))) (.node (some 450) (.node (some 453) (.node (some 455) (.node
  (some 95) (.node (some 464) .nil .nil) .nil) (.node (some 210) (.node (some 644) .nil .nil) .nil))
  (.node (some 218) (.node (some 82) (.node (some 524) .nil .nil) .nil) (.node (some 338) (.node
  (some 772) .nil .nil) .nil))) (.node (some 130) (.node (some 135) (.node (some 18) (.node (some
  583) .nil .nil) .nil) (.node (some 274) (.node (some 708) .nil .nil) .nil)) (.node (some 218)
  (.node (some 146) (.node (some 580) .nil .nil) .nil) (.node (some 402) .nil .nil))))) (.node (some
  450) (.node (some 145) (.node (some 450) (.node (some 144) (.node (some 85) (.node (some 450) .nil
  .nil) .nil) (.node (some 194) (.node (some 628) .nil .nil) .nil)) (.node (some 202) (.node (some
  66) (.node (some 508) .nil .nil) .nil) (.node (some 322) (.node (some 756) .nil .nil) .nil)))
  (.node (some 450) (.node (some 3) (.node (some 3) (.node (some 519) .nil .nil) .nil) (.node (some
  258) (.node (some 692) .nil .nil) .nil)) (.node (some 202) (.node (some 130) (.node (some 570)
  .nil .nil) .nil) (.node (some 386) .nil .nil)))) (.node (some 458) (.node (some 135) (.node (some
  152) (.node (some 111) (.node (some 479) .nil .nil) .nil) (.node (some 226) (.node (some 660) .nil
  .nil) .nil)) (.node (some 3) (.node (some 98) (.node (some 539) .nil .nil) .nil) (.node (some 354)
  (.node (some 788) .nil .nil) .nil))) (.node (some 146) (.node (some 452) (.node (some 34) (.node
  (some 478) .nil .nil) .nil) (.node (some 290) (.node (some 724) .nil .nil) .nil)) (.node (some 3)
  (.node (some 162) (.node (some 596) .nil .nil) .nil) (.node (some 418) .nil .nil)))))) (.node
  (some 142) (.node (some 450) (.node (some 137) (.node (some 3) (.node (some 136) (.node (some 3)
  (.node (some 442) .nil .nil) .nil) (.node (some 186) (.node (some 620) .nil .nil) .nil)) (.node
  (some 194) (.node (some 58) (.node (some 500) .nil .nil) .nil) (.node (some 314) (.node (some 748)
  .nil .nil) .nil))) (.node (some 450) (.node (some 176) (.node (some 3) (.node (some 511) .nil
  .nil) .nil) (.node (some 250) (.node (some 684) .nil .nil) .nil)) (.node (some 194) (.node (some
  122) (.node (some 562) .nil .nil) .nil) (.node (some 378) .nil .nil)))) (.node (some 450) (.node
  (some 128) (.node (some 3) (.node (some 103) (.node (some 471) .nil .nil) .nil) (.node (some 218)
  (.node (some 652) .nil .nil) .nil)) (.node (some 225) (.node (some 90) (.node (some 531) .nil
  .nil) .nil) (.node (some 346) (.node (some 780) .nil .nil) .nil))) (.node (some 138) (.node (some
  143) (.node (some 26) (.node (some 470) .nil .nil) .nil) (.node (some 282) (.node (some 716) .nil
  .nil) .nil)) (.node (some 225) (.node (some 154) (.node (some 588) .nil .nil) .nil) (.node (some
  410) .nil .nil))))) (.node (some 455) (.node (some 450) (.node (some 450) (.node (some 450) (.node
  (some 87) (.node (some 458) .nil .nil) .nil) (.node (some 202) (.node (some 636) .nil .nil) .nil))
  (.node (some 210) (.node (some 74) (.node (some 516) .nil .nil) .nil) (.node (some 330) (.node
  (some 764) .nil .nil) .nil))) (.node (some 456) (.node (some 127) (.node (some 10) (.node (some
  526) .nil .nil) .nil) (.node (some 266) (.node (some 700) .nil .nil) .nil)) (.node (some 210)
  (.node (some 138) (.node (some 576) .nil .nil) .nil) (.node (some 394) .nil .nil)))) (.node (some
  132) (.node (some 143) (.node (some 160) (.node (some 118) (.node (some 487) .nil .nil) .nil)
  (.node (some 234) (.node (some 668) .nil .nil) .nil)) (.node (some 3) (.node (some 106) (.node
  (some 547) .nil .nil) .nil) (.node (some 362) (.node (some 796) .nil .nil) .nil))) (.node (some
  453) (.node (some 3) (.node (some 42) (.node (some 486) .nil .nil) .nil) (.node (some 298) (.node
  (some 732) .nil .nil) .nil)) (.node (some 3) (.node (some 170) (.node (some 604) .nil .nil) .nil)
  (.node (some 426) .nil .nil)))))))) (.node (some 3) (.node (some 126) (.node (some 132) (.node
  (some 3) (.node (some 128) (.node (some 138) (.node (some 2) (.node (some 3) (.node (some 432)
  .nil .nil) .nil) (.node (some 176) (.node (some 610) .nil .nil) .nil)) (.node (some 184) (.node
  (some 48) (.node (some 490) .nil .nil) .nil) (.node (some 304) (.node (some 738) .nil .nil)
  .nil))) (.node (some 450) (.node (some 166) (.node (some 453) (.node (some 501) .nil .nil) .nil)
  (.node (some 240) (.node (some 674) .nil .nil) .nil)) (.node (some 184) (.node (some 112) (.node
  (some 552) .nil .nil) .nil) (.node (some 368) (.node (some 802) .nil .nil) .nil)))) (.node (some
  450) (.node (some 451) (.node (some 453) (.node (some 93) (.node (some 464) .nil .nil) .nil)
  (.node (some 208) (.node (some 642) .nil .nil) .nil)) (.node (some 216) (.node (some 80) (.node
  (some 522) .nil .nil) .nil) (.node (some 336) (.node (some 770) .nil .nil) .nil))) (.node (some
  128) (.node (some 133) (.node (some 16) (.node (some 532) .nil .nil) .nil) (.node (some 272)
  (.node (some 706) .nil .nil) .nil)) (.node (some 216) (.node (some 144) (.node (some 578) .nil
  .nil) .nil) (.node (some 400) .nil .nil))))) (.node (some 450) (.node (some 143) (.node (some 450)
  (.node (some 142) (.node (some 83) (.node (some 448) .nil .nil) .nil) (.node (some 192) (.node
  (some 626) .nil .nil) .nil)) (.node (some 200) (.node (some 64) (.node (some 506) .nil .nil) .nil)
  (.node (some 320) (.node (some 754) .nil .nil) .nil))) (.node (some 450) (.node (some 3) (.node
  (some 3) (.node (some 517) .nil .nil) .nil) (.node (some 256) (.node (some 690) .nil .nil) .nil))
  (.node (some 200) (.node (some 128) (.node (some 568) .nil .nil) .nil) (.node (some 384) .nil
  .nil)))) (.node (some 456) (.node (some 133) (.node (some 30) (.node (some 109) (.node (some 477)
  .nil .nil) .nil) (.node (some 224) (.node (some 658) .nil .nil) .nil)) (.node (some 3) (.node
  (some 96) (.node (some 537) .nil .nil) .nil) (.node (some 352) (.node (some 786) .nil .nil)
  .nil))) (.node (some 144) (.node (some 450) (.node (some 32) (.node (some 476) .nil .nil) .nil)
  (.node (some 288) (.node (some 722) .nil .nil) .nil)) (.node (some 3) (.node (some 160) (.node
  (some 594) .nil .nil) .nil) (.node (some 416) .nil .nil)))))) (.node (some 140) (.node (some 450)
  (.node (some 135) (.node (some 146) (.node (some 134) (.node (some 3) (.node (some 440) .nil .nil)
  .nil) (.node (some 184) (.node (some 618) .nil .nil) .nil)) (.node (some 192) (.node (some 56)
  (.node (some 498) .nil .nil) .nil) (.node (some 312) (.node (some 746) .nil .nil) .nil))) (.node
  (some 450) (.node (some 174) (.node (some 3) (.node (some 509) .nil .nil) .nil) (.node (some 248)
  (.node (some 682) .nil .nil) .nil)) (.node (some 192) (.node (some 120) (.node (some 560) .nil
  .nil) .nil) (.node (some 376) .nil .nil)))) (.node (some 450) (.node (some 2) (.node (some 3)
  (.node (some 101) (.node (some 469) .nil .nil) .nil) (.node (some 216) (.node (some 650) .nil
  .nil) .nil)) (.node (some 224) (.node (some 88) (.node (some 529) .nil .nil) .nil) (.node (some
  344) (.node (some 778) .nil .nil) .nil))) (.node (some 136) (.node (some 141) (.node (some 24)
  (.node (some 468) .nil .nil) .nil) (.node (some 280) (.node (some 714) .nil .nil) .nil)) (.node
  (some 224) (.node (some 152) (.node (some 586) .nil .nil) .nil) (.node (some 408) .nil .nil)))))
  (.node (some 453) (.node (some 450) (.node (some 450) (.node (some 450) (.node (some 86) (.node
  (some 456) .nil .nil) .nil) (.node (some 200) (.node (some 634) .nil .nil) .nil)) (.node (some
  208) (.node (some 72) (.node (some 514) .nil .nil) .nil) (.node (some 328) (.node (some 762) .nil
  .nil) .nil))) (.node (some 454) (.node (some 3) (.node (some 8) (.node (some 525) .nil .nil) .nil)
  (.node (some 264) (.node (some 698) .nil .nil) .nil)) (.node (some 208) (.node (some 136) (.node
  (some 574) .nil .nil) .nil) (.node (some 392) .nil .nil)))) (.node (some 130) (.node (some 141)
  (.node (some 158) (.node (some 117) (.node (some 485) .nil .nil) .nil) (.node (some 232) (.node
  (some 666) .nil .nil) .nil)) (.node (some 3) (.node (some 104) (.node (some 545) .nil .nil) .nil)
  (.node (some 360) (.node (some 794) .nil .nil) .nil))) (.node (some 451) (.node (some 458) (.node
  (some 40) (.node (some 484) .nil .nil) .nil) (.node (some 296) (.node (some 730) .nil .nil) .nil))
  (.node (some 3) (.node (some 168) (.node (some 602) .nil .nil) .nil) (.node (some 424) .nil
  .nil))))))) (.node (some 128) (.node (some 136) (.node (some 450) (.node (some 131) (.node (some
  142) (.node (some 130) (.node (some 3) (.node (some 436) .nil .nil) .nil) (.node (some 180) (.node
  (some 614) .nil .nil) .nil)) (.node (some 188) (.node (some 52) (.node (some 494) .nil .nil) .nil)
  (.node (some 308) (.node (some 742) .nil .nil) .nil))) (.node (some 450) (.node (some 170) (.node
  (some 457) (.node (some 505) .nil .nil) .nil) (.node (some 244) (.node (some 678) .nil .nil)
  .nil)) (.node (some 188) (.node (some 116) (.node (some 556) .nil .nil) .nil) (.node (some 372)
  .nil .nil)))) (.node (some 450) (.node (some 455) (.node (some 457) (.node (some 97) (.node (some
  466) .nil .nil) .nil) (.node (some 212) (.node (some 646) .nil .nil) .nil)) (.node (some 220)
  (.node (some 84) (.node (some 525) .nil .nil) .nil) (.node (some 340) (.node (some 774) .nil .nil)
  .nil))) (.node (some 132) (.node (some 137) (.node (some 20) (.node (some 465) .nil .nil) .nil)
  (.node (some 276) (.node (some 710) .nil .nil) .nil)) (.node (some 220) (.node (some 148) (.node
  (some 582) .nil .nil) .nil) (.node (some 404) .nil .nil))))) (.node (some 450) (.node (some 3)
  (.node (some 450) (.node (some 146) (.node (some 86) (.node (some 452) .nil .nil) .nil) (.node
  (some 196) (.node (some 630) .nil .nil) .nil)) (.node (some 204) (.node (some 68) (.node (some
  510) .nil .nil) .nil) (.node (some 324) (.node (some 758) .nil .nil) .nil))) (.node (some 450)
  (.node (some 3) (.node (some 4) (.node (some 521) .nil .nil) .nil) (.node (some 260) (.node (some
  694) .nil .nil) .nil)) (.node (some 204) (.node (some 132) (.node (some 572) .nil .nil) .nil)
  (.node (some 388) .nil .nil)))) (.node (some 3) (.node (some 137) (.node (some 154) (.node (some
  113) (.node (some 481) .nil .nil) .nil) (.node (some 228) (.node (some 662) .nil .nil) .nil))
  (.node (some 3) (.node (some 100) (.node (some 541) .nil .nil) .nil) (.node (some 356) (.node
  (some 790) .nil .nil) .nil))) (.node (some 3) (.node (some 454) (.node (some 36) (.node (some 480)
  .nil .nil) .nil) (.node (some 292) (.node (some 726) .nil .nil) .nil)) (.node (some 3) (.node
  (some 164) (.node (some 598) .nil .nil) .nil) (.node (some 420) .nil .nil)))))) (.node (some 144)
  (.node (some 450) (.node (some 139) (.node (some 450) (.node (some 138) (.node (some 3) (.node
  (some 444) .nil .nil) .nil) (.node (some 188) (.node (some 622) .nil .nil) .nil)) (.node (some
  196) (.node (some 60) (.node (some 502) .nil .nil) .nil) (.node (some 316) (.node (some 750) .nil
  .nil) .nil))) (.node (some 450) (.node (some 177) (.node (some 3) (.node (some 513) .nil .nil)
  .nil) (.node (some 252) (.node (some 686) .nil .nil) .nil)) (.node (some 196) (.node (some 124)
  (.node (some 564) .nil .nil) .nil) (.node (some 380) .nil .nil)))) (.node (some 452) (.node (some
  129) (.node (some 150) (.node (some 105) (.node (some 473) .nil .nil) .nil) (.node (some 220)
  (.node (some 654) .nil .nil) .nil)) (.node (some 3) (.node (some 92) (.node (some 533) .nil .nil)
  .nil) (.node (some 348) (.node (some 782) .nil .nil) .nil))) (.node (some 140) (.node (some 145)
  (.node (some 28) (.node (some 472) .nil .nil) .nil) (.node (some 284) (.node (some 718) .nil .nil)
  .nil)) (.node (some 3) (.node (some 156) (.node (some 590) .nil .nil) .nil) (.node (some 412) .nil
  .nil))))) (.node (some 457) (.node (some 450) (.node (some 450) (.node (some 450) (.node (some 89)
  (.node (some 460) .nil .nil) .nil) (.node (some 204) (.node (some 638) .nil .nil) .nil)) (.node
  (some 212) (.node (some 76) (.node (some 518) .nil .nil) .nil) (.node (some 332) (.node (some 766)
  .nil .nil) .nil))) (.node (some 458) (.node (some 129) (.node (some 12) (.node (some 528) .nil
  .nil) .nil) (.node (some 268) (.node (some 702) .nil .nil) .nil)) (.node (some 212) (.node (some
  140) (.node (some 576) .nil .nil) .nil) (.node (some 396) .nil .nil)))) (.node (some 134) (.node
  (some 145) (.node (some 162) (.node (some 121) (.node (some 488) .nil .nil) .nil) (.node (some
  236) (.node (some 670) .nil .nil) .nil)) (.node (some 3) (.node (some 108) (.node (some 549) .nil
  .nil) .nil) (.node (some 364) (.node (some 798) .nil .nil) .nil))) (.node (some 455) (.node (some
  3) (.node (some 44) (.node (some 487) .nil .nil) .nil) (.node (some 300) (.node (some 734) .nil
  .nil) .nil)) (.node (some 3) (.node (some 172) (.node (some 606) .nil .nil) .nil) (.node (some
  428) .nil .nil))))))))) (.node (some 2) (.node (some 3) (.node (some 125) (.node (some 131) (.node
  (some 3) (.node (some 3) (.node (some 137) (.node (some 458) (.node (some 3) (.node (some 431)
  .nil .nil) .nil) (.node (some 175) (.node (some 609) .nil .nil) .nil)) (.node (some 183) (.node
  (some 47) (.node (some 490) .nil .nil) .nil) (.node (some 303) (.node (some 737) .nil .nil)
  .nil))) (.node (some 3) (.node (some 165) (.node (some 452) (.node (some 500) .nil .nil) .nil)
  (.node (some 239) (.node (some 673) .nil .nil) .nil)) (.node (some 183) (.node (some 111) (.node
  (some 552) .nil .nil) .nil) (.node (some 367) (.node (some 801) .nil .nil) .nil)))) (.node (some
  450) (.node (some 450) (.node (some 452) (.node (some 92) (.node (some 463) .nil .nil) .nil)
  (.node (some 207) (.node (some 641) .nil .nil) .nil)) (.node (some 215) (.node (some 79) (.node
  (some 521) .nil .nil) .nil) (.node (some 335) (.node (some 769) .nil .nil) .nil))) (.node (some
  128) (.node (some 132) (.node (some 15) (.node (some 531) .nil .nil) .nil) (.node (some 271)
  (.node (some 705) .nil .nil) .nil)) (.node (some 215) (.node (some 143) (.node (some 577) .nil
  .nil) .nil) (.node (some 399) .nil .nil))))) (.node (some 450) (.node (some 142) (.node (some 450)
  (.node (some 141) (.node (some 3) (.node (some 447) .nil .nil) .nil) (.node (some 191) (.node
  (some 625) .nil .nil) .nil)) (.node (some 199) (.node (some 63) (.node (some 505) .nil .nil) .nil)
  (.node (some 319) (.node (some 753) .nil .nil) .nil))) (.node (some 450) (.node (some 3) (.node
  (some 3) (.node (some 516) .nil .nil) .nil) (.node (some 255) (.node (some 689) .nil .nil) .nil))
  (.node (some 199) (.node (some 127) (.node (some 567) .nil .nil) .nil) (.node (some 383) .nil
  .nil)))) (.node (some 455) (.node (some 132) (.node (some 152) (.node (some 108) (.node (some 476)
  .nil .nil) .nil) (.node (some 223) (.node (some 657) .nil .nil) .nil)) (.node (some 3) (.node
  (some 95) (.node (some 536) .nil .nil) .nil) (.node (some 351) (.node (some 785) .nil .nil)
  .nil))) (.node (some 143) (.node (some 3) (.node (some 31) (.node (some 475) .nil .nil) .nil)
  (.node (some 287) (.node (some 721) .nil .nil) .nil)) (.node (some 3) (.node (some 159) (.node
  (some 593) .nil .nil) .nil) (.node (some 415) .nil .nil)))))) (.node (some 139) (.node (some 450)
  (.node (some 134) (.node (some 145) (.node (some 133) (.node (some 3) (.node (some 439) .nil .nil)
  .nil) (.node (some 183) (.node (some 617) .nil .nil) .nil)) (.node (some 191) (.node (some 55)
  (.node (some 497) .nil .nil) .nil) (.node (some 311) (.node (some 745) .nil .nil) .nil))) (.node
  (some 450) (.node (some 173) (.node (some 3) (.node (some 508) .nil .nil) .nil) (.node (some 247)
  (.node (some 681) .nil .nil) .nil)) (.node (some 191) (.node (some 119) (.node (some 559) .nil
  .nil) .nil) (.node (some 375) .nil .nil)))) (.node (some 450) (.node (some 458) (.node (some 3)
  (.node (some 100) (.node (some 468) .nil .nil) .nil) (.node (some 215) (.node (some 649) .nil
  .nil) .nil)) (.node (some 223) (.node (some 87) (.node (some 528) .nil .nil) .nil) (.node (some
  343) (.node (some 777) .nil .nil) .nil))) (.node (some 135) (.node (some 140) (.node (some 23)
  (.node (some 467) .nil .nil) .nil) (.node (some 279) (.node (some 713) .nil .nil) .nil)) (.node
  (some 223) (.node (some 151) (.node (some 585) .nil .nil) .nil) (.node (some 407) .nil .nil)))))
  (.node (some 452) (.node (some 450) (.node (some 450) (.node (some 450) (.node (some 86) (.node
  (some 455) .nil .nil) .nil) (.node (some 199) (.node (some 633) .nil .nil) .nil)) (.node (some
  207) (.node (some 71) (.node (some 513) .nil .nil) .nil) (.node (some 327) (.node (some 761) .nil
  .nil) .nil))) (.node (some 453) (.node (some 3) (.node (some 7) (.node (some 524) .nil .nil) .nil)
  (.node (some 263) (.node (some 697) .nil .nil) .nil)) (.node (some 207) (.node (some 135) (.node
  (some 574) .nil .nil) .nil) (.node (some 391) .nil .nil)))) (.node (some 129) (.node (some 140)
  (.node (some 157) (.node (some 116) (.node (some 484) .nil .nil) .nil) (.node (some 231) (.node
  (some 665) .nil .nil) .nil)) (.node (some 3) (.node (some 103) (.node (some 544) .nil .nil) .nil)
  (.node (some 359) (.node (some 793) .nil .nil) .nil))) (.node (some 450) (.node (some 457) (.node
  (some 39) (.node (some 483) .nil .nil) .nil) (.node (some 295) (.node (some 729) .nil .nil) .nil))
  (.node (some 3) (.node (some 167) (.node (some 601) .nil .nil) .nil) (.node (some 423) .nil
  .nil))))))) (.node (some 128) (.node (some 135) (.node (some 450) (.node (some 130) (.node (some
  141) (.node (some 129) (.node (some 3) (.node (some 435) .nil .nil) .nil) (.node (some 179) (.node
  (some 613) .nil .nil) .nil)) (.node (some 187) (.node (some 51) (.node (some 493) .nil .nil) .nil)
  (.node (some 307) (.node (some 741) .nil .nil) .nil))) (.node (some 450) (.node (some 169) (.node
  (some 456) (.node (some 504) .nil .nil) .nil) (.node (some 243) (.node (some 677) .nil .nil)
  .nil)) (.node (some 187) (.node (some 115) (.node (some 555) .nil .nil) .nil) (.node (some 371)
  (.node (some 805) .nil .nil) .nil)))) (.node (some 450) (.node (some 454) (.node (some 456) (.node
  (some 96) (.node (some 465) .nil .nil) .nil) (.node (some 211) (.node (some 645) .nil .nil) .nil))
  (.node (some 219) (.node (some 83) (.node (some 525) .nil .nil) .nil) (.node (some 339) (.node
  (some 773) .nil .nil) .nil))) (.node (some 131) (.node (some 136) (.node (some 19) (.node (some
  464) .nil .nil) .nil) (.node (some 275) (.node (some 709) .nil .nil) .nil)) (.node (some 219)
  (.node (some 147) (.node (some 581) .nil .nil) .nil) (.node (some 403) .nil .nil))))) (.node (some
  450) (.node (some 146) (.node (some 450) (.node (some 145) (.node (some 86) (.node (some 451) .nil
  .nil) .nil) (.node (some 195) (.node (some 629) .nil .nil) .nil)) (.node (some 203) (.node (some
  67) (.node (some 509) .nil .nil) .nil) (.node (some 323) (.node (some 757) .nil .nil) .nil)))
  (.node (some 450) (.node (some 3) (.node (some 3) (.node (some 520) .nil .nil) .nil) (.node (some
  259) (.node (some 693) .nil .nil) .nil)) (.node (some 203) (.node (some 131) (.node (some 571)
  .nil .nil) .nil) (.node (some 387) .nil .nil)))) (.node (some 2) (.node (some 136) (.node (some
  153) (.node (some 112) (.node (some 480) .nil .nil) .nil) (.node (some 227) (.node (some 661) .nil
  .nil) .nil)) (.node (some 3) (.node (some 99) (.node (some 540) .nil .nil) .nil) (.node (some 355)
  (.node (some 789) .nil .nil) .nil))) (.node (some 3) (.node (some 453) (.node (some 35) (.node
  (some 479) .nil .nil) .nil) (.node (some 291) (.node (some 725) .nil .nil) .nil)) (.node (some 3)
  (.node (some 163) (.node (some 597) .nil .nil) .nil) (.node (some 419) .nil .nil)))))) (.node
  (some 143) (.node (some 450) (.node (some 138) (.node (some 450) (.node (some 137) (.node (some 3)
  (.node (some 443) .nil .nil) .nil) (.node (some 187) (.node (some 621) .nil .nil) .nil)) (.node
  (some 195) (.node (some 59) (.node (some 501) .nil .nil) .nil) (.node (some 315) (.node (some 749)
  .nil .nil) .nil))) (.node (some 450) (.node (some 177) (.node (some 3) (.node (some 512) .nil
  .nil) .nil) (.node (some 251) (.node (some 685) .nil .nil) .nil)) (.node (some 195) (.node (some
  123) (.node (some 563) .nil .nil) .nil) (.node (some 379) .nil .nil)))) (.node (some 451) (.node
  (some 128) (.node (some 149) (.node (some 104) (.node (some 472) .nil .nil) .nil) (.node (some
  219) (.node (some 653) .nil .nil) .nil)) (.node (some 3) (.node (some 91) (.node (some 532) .nil
  .nil) .nil) (.node (some 347) (.node (some 781) .nil .nil) .nil))) (.node (some 139) (.node (some
  144) (.node (some 27) (.node (some 471) .nil .nil) .nil) (.node (some 283) (.node (some 717) .nil
  .nil) .nil)) (.node (some 3) (.node (some 155) (.node (some 589) .nil .nil) .nil) (.node (some
  411) .nil .nil))))) (.node (some 456) (.node (some 450) (.node (some 450) (.node (some 450) (.node
  (some 88) (.node (some 459) .nil .nil) .nil) (.node (some 203) (.node (some 637) .nil .nil) .nil))
  (.node (some 211) (.node (some 75) (.node (some 517) .nil .nil) .nil) (.node (some 331) (.node
  (some 765) .nil .nil) .nil))) (.node (some 457) (.node (some 128) (.node (some 11) (.node (some
  527) .nil .nil) .nil) (.node (some 267) (.node (some 701) .nil .nil) .nil)) (.node (some 211)
  (.node (some 139) (.node (some 576) .nil .nil) .nil) (.node (some 395) .nil .nil)))) (.node (some
  133) (.node (some 144) (.node (some 161) (.node (some 120) (.node (some 487) .nil .nil) .nil)
  (.node (some 235) (.node (some 669) .nil .nil) .nil)) (.node (some 3) (.node (some 107) (.node
  (some 548) .nil .nil) .nil) (.node (some 363) (.node (some 797) .nil .nil) .nil))) (.node (some
  454) (.node (some 3) (.node (some 43) (.node (some 487) .nil .nil) .nil) (.node (some 299) (.node
  (some 733) .nil .nil) .nil)) (.node (some 3) (.node (some 171) (.node (some 605) .nil .nil) .nil)
  (.node (some 427) .nil .nil)))))))) (.node (some 3) (.node (some 127) (.node (some 133) (.node
  (some 450) (.node (some 128) (.node (some 139) (.node (some 3) (.node (some 3) (.node (some 433)
  .nil .nil) .nil) (.node (some 177) (.node (some 611) .nil .nil) .nil)) (.node (some 185) (.node
  (some 49) (.node (some 491) .nil .nil) .nil) (.node (some 305) (.node (some 739) .nil .nil)
  .nil))) (.node (some 450) (.node (some 167) (.node (some 454) (.node (some 502) .nil .nil) .nil)
  (.node (some 241) (.node (some 675) .nil .nil) .nil)) (.node (some 185) (.node (some 113) (.node
  (some 553) .nil .nil) .nil) (.node (some 369) (.node (some 803) .nil .nil) .nil)))) (.node (some
  450) (.node (some 452) (.node (some 454) (.node (some 94) (.node (some 464) .nil .nil) .nil)
  (.node (some 209) (.node (some 643) .nil .nil) .nil)) (.node (some 217) (.node (some 81) (.node
  (some 523) .nil .nil) .nil) (.node (some 337) (.node (some 771) .nil .nil) .nil))) (.node (some
  129) (.node (some 134) (.node (some 17) (.node (some 533) .nil .nil) .nil) (.node (some 273)
  (.node (some 707) .nil .nil) .nil)) (.node (some 217) (.node (some 145) (.node (some 579) .nil
  .nil) .nil) (.node (some 401) .nil .nil))))) (.node (some 450) (.node (some 144) (.node (some 450)
  (.node (some 143) (.node (some 84) (.node (some 449) .nil .nil) .nil) (.node (some 193) (.node
  (some 627) .nil .nil) .nil)) (.node (some 201) (.node (some 65) (.node (some 507) .nil .nil) .nil)
  (.node (some 321) (.node (some 755) .nil .nil) .nil))) (.node (some 450) (.node (some 3) (.node
  (some 3) (.node (some 518) .nil .nil) .nil) (.node (some 257) (.node (some 691) .nil .nil) .nil))
  (.node (some 201) (.node (some 129) (.node (some 569) .nil .nil) .nil) (.node (some 385) .nil
  .nil)))) (.node (some 457) (.node (some 134) (.node (some 30) (.node (some 110) (.node (some 478)
  .nil .nil) .nil) (.node (some 225) (.node (some 659) .nil .nil) .nil)) (.node (some 3) (.node
  (some 97) (.node (some 538) .nil .nil) .nil) (.node (some 353) (.node (some 787) .nil .nil)
  .nil))) (.node (some 145) (.node (some 451) (.node (some 33) (.node (some 477) .nil .nil) .nil)
  (.node (some 289) (.node (some 723) .nil .nil) .nil)) (.node (some 3) (.node (some 161) (.node
  (some 595) .nil .nil) .nil) (.node (some 417) .nil .nil)))))) (.node (some 141) (.node (some 450)
  (.node (some 136) (.node (some 3) (.node (some 135) (.node (some 3) (.node (some 441) .nil .nil)
  .nil) (.node (some 185) (.node (some 619) .nil .nil) .nil)) (.node (some 193) (.node (some 57)
  (.node (some 499) .nil .nil) .nil) (.node (some 313) (.node (some 747) .nil .nil) .nil))) (.node
  (some 450) (.node (some 175) (.node (some 3) (.node (some 510) .nil .nil) .nil) (.node (some 249)
  (.node (some 683) .nil .nil) .nil)) (.node (some 193) (.node (some 121) (.node (some 561) .nil
  .nil) .nil) (.node (some 377) .nil .nil)))) (.node (some 450) (.node (some 3) (.node (some 3)
  (.node (some 102) (.node (some 470) .nil .nil) .nil) (.node (some 217) (.node (some 651) .nil
  .nil) .nil)) (.node (some 225) (.node (some 89) (.node (some 530) .nil .nil) .nil) (.node (some
  345) (.node (some 779) .nil .nil) .nil))) (.node (some 137) (.node (some 142) (.node (some 25)
  (.node (some 469) .nil .nil) .nil) (.node (some 281) (.node (some 715) .nil .nil) .nil)) (.node
  (some 225) (.node (some 153) (.node (some 587) .nil .nil) .nil) (.node (some 409) .nil .nil)))))
  (.node (some 454) (.node (some 450) (.node (some 450) (.node (some 450) (.node (some 86) (.node
  (some 457) .nil .nil) .nil) (.node (some 201) (.node (some 635) .nil .nil) .nil)) (.node (some
  209) (.node (some 73) (.node (some 515) .nil .nil) .nil) (.node (some 329) (.node (some 763) .nil
  .nil) .nil))) (.node (some 455) (.node (some 126) (.node (some 9) (.node (some 525) .nil .nil)
  .nil) (.node (some 265) (.node (some 699) .nil .nil) .nil)) (.node (some 209) (.node (some 137)
  (.node (some 575) .nil .nil) .nil) (.node (some 393) .nil .nil)))) (.node (some 131) (.node (some
  142) (.node (some 159) (.node (some 118) (.node (some 486) .nil .nil) .nil) (.node (some 233)
  (.node (some 667) .nil .nil) .nil)) (.node (some 3) (.node (some 105) (.node (some 546) .nil .nil)
  .nil) (.node (some 361) (.node (some 795) .nil .nil) .nil))) (.node (some 452) (.node (some 2)
  (.node (some 41) (.node (some 485) .nil .nil) .nil) (.node (some 297) (.node (some 731) .nil .nil)
  .nil)) (.node (some 3) (.node (some 169) (.node (some 603) .nil .nil) .nil) (.node (some 425) .nil
  .nil))))))) (.node (some 129) (.node (some 137) (.node (some 450) (.node (some 132) (.node (some
  143) (.node (some 131) (.node (some 3) (.node (some 437) .nil .nil) .nil) (.node (some 181) (.node
  (some 615) .nil .nil) .nil)) (.node (some 189) (.node (some 53) (.node (some 495) .nil .nil) .nil)
  (.node (some 309) (.node (some 743) .nil .nil) .nil))) (.node (some 450) (.node (some 171) (.node
  (some 458) (.node (some 506) .nil .nil) .nil) (.node (some 245) (.node (some 679) .nil .nil)
  .nil)) (.node (some 189) (.node (some 117) (.node (some 557) .nil .nil) .nil) (.node (some 373)
  .nil .nil)))) (.node (some 450) (.node (some 456) (.node (some 458) (.node (some 98) (.node (some
  467) .nil .nil) .nil) (.node (some 213) (.node (some 647) .nil .nil) .nil)) (.node (some 221)
  (.node (some 85) (.node (some 526) .nil .nil) .nil) (.node (some 341) (.node (some 775) .nil .nil)
  .nil))) (.node (some 133) (.node (some 138) (.node (some 21) (.node (some 466) .nil .nil) .nil)
  (.node (some 277) (.node (some 711) .nil .nil) .nil)) (.node (some 221) (.node (some 149) (.node
  (some 583) .nil .nil) .nil) (.node (some 405) .nil .nil))))) (.node (some 450) (.node (some 3)
  (.node (some 450) (.node (some 3) (.node (some 86) (.node (some 453) .nil .nil) .nil) (.node (some
  197) (.node (some 631) .nil .nil) .nil)) (.node (some 205) (.node (some 69) (.node (some 511) .nil
  .nil) .nil) (.node (some 325) (.node (some 759) .nil .nil) .nil))) (.node (some 451) (.node (some
  3) (.node (some 5) (.node (some 522) .nil .nil) .nil) (.node (some 261) (.node (some 695) .nil
  .nil) .nil)) (.node (some 205) (.node (some 133) (.node (some 572) .nil .nil) .nil) (.node (some
  389) .nil .nil)))) (.node (some 128) (.node (some 138) (.node (some 155) (.node (some 114) (.node
  (some 482) .nil .nil) .nil) (.node (some 229) (.node (some 663) .nil .nil) .nil)) (.node (some 3)
  (.node (some 101) (.node (some 542) .nil .nil) .nil) (.node (some 357) (.node (some 791) .nil
  .nil) .nil))) (.node (some 450) (.node (some 455) (.node (some 37) (.node (some 481) .nil .nil)
  .nil) (.node (some 293) (.node (some 727) .nil .nil) .nil)) (.node (some 3) (.node (some 165)
  (.node (some 599) .nil .nil) .nil) (.node (some 421) .nil .nil)))))) (.node (some 145) (.node
  (some 450) (.node (some 140) (.node (some 450) (.node (some 139) (.node (some 3) (.node (some 445)
  .nil .nil) .nil) (.node (some 189) (.node (some 623) .nil .nil) .nil)) (.node (some 197) (.node
  (some 61) (.node (some 503) .nil .nil) .nil) (.node (some 317) (.node (some 751) .nil .nil)
  .nil))) (.node (some 450) (.node (some 3) (.node (some 3) (.node (some 514) .nil .nil) .nil)
  (.node (some 253) (.node (some 687) .nil .nil) .nil)) (.node (some 197) (.node (some 125) (.node
  (some 565) .nil .nil) .nil) (.node (some 381) .nil .nil)))) (.node (some 453) (.node (some 130)
  (.node (some 151) (.node (some 106) (.node (some 474) .nil .nil) .nil) (.node (some 221) (.node
  (some 655) .nil .nil) .nil)) (.node (some 3) (.node (some 93) (.node (some 534) .nil .nil) .nil)
  (.node (some 349) (.node (some 783) .nil .nil) .nil))) (.node (some 141) (.node (some 146) (.node
  (some 29) (.node (some 473) .nil .nil) .nil) (.node (some 285) (.node (some 719) .nil .nil) .nil))
  (.node (some 3) (.node (some 157) (.node (some 591) .nil .nil) .nil) (.node (some 413) .nil
  .nil))))) (.node (some 458) (.node (some 450) (.node (some 450) (.node (some 450) (.node (some 90)
  (.node (some 461) .nil .nil) .nil) (.node (some 205) (.node (some 639) .nil .nil) .nil)) (.node
  (some 213) (.node (some 77) (.node (some 519) .nil .nil) .nil) (.node (some 333) (.node (some 767)
  .nil .nil) .nil))) (.node (some 2) (.node (some 130) (.node (some 13) (.node (some 529) .nil .nil)
  .nil) (.node (some 269) (.node (some 703) .nil .nil) .nil)) (.node (some 213) (.node (some 141)
  (.node (some 576) .nil .nil) .nil) (.node (some 397) .nil .nil)))) (.node (some 135) (.node (some
  146) (.node (some 163) (.node (some 450) (.node (some 498) .nil .nil) .nil) (.node (some 237)
  (.node (some 671) .nil .nil) .nil)) (.node (some 181) (.node (some 109) (.node (some 550) .nil
  .nil) .nil) (.node (some 365) (.node (some 799) .nil .nil) .nil))) (.node (some 456) (.node (some
  181) (.node (some 45) (.node (some 488) .nil .nil) .nil) (.node (some 301) (.node (some 735) .nil
  .nil) .nil)) (.node (some 3) (.node (some 173) (.node (some 607) .nil .nil) .nil) (.node (some
  429) .nil .nil))))))))))

set_option maxRecDepth 100000 in
theorem mT_ok : mT.holds 0 phiT = true := by decide +kernel

theorem phiT_length : phiT.length = 1477 := by decide +kernel

/-- `m` with its pc map read from the trie: the same map (`m_eq`),
for the kernel's evaluation only. -/
def mF : RMap :=
  { keepW := m.keepW, keepL := m.keepL, φ := fun p => (mT.idx 1477 p).getD 806 }

theorem m_eq : m = mF := by
  show RMap.mk m.keepW m.keepL m.φ = _
  unfold mF
  congr 1
  funext p
  rw [Tr.idx_eq mT_ok phiT_length]
  rfl

/-- Where fd.lean's round begins. -/
def roundAt : Nat := 596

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
def glueCmd0 : Nat := 1059
def gluePa : Nat := 1085
def glueBrJ : Nat := 1114
def glueBr : Nat := 1189
def glueBrs : List Nat := [glueBrJ, glueBr]
/-- In each of the six calls, after its put: where fd.lean's round
makes its second choice (the second of the three ghosts). -/
def glueXo : List Nat := [62, 115, 168, 221, 256, 294, 377, 582]

/-- sys_dup2's and sys_dup3's places (grain c17). At the first call on the table,
the ghost where fd.lean's program chooses its sixth operation (the
lookup, when the descriptors are equal) or its eighth (fd_dup2); the
assignments that hand over the descriptors the call compared, where
that operation chooses them; the round's end after fd_dup2. The test
for a file after the lookup and the second choice after the put are
the six calls' (`glueNull`, `glueXo`). -/
def glueW6 : List Nat := [345]
def glueW8 : List Nat := [381, 445]
def glueCh : List Nat := [347, 383, 384, 447, 448]
def glueT225 : List Nat := [427, 491]

/-- sys_openat's places (grain c17): the ghost at the open where
fd.lean's program chooses its fifth operation; the text's test of
the open's answer, where fd.lean's operation tests its exchange; the
test of the install's answer, where it tests its own; the ghost
after the put's record of the file, where its round walks to its
drop. Its put's second choice is the six calls' (`glueXo`). -/
def glueW5 : List Nat := [528]
def glueGO : Nat := 538
def glueGI : Nat := 571
def glueGN : Nat := 573

/-- From the open's answer to the text's test of it. -/
def inGO (p : Nat) : Bool := 533 ≤ p && p ≤ 538

/-- Inside the arms of the calls that first take the table in the
middle of their text, past the arm's test for one. -/
def inTab (p : Nat) : Bool :=
  (340 ≤ p && p ≤ 428) || (435 ≤ p && p ≤ 492) || (495 ≤ p && p ≤ 593)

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
  ⟨1197, by decide +kernel⟩

theorem glueBrJ_ok :
    ∃ q, progL[glueBrJ]? = some (.br isErrCr q) ∧ m.φ glueBrJ = 525 ∧ m.φ (glueBrJ + 1) = 526 ∧
      m.φ q = 583 :=
  ⟨1123, by decide +kernel⟩

def walkAt (j q : Nat) (p : Nat) : Bool :=
  progL[p]? == some (.assign "op" (.lit j)) && m.φ p == 3 && m.φ (p + 1) == q && inTab p

theorem glueW6_ok : glueW6.all (walkAt 6 126) = true := by decide +kernel
theorem glueW8_ok : glueW8.all (walkAt 8 181) = true := by decide +kernel

/-- A descriptor the test picked, handed to the place where fd.lean's
operation chooses one. -/
def chAt (p : Nat) : Bool :=
  match progL[p]? with
  | some (.assign x (.var y)) =>
      (y == "xo" || y == "xn") && Fd.progAL[m.φ p]? == some (.choose x (.lit 1025)) &&
        m.φ (p + 1) == m.φ p + 1 && m.keepL x
  | _ => false

theorem glueCh_ok : glueCh.all chAt = true := by decide +kernel

def t225At (p : Nat) : Bool :=
  progL[p]? == some (.assign "g_" (.lit 0)) && m.φ p == 225 && m.φ (p + 1) == 3

theorem glueT225_ok : glueT225.all t225At = true := by decide +kernel

theorem glueW5_ok : glueW5.all (walkAt 5 83) = true := by decide +kernel

/-- `!IS_ERR` of the caller's result, opencall.lean's `notErr`. -/
def notErrCr : Cond := .lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)

theorem glueGO_ok :
    ∃ q, progL[glueGO]? = some (.br notErrCr q) ∧ m.φ glueGO = 86 ∧ m.φ (glueGO + 1) = 87 ∧
      m.φ q = 3 ∧ inTab glueGO = true :=
  ⟨586, by decide +kernel⟩

theorem glueGI_ok :
    ∃ q, progL[glueGI]? = some (.br isErrCr q) ∧ m.φ glueGI = 118 ∧ m.φ (glueGI + 1) = 120 ∧
      m.φ q = 3 :=
  ⟨585, by decide +kernel⟩

theorem glueGN_ok :
    progL[glueGN]? = some (.assign "g_" (.lit 0)) ∧ m.φ glueGN = 121 ∧ m.φ (glueGN + 1) = 450 := by
  decide +kernel

/-- The open's answer, the one assignment to it. -/
def enfI : Instr := .assign "cr" enfE

/-- One instruction's kind. -/
def cls (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
      stutterOK m p ins || matchOK m Fd.progAL p ins || p == glueOp6 || p == glueTab6 ||
        glueNull.contains p || p == glueOp7 || p == glueTab7 || p == glueSame || p == glueBrF ||
        p == glueTail || glueDead.contains p || glueXo.contains p || p == glueCmd0 ||
        p == gluePa || p == glueBr || p == glueBrJ || glueW6.contains p || glueW8.contains p ||
        glueCh.contains p || glueT225.contains p || glueW5.contains p || p == glueGO ||
        p == glueGI || p == glueGN
  | none => true

/-! ## Facts of the joined program's own text

Checked here with the kinds, one evaluation for them all, and read
in files/calls_fd_sim.lean (`rec_inv`; for sys_dup and sys_fcntl
`cr_inv`, `cmd_inv`; for sys_dup2, sys_dup3 and sys_openat `tab_inv`,
`xo_inv`, `go_inv`). -/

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
(or, in sys_openat, from the walk to the round's drop) to the put's
last exchange. -/
def inCall (p : Nat) : Bool := p < roundAt && 450 ≤ m.φ p && m.φ p ≤ 455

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
  ins == .choose "xo" (.lit 1025) || ins == .choose "xn" (.lit 1025)

/-- Every check of one instruction. -/
def allAt (p : Nat) : Bool :=
  cls p && recG (glueNull ++ [glueGN]) "pf" "f" p && recG (glueBrs ++ [glueGI]) "cr" "r" p &&
    cmdAt p && regOK progL inTab ["tab"] eTab p &&
    regOK progL (fun _ => true) ["xo", "xn"] eCh p &&
    regOK progL inGO ["cr", "ok"] (fun p ins q => ins == enfI && q == p + 1) p

/-! The same checks at an instruction, for the chunks below to run
down the listing (model/Trie.lean, `all_range'_seq`). -/

def clsI (p : Nat) (ins : Instr) : Bool :=
  stutterOK m p ins || matchOK m Fd.progAL p ins || p == glueOp6 || p == glueTab6 ||
    glueNull.contains p || p == glueOp7 || p == glueTab7 || p == glueSame || p == glueBrF ||
    p == glueTail || glueDead.contains p || glueXo.contains p || p == glueCmd0 ||
    p == gluePa || p == glueBr || p == glueBrJ || glueW6.contains p || glueW8.contains p ||
    glueCh.contains p || glueT225.contains p || glueW5.contains p || p == glueGO ||
    p == glueGI || p == glueGN

def recI (T : List Nat) (x y : String) (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all fun q =>
    !T.contains q || (ins == .assign x (.var y) && q == p + 1)

def cmdI (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all fun q =>
    !inDup q || (inDup p && !writesL "cmd" ins) ||
      (ins == .assign "cmd" (.lit 0) && q == p + 1)

def regI (R : Nat → Bool) (xs : List String) (E : Nat → Instr → Nat → Bool) (p : Nat)
    (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all fun q =>
    !R q || (R p && xs.all (fun x => !writesL x ins)) || E p ins q

def allIns (p : Nat) (ins : Instr) : Bool :=
  clsI p ins && recI (glueNull ++ [glueGN]) "pf" "f" p ins &&
    recI (glueBrs ++ [glueGI]) "cr" "r" p ins && cmdI p ins &&
    regI inTab ["tab"] eTab p ins && regI (fun _ => true) ["xo", "xn"] eCh p ins &&
    regI inGO ["cr", "ok"] (fun p ins q => ins == enfI && q == p + 1) p ins

/-- A chunk's check, run down the chunk: the kernel does not walk
the listing to each pc. -/
theorem all_allAt (lo n : Nat)
    (h : seqAll (fun p ins => allIns p ins) lo ((progL.drop lo).take n) = true) :
    (List.range' lo n).all allAt = true :=
  all_range'_seq (L := progL) (f := fun p ins => allIns p ins)
    (fun p a hc => by
      simp only [allAt, cls, recG, cmdAt, regOK, hc, allIns, clsI, recI, cmdI, regI])
    (fun p hc => by simp only [allAt, cls, recG, cmdAt, regOK, hc, Bool.and_self]) h

/-- A chunk: down the list, the pc map read from its trie. -/
macro "all_chunk" : tactic =>
  `(tactic| (refine all_allAt _ _ ?_; simp only [allIns, clsI, m_eq]; decide +kernel))

/-! The check in chunks of a hundred pcs, each its own kernel
evaluation (files/fd_inv.lean's way). Each ran the check by index,
`progL[p]?` and `phiT.getD p` reached by a walk of `p` steps at
every pc, 2 s for the first chunk and 35 s for the fourteenth
(PLAN.md, X14). -/

set_option maxRecDepth 100000 in
theorem all_chunk0 : (List.range' 0 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk1 : (List.range' 100 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk2 : (List.range' 200 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk3 : (List.range' 300 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk4 : (List.range' 400 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk5 : (List.range' 500 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk6 : (List.range' 600 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk7 : (List.range' 700 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk8 : (List.range' 800 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk9 : (List.range' 900 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk10 : (List.range' 1000 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk11 : (List.range' 1100 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk12 : (List.range' 1200 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk13 : (List.range' 1300 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk14 : (List.range' 1400 77).all allAt = true := by all_chunk

theorem all_at (p : Nat) (hp : p < 1477) : allAt p = true := by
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
  by_cases h13 : p < 1400
  · exact List.all_eq_true.1 all_chunk13 p (hmem 1300 100 (by omega) (by omega))
  exact List.all_eq_true.1 all_chunk14 p (hmem 1400 77 (by omega) (by omega))

theorem cls_all (p : Nat) (hp : p < 1477) :
    cls p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem rec_at (p : Nat) (hp : p < 1477) :
    recG (glueNull ++ [glueGN]) "pf" "f" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem cr_at (p : Nat) (hp : p < 1477) :
    recG (glueBrs ++ [glueGI]) "cr" "r" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem cmd_at (p : Nat) (hp : p < 1477) :
    cmdAt p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem tab_at (p : Nat) (hp : p < 1477) :
    regOK progL inTab ["tab"] eTab p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.2

theorem xo_at (p : Nat) (hp : p < 1477) :
    regOK progL (fun _ => true) ["xo", "xn"] eCh p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.2

theorem go_at (p : Nat) (hp : p < 1477) :
    regOK progL inGO ["cr", "ok"] (fun p ins q => ins == enfI && q == p + 1) p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.2

/-! ## Three facts of fd.lean's own text

Regions of fd.lean's program, read in files/calls_fd_sim.lean with its
invariant at the places that enter them (`r118_inv`, `f_inv`,
`pf_inv`): the install's answer in its fifth operation, where its
three ways out meet, is a slot or an error; from that operation's
`f = nf` to the drop it walks to, the file is one; through the
round's drop of a file, the file to drop is one. -/

def eR118 (p : Nat) (_ : Instr) (_ : Nat) : Bool := p == 111 || p == 116 || p == 117
def eF88 (p : Nat) (_ : Instr) (_ : Nat) : Bool := p == 88
def ePf (p : Nat) (_ : Instr) (q : Nat) : Bool := p == 448 && q == 449

def absAt (p : Nat) : Bool :=
  regOK Fd.progAL (fun q => q == 118) ["r"] eR118 p &&
    regOK Fd.progAL (fun q => 89 ≤ q && q ≤ 121) ["f"] eF88 p &&
    regOK Fd.progAL (fun q => 449 ≤ q && q ≤ 455) ["pf"] ePf p

def absIns (p : Nat) (ins : Instr) : Bool :=
  regI (fun q => q == 118) ["r"] eR118 p ins &&
    regI (fun q => 89 ≤ q && q ≤ 121) ["f"] eF88 p ins &&
    regI (fun q => 449 ≤ q && q ≤ 455) ["pf"] ePf p ins

/-- `absAt`'s chunks, down fd.lean's listing. -/
theorem all_absAt (lo n : Nat)
    (h : seqAll (fun p ins => absIns p ins) lo ((Fd.progAL.drop lo).take n) = true) :
    (List.range' lo n).all absAt = true :=
  all_range'_seq (L := Fd.progAL) (f := fun p ins => absIns p ins)
    (fun p a hc => by simp only [absAt, regOK, hc, absIns, regI])
    (fun p hc => by simp only [absAt, regOK, hc, Bool.and_self]) h

set_option maxRecDepth 100000 in
theorem abs_chunk0 : (List.range' 0 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk1 : (List.range' 100 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk2 : (List.range' 200 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk3 : (List.range' 300 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk4 : (List.range' 400 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk5 : (List.range' 500 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk6 : (List.range' 600 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk7 : (List.range' 700 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk8 : (List.range' 800 6).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel

theorem abs_at (p : Nat) (hp : p < 806) : absAt p = true := by
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 abs_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 abs_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 abs_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 abs_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 abs_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 abs_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 abs_chunk6 p (hmem 600 100 (by omega) (by omega))
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 abs_chunk7 p (hmem 700 100 (by omega) (by omega))
  exact List.all_eq_true.1 abs_chunk8 p (hmem 800 6 (by omega) (by omega))

end Files.CallsFd
