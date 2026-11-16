-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_fdg
import files.fdg_cinv
import model.Sim

/-!
# files/calls_fdg_tab.lean

The twin of files/calls_fd_tab.lean over the growing descriptor table
(files/fdg.lean; PLAN.md, c26b), written by files/calls_fdg_regen.py:
the joined program and its map printed anew, the checks the same.
Where the text below says fd.lean, its program or its operations,
read files/fdg.lean's with the storages' words (`progP`); the places
are that program's. What follows is files/calls_fd_tab.lean's own
account.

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

namespace Files.CallsFdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

set_option maxRecDepth 100000 in
/-- The joined program as a literal. -/
def progL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 2137,   -- 2
      .choose "again" (.lit 2),   -- 3
      .br (.ne (.var "again") (.lit 0)) 764,   -- 4
      .choose "kind" (.lit 5),   -- 5
      .br (.eq (.var "kind") (.lit 0)) 322,   -- 6
      .assign "op" (.lit 6),   -- 7
      .br (.ne (.var "tab") (.lit 0)) 321,   -- 8
      .assign "fdt" (.var "tab"),   -- 9
      .choose "fd" (.lit 1025),   -- 10
      .choose "which" (.lit 6),   -- 11
      .br (.eq (.var "which") (.lit 0)) 69,   -- 12
      .assign "f" (.sym "NULL" 0),   -- 13
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 34,   -- 14
      .assign "l" (.var "fdt"),   -- 15
      .assign "me" .cpu,   -- 16
      .load "self" (Ref.at "current" (.var "me")),   -- 17
      .br .tt 24,   -- 18
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 19
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 23,   -- 20
      .jmp 24,   -- 21
      .jmp 23,   -- 22
      .jmp 18,   -- 23
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 24
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 25
      .br (.lt (.var "fd") (.var "n")) 32,   -- 26
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 27
      .br (.ne (.var "f") (.sym "NULL" 0)) 31,   -- 28
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 29
      .jmp 31,   -- 30
      .jmp 32,   -- 31
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 32
      .jmp 34,   -- 33
      .assign "pf" (.var "f"),   -- 34
      .br (.eq (.var "f") (.sym "NULL" 0)) 38,   -- 35
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 36
      .jmp 68,   -- 37
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 38
      .br (.ne (.var "pa") (.lit 0)) 42,   -- 39
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 40
      .jmp 58,   -- 41
      .load "cok" (Ref.at "achk" (.var "f")),   -- 42
      .br (.eq (.var "cok") (.lit 0)) 46,   -- 43
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 44
      .jmp 58,   -- 45
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 46
      .br (.ne (.var "ps") (.lit 0)) 50,   -- 47
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 48
      .jmp 50,   -- 49
      .assign "acqU" (.var "acq"),   -- 50
      .assign "relU" (.var "rel"),   -- 51
      .assign "used" (.add (.var "used") (.lit 1)),   -- 52
      .load "cr" (Ref.at "ause" (.var "f")),   -- 53
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 54
      .br (.ne (.var "ps") (.lit 0)) 58,   -- 55
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 56
      .jmp 58,   -- 57
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 58
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 59
      .br (.ne (.var "sn") (.var "ov")) 64,   -- 60
      .assign "ov" (.var "sn"),   -- 61
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 62
      .jmp 60,   -- 63
      .assign "pf" (.lit 0),   -- 64
      .assign "g_" (.lit 0),   -- 65
      .assign "g_" (.lit 0),   -- 66
      .assign "g_" (.lit 0),   -- 67
      .jmp 320,   -- 68
      .br (.eq (.var "which") (.lit 1)) 126,   -- 69
      .assign "f" (.sym "NULL" 0),   -- 70
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 91,   -- 71
      .assign "l" (.var "fdt"),   -- 72
      .assign "me" .cpu,   -- 73
      .load "self" (Ref.at "current" (.var "me")),   -- 74
      .br .tt 81,   -- 75
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 76
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 80,   -- 77
      .jmp 81,   -- 78
      .jmp 80,   -- 79
      .jmp 75,   -- 80
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 81
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 82
      .br (.lt (.var "fd") (.var "n")) 89,   -- 83
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 84
      .br (.ne (.var "f") (.sym "NULL" 0)) 88,   -- 85
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 86
      .jmp 88,   -- 87
      .jmp 89,   -- 88
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 89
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
      .jmp 320,   -- 125
      .br (.eq (.var "which") (.lit 2)) 183,   -- 126
      .assign "f" (.sym "NULL" 0),   -- 127
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 148,   -- 128
      .assign "l" (.var "fdt"),   -- 129
      .assign "me" .cpu,   -- 130
      .load "self" (Ref.at "current" (.var "me")),   -- 131
      .br .tt 138,   -- 132
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 133
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 137,   -- 134
      .jmp 138,   -- 135
      .jmp 137,   -- 136
      .jmp 132,   -- 137
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 138
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 139
      .br (.lt (.var "fd") (.var "n")) 146,   -- 140
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 141
      .br (.ne (.var "f") (.sym "NULL" 0)) 145,   -- 142
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 143
      .jmp 145,   -- 144
      .jmp 146,   -- 145
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 146
      .jmp 148,   -- 147
      .assign "pf" (.var "f"),   -- 148
      .br (.eq (.var "f") (.sym "NULL" 0)) 152,   -- 149
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 150
      .jmp 182,   -- 151
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 152
      .br (.ne (.var "pa") (.lit 0)) 156,   -- 153
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 154
      .jmp 172,   -- 155
      .load "cok" (Ref.at "achk" (.var "f")),   -- 156
      .br (.eq (.var "cok") (.lit 0)) 160,   -- 157
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 158
      .jmp 172,   -- 159
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 160
      .br (.ne (.var "ps") (.lit 0)) 164,   -- 161
      .assign "acq" (.add (.var "acq") (.lit 1)),   -- 162
      .jmp 164,   -- 163
      .assign "acqU" (.var "acq"),   -- 164
      .assign "relU" (.var "rel"),   -- 165
      .assign "used" (.add (.var "used") (.lit 1)),   -- 166
      .load "cr" (Ref.at "ause" (.var "f")),   -- 167
      .load "ps" (Ref.at "fpos" (.var "f")),   -- 168
      .br (.ne (.var "ps") (.lit 0)) 172,   -- 169
      .assign "rel" (.add (.var "rel") (.lit 1)),   -- 170
      .jmp 172,   -- 171
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 172
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 173
      .br (.ne (.var "sn") (.var "ov")) 178,   -- 174
      .assign "ov" (.var "sn"),   -- 175
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 176
      .jmp 174,   -- 177
      .assign "pf" (.lit 0),   -- 178
      .assign "g_" (.lit 0),   -- 179
      .assign "g_" (.lit 0),   -- 180
      .assign "g_" (.lit 0),   -- 181
      .jmp 320,   -- 182
      .br (.eq (.var "which") (.lit 3)) 240,   -- 183
      .assign "f" (.sym "NULL" 0),   -- 184
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 205,   -- 185
      .assign "l" (.var "fdt"),   -- 186
      .assign "me" .cpu,   -- 187
      .load "self" (Ref.at "current" (.var "me")),   -- 188
      .br .tt 195,   -- 189
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 190
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 194,   -- 191
      .jmp 195,   -- 192
      .jmp 194,   -- 193
      .jmp 189,   -- 194
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 195
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 196
      .br (.lt (.var "fd") (.var "n")) 203,   -- 197
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 198
      .br (.ne (.var "f") (.sym "NULL" 0)) 202,   -- 199
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 200
      .jmp 202,   -- 201
      .jmp 203,   -- 202
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 203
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
      .assign "cr" (.sym "ERR(ESPIPE)" 18446744073709551587),   -- 215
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
      .jmp 320,   -- 239
      .br (.eq (.var "which") (.lit 4)) 279,   -- 240
      .assign "f" (.sym "NULL" 0),   -- 241
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 262,   -- 242
      .assign "l" (.var "fdt"),   -- 243
      .assign "me" .cpu,   -- 244
      .load "self" (Ref.at "current" (.var "me")),   -- 245
      .br .tt 252,   -- 246
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 247
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 251,   -- 248
      .jmp 252,   -- 249
      .jmp 251,   -- 250
      .jmp 246,   -- 251
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 252
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 253
      .br (.lt (.var "fd") (.var "n")) 260,   -- 254
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 255
      .br (.ne (.var "f") (.sym "NULL" 0)) 259,   -- 256
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 257
      .jmp 259,   -- 258
      .jmp 260,   -- 259
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 260
      .jmp 262,   -- 261
      .assign "pf" (.var "f"),   -- 262
      .br (.eq (.var "f") (.sym "NULL" 0)) 266,   -- 263
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 264
      .jmp 278,   -- 265
      .assign "used" (.add (.var "used") (.lit 1)),   -- 266
      .load "cr" (Ref.at "ause" (.var "f")),   -- 267
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 268
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 269
      .br (.ne (.var "sn") (.var "ov")) 274,   -- 270
      .assign "ov" (.var "sn"),   -- 271
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 272
      .jmp 270,   -- 273
      .assign "pf" (.lit 0),   -- 274
      .assign "g_" (.lit 0),   -- 275
      .assign "g_" (.lit 0),   -- 276
      .assign "g_" (.lit 0),   -- 277
      .jmp 320,   -- 278
      .assign "f" (.sym "NULL" 0),   -- 279
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 300,   -- 280
      .assign "l" (.var "fdt"),   -- 281
      .assign "me" .cpu,   -- 282
      .load "self" (Ref.at "current" (.var "me")),   -- 283
      .br .tt 290,   -- 284
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 285
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 289,   -- 286
      .jmp 290,   -- 287
      .jmp 289,   -- 288
      .jmp 284,   -- 289
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 290
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 291
      .br (.lt (.var "fd") (.var "n")) 298,   -- 292
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 293
      .br (.ne (.var "f") (.sym "NULL" 0)) 297,   -- 294
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 295
      .jmp 297,   -- 296
      .jmp 298,   -- 297
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 298
      .jmp 300,   -- 299
      .assign "pf" (.var "f"),   -- 300
      .br (.eq (.var "f") (.sym "NULL" 0)) 304,   -- 301
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 302
      .jmp 320,   -- 303
      .load "pa" (Ref.at "aopath" (.var "f")),   -- 304
      .br (.ne (.var "pa") (.lit 0)) 308,   -- 305
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 306
      .jmp 310,   -- 307
      .assign "used" (.add (.var "used") (.lit 1)),   -- 308
      .load "cr" (Ref.at "ause" (.var "f")),   -- 309
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 310
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 311
      .br (.ne (.var "sn") (.var "ov")) 316,   -- 312
      .assign "ov" (.var "sn"),   -- 313
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 314
      .jmp 312,   -- 315
      .assign "pf" (.lit 0),   -- 316
      .assign "g_" (.lit 0),   -- 317
      .assign "g_" (.lit 0),   -- 318
      .assign "g_" (.lit 0),   -- 319
      .jmp 321,   -- 320
      .jmp 762,   -- 321
      .br (.eq (.var "kind") (.lit 1)) 365,   -- 322
      .assign "op" (.lit 7),   -- 323
      .br (.ne (.var "tab") (.lit 0)) 364,   -- 324
      .assign "fdt" (.var "tab"),   -- 325
      .choose "fd" (.lit 1025),   -- 326
      .assign "fdt" (.var "tab"),   -- 327
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 331,   -- 328
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 329
      .jmp 363,   -- 330
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 331
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 361,   -- 332
      .assign "l" (.var "fdt"),   -- 333
      .assign "me" .cpu,   -- 334
      .load "self" (Ref.at "current" (.var "me")),   -- 335
      .br .tt 342,   -- 336
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 337
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 341,   -- 338
      .jmp 342,   -- 339
      .jmp 341,   -- 340
      .jmp 336,   -- 341
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 342
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 343
      .br (.lt (.var "fd") (.var "n")) 349,   -- 344
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 345
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 346
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 347
      .jmp 350,   -- 348
      .assign "f" (.sym "NULL" 0),   -- 349
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 350
      .br (.ne (.var "f") (.sym "NULL" 0)) 360,   -- 351
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 352
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 353
      .br (.ne (.var "sn") (.var "ov")) 358,   -- 354
      .assign "ov" (.var "sn"),   -- 355
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 356
      .jmp 354,   -- 357
      .assign "r" (.lit 0),   -- 358
      .jmp 360,   -- 359
      .jmp 361,   -- 360
      .assign "cr" (.var "r"),   -- 361
      .assign "g_" (.lit 0),   -- 362
      .jmp 364,   -- 363
      .jmp 762,   -- 364
      .br (.eq (.var "kind") (.lit 2)) 509,   -- 365
      .choose "xo" (.lit 1025),   -- 366
      .choose "xn" (.lit 1025),   -- 367
      .br (.ne (.var "tab") (.lit 0)) 508,   -- 368
      .assign "dt" (.var "tab"),   -- 369
      .br (.eq (.var "dt") (.sym "NULL" 0)) 373,   -- 370
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 371
      .jmp 507,   -- 372
      .br (.eq (.var "xo") (.var "xn")) 414,   -- 373
      .assign "op" (.lit 6),   -- 374
      .assign "fdt" (.var "tab"),   -- 375
      .assign "fd" (.var "xo"),   -- 376
      .assign "f" (.sym "NULL" 0),   -- 377
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 398,   -- 378
      .assign "l" (.var "fdt"),   -- 379
      .assign "me" .cpu,   -- 380
      .load "self" (Ref.at "current" (.var "me")),   -- 381
      .br .tt 388,   -- 382
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 383
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 387,   -- 384
      .jmp 388,   -- 385
      .jmp 387,   -- 386
      .jmp 382,   -- 387
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 388
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 389
      .br (.lt (.var "fd") (.var "n")) 396,   -- 390
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 391
      .br (.ne (.var "f") (.sym "NULL" 0)) 395,   -- 392
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 393
      .jmp 395,   -- 394
      .jmp 396,   -- 395
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 396
      .jmp 398,   -- 397
      .assign "pf" (.var "f"),   -- 398
      .br (.eq (.var "f") (.sym "NULL" 0)) 402,   -- 399
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 400
      .jmp 413,   -- 401
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 402
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 403
      .br (.ne (.var "sn") (.var "ov")) 408,   -- 404
      .assign "ov" (.var "sn"),   -- 405
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 406
      .jmp 404,   -- 407
      .assign "pf" (.lit 0),   -- 408
      .assign "g_" (.lit 0),   -- 409
      .assign "g_" (.lit 0),   -- 410
      .assign "g_" (.lit 0),   -- 411
      .assign "cr" (.var "xn"),   -- 412
      .jmp 507,   -- 413
      .assign "op" (.lit 8),   -- 414
      .assign "fdt" (.var "tab"),   -- 415
      .assign "oldfd" (.var "xo"),   -- 416
      .assign "newfd" (.var "xn"),   -- 417
      .choose "cloexec" (.lit 2),   -- 418
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 419
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 505,   -- 420
      .assign "l" (.var "fdt"),   -- 421
      .assign "me" .cpu,   -- 422
      .load "self" (Ref.at "current" (.var "me")),   -- 423
      .br .tt 430,   -- 424
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 425
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 429,   -- 426
      .jmp 430,   -- 427
      .jmp 429,   -- 428
      .jmp 424,   -- 429
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 430
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 431
      .br (.lt (.var "oldfd") (.var "n")) 435,   -- 432
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 433
      .jmp 436,   -- 434
      .assign "f" (.sym "NULL" 0),   -- 435
      .br (.eq (.var "f") (.sym "NULL" 0)) 440,   -- 436
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 437
      .jmp 505,   -- 438
      .jmp 440,   -- 439
      .br (.lt (.var "newfd") (.var "n")) 442,   -- 440
      .jmp 481,   -- 441
      .assign "gr" (.lit 0),   -- 442
      .choose "ns" (.lit 5),   -- 443
      .br (.ne (.var "ns") (.lit 0)) 457,   -- 444
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 445
      .br (.eq (.var "sk") (.lit 0)) 455,   -- 446
      .assign "j" (.lit 0),   -- 447
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 454,   -- 448
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 449
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 450
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 451
      .assign "j" (.add (.var "j") (.lit 1)),   -- 452
      .jmp 448,   -- 453
      .jmp 456,   -- 454
      .assign "ns" (.lit 0),   -- 455
      .jmp 457,   -- 456
      .br (.ne (.var "ns") (.sym "NULL" 0)) 474,   -- 457
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 458
      .assign "j" (.lit 0),   -- 459
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 469,   -- 460
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 461
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 462
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 463
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 464
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 465
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 466
      .assign "j" (.add (.var "j") (.lit 1)),   -- 467
      .jmp 460,   -- 468
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 469
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 470
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 471
      .assign "gr" (.lit 1),   -- 472
      .jmp 474,   -- 473
      .br (.eq (.var "gr") (.lit 0)) 479,   -- 474
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 475
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 476
      .jmp 505,   -- 477
      .jmp 479,   -- 478
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 479
      .assign "n" (.sym "FD_MAX" 1024),   -- 480
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 481
      .br (.ne (.var "rv") (.lit 0)) 487,   -- 482
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 483
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 484
      .jmp 505,   -- 485
      .jmp 487,   -- 486
      .load "of" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 487
      .br (.ne (.var "of") (.var "f")) 492,   -- 488
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 489
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 490
      .jmp 493,   -- 491
      .assign "of" (.sym "NULL" 0),   -- 492
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 493
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 494
      .br (.ne (.var "of") (.sym "NULL" 0)) 503,   -- 495
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 496
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 497
      .br (.ne (.var "sn") (.var "ov")) 502,   -- 498
      .assign "ov" (.var "sn"),   -- 499
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 500
      .jmp 498,   -- 501
      .jmp 503,   -- 502
      .assign "r" (.var "newfd"),   -- 503
      .jmp 505,   -- 504
      .assign "cr" (.var "r"),   -- 505
      .assign "g_" (.lit 0),   -- 506
      .jmp 508,   -- 507
      .jmp 762,   -- 508
      .br (.eq (.var "kind") (.lit 3)) 619,   -- 509
      .choose "xo" (.lit 1025),   -- 510
      .choose "xn" (.lit 1025),   -- 511
      .choose "flags" (.lit 524289),   -- 512
      .br (.ne (.var "tab") (.lit 0)) 618,   -- 513
      .assign "dt" (.var "tab"),   -- 514
      .br (.eq (.var "dt") (.sym "NULL" 0)) 518,   -- 515
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 516
      .jmp 617,   -- 517
      .br (.eq (.var "xo") (.var "xn")) 521,   -- 518
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 519
      .jmp 617,   -- 520
      .br (.and (.ne (.var "flags") (.lit 0)) (.ne (.var "flags") (.sym "O_CLOEXEC" 524288))) 524,   -- 521
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 522
      .jmp 617,   -- 523
      .assign "op" (.lit 8),   -- 524
      .assign "fdt" (.var "tab"),   -- 525
      .assign "oldfd" (.var "xo"),   -- 526
      .assign "newfd" (.var "xn"),   -- 527
      .choose "cloexec" (.lit 2),   -- 528
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 529
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 615,   -- 530
      .assign "l" (.var "fdt"),   -- 531
      .assign "me" .cpu,   -- 532
      .load "self" (Ref.at "current" (.var "me")),   -- 533
      .br .tt 540,   -- 534
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 535
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 539,   -- 536
      .jmp 540,   -- 537
      .jmp 539,   -- 538
      .jmp 534,   -- 539
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 540
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 541
      .br (.lt (.var "oldfd") (.var "n")) 545,   -- 542
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 543
      .jmp 546,   -- 544
      .assign "f" (.sym "NULL" 0),   -- 545
      .br (.eq (.var "f") (.sym "NULL" 0)) 550,   -- 546
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 547
      .jmp 615,   -- 548
      .jmp 550,   -- 549
      .br (.lt (.var "newfd") (.var "n")) 552,   -- 550
      .jmp 591,   -- 551
      .assign "gr" (.lit 0),   -- 552
      .choose "ns" (.lit 5),   -- 553
      .br (.ne (.var "ns") (.lit 0)) 567,   -- 554
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 555
      .br (.eq (.var "sk") (.lit 0)) 565,   -- 556
      .assign "j" (.lit 0),   -- 557
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 564,   -- 558
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 559
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 560
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 561
      .assign "j" (.add (.var "j") (.lit 1)),   -- 562
      .jmp 558,   -- 563
      .jmp 566,   -- 564
      .assign "ns" (.lit 0),   -- 565
      .jmp 567,   -- 566
      .br (.ne (.var "ns") (.sym "NULL" 0)) 584,   -- 567
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 568
      .assign "j" (.lit 0),   -- 569
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 579,   -- 570
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 571
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 572
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 573
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 574
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 575
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 576
      .assign "j" (.add (.var "j") (.lit 1)),   -- 577
      .jmp 570,   -- 578
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 579
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 580
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 581
      .assign "gr" (.lit 1),   -- 582
      .jmp 584,   -- 583
      .br (.eq (.var "gr") (.lit 0)) 589,   -- 584
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 585
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 586
      .jmp 615,   -- 587
      .jmp 589,   -- 588
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 589
      .assign "n" (.sym "FD_MAX" 1024),   -- 590
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 591
      .br (.ne (.var "rv") (.lit 0)) 597,   -- 592
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 593
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 594
      .jmp 615,   -- 595
      .jmp 597,   -- 596
      .load "of" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 597
      .br (.ne (.var "of") (.var "f")) 602,   -- 598
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 599
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 600
      .jmp 603,   -- 601
      .assign "of" (.sym "NULL" 0),   -- 602
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 603
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 604
      .br (.ne (.var "of") (.sym "NULL" 0)) 613,   -- 605
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 606
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 607
      .br (.ne (.var "sn") (.var "ov")) 612,   -- 608
      .assign "ov" (.var "sn"),   -- 609
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 610
      .jmp 608,   -- 611
      .jmp 613,   -- 612
      .assign "r" (.var "newfd"),   -- 613
      .jmp 615,   -- 614
      .assign "cr" (.var "r"),   -- 615
      .assign "g_" (.lit 0),   -- 616
      .jmp 618,   -- 617
      .jmp 762,   -- 618
      .br (.ne (.var "tab") (.lit 0)) 762,   -- 619
      .prim "(void)mode",   -- 620
      .assign "ot" (.var "tab"),   -- 621
      .br (.eq (.var "ot") (.sym "NULL" 0)) 625,   -- 622
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 623
      .jmp 761,   -- 624
      .choose "v" (.lit 2),   -- 625
      .choose "cr" (.lit 18446744073709551616),   -- 626
      .br (.ne (.var "v") (.sym "NULL" 0)) 755,   -- 627
      .choose "cok" (.lit 2),   -- 628
      .br (.ne (.var "cok") (.lit 0)) 634,   -- 629
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 630
      .assign "vputv" (.var "v"),   -- 631
      .assign "cr" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 632
      .jmp 754,   -- 633
      .choose "cok" (.lit 2),   -- 634
      .br (.ne (.var "cok") (.lit 0)) 640,   -- 635
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 636
      .assign "vputv" (.var "v"),   -- 637
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 638
      .jmp 754,   -- 639
      .choose "cok" (.lit 2),   -- 640
      .br (.ne (.var "cok") (.lit 0)) 646,   -- 641
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 642
      .assign "vputv" (.var "v"),   -- 643
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 644
      .jmp 754,   -- 645
      .choose "cok" (.lit 2),   -- 646
      .br (.ne (.var "cok") (.lit 0)) 652,   -- 647
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 648
      .assign "vputv" (.var "v"),   -- 649
      .assign "cr" (.sym "ERR(EISDIR)" 18446744073709551595),   -- 650
      .jmp 754,   -- 651
      .assign "ff" (.sym "NULL" 0),   -- 652
      .assign "op" (.lit 5),   -- 653
      .choose "nf" (.lit 3),   -- 654
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 655
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 656
      .assign "cr" (.mul (.sym "ERR(ENFILE)" 18446744073709551593) (.sub (.lit 1) (.sub (.lit 1) (.var "ok")))),   -- 657
      .br (.eq (.var "ok") (.lit 0)) 661,   -- 658
      .assign "ff" (.var "nf"),   -- 659
      .jmp 661,   -- 660
      .assign "vputs" (.add (.var "vputs") (.lit 1)),   -- 661
      .assign "vputv" (.var "v"),   -- 662
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 754,   -- 663
      .assign "fdt" (.var "tab"),   -- 664
      .assign "f" (.var "nf"),   -- 665
      .choose "cloexec" (.lit 2),   -- 666
      .choose "minfd" (.lit 1025),   -- 667
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 668
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 737,   -- 669
      .assign "l" (.var "fdt"),   -- 670
      .assign "me" .cpu,   -- 671
      .load "self" (Ref.at "current" (.var "me")),   -- 672
      .br .tt 679,   -- 673
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 674
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 678,   -- 675
      .jmp 679,   -- 676
      .jmp 678,   -- 677
      .jmp 673,   -- 678
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 679
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 680
      .assign "i" (.var "minfd"),   -- 681
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 735,   -- 682
      .br (.lt (.var "i") (.var "n")) 695,   -- 683
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 684
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 685
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 693,   -- 686
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 687
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 688
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 689
      .assign "r" (.var "i"),   -- 690
      .jmp 738,   -- 691
      .jmp 693,   -- 692
      .assign "i" (.add (.var "i") (.lit 1)),   -- 693
      .jmp 734,   -- 694
      .assign "gr" (.lit 0),   -- 695
      .choose "ns" (.lit 5),   -- 696
      .br (.ne (.var "ns") (.lit 0)) 710,   -- 697
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 698
      .br (.eq (.var "sk") (.lit 0)) 708,   -- 699
      .assign "j" (.lit 0),   -- 700
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 707,   -- 701
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 702
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 703
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 704
      .assign "j" (.add (.var "j") (.lit 1)),   -- 705
      .jmp 701,   -- 706
      .jmp 709,   -- 707
      .assign "ns" (.lit 0),   -- 708
      .jmp 710,   -- 709
      .br (.ne (.var "ns") (.sym "NULL" 0)) 727,   -- 710
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 711
      .assign "j" (.lit 0),   -- 712
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 722,   -- 713
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 714
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 715
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 716
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 717
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 718
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 719
      .assign "j" (.add (.var "j") (.lit 1)),   -- 720
      .jmp 713,   -- 721
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 722
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 723
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 724
      .assign "gr" (.lit 1),   -- 725
      .jmp 727,   -- 726
      .br (.eq (.var "gr") (.lit 0)) 732,   -- 727
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 728
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 729
      .jmp 738,   -- 730
      .jmp 732,   -- 731
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 732
      .assign "n" (.sym "FD_MAX" 1024),   -- 733
      .jmp 682,   -- 734
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 735
      .jmp 738,   -- 736
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 737
      .assign "cr" (.var "r"),   -- 738
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 753,   -- 739
      .assign "pf" (.var "f"),   -- 740
      .assign "g_" (.lit 0),   -- 741
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 742
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 743
      .br (.ne (.var "sn") (.var "ov")) 748,   -- 744
      .assign "ov" (.var "sn"),   -- 745
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 746
      .jmp 744,   -- 747
      .assign "pf" (.lit 0),   -- 748
      .assign "g_" (.lit 0),   -- 749
      .assign "g_" (.lit 0),   -- 750
      .assign "g_" (.lit 0),   -- 751
      .jmp 753,   -- 752
      .jmp 754,   -- 753
      .jmp 761,   -- 754
      .br (.eq (.var "cr") (.sym "ERR(ENOENT)" 18446744073709551614)) 761,   -- 755
      .choose "cok" (.lit 2),   -- 756
      .br (.ne (.var "cok") (.lit 0)) 760,   -- 757
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 758
      .jmp 760,   -- 759
      .jmp 761,   -- 760
      .jmp 762,   -- 761
      .choose "again" (.lit 2),   -- 762
      .jmp 4,   -- 763
      .choose "op" (.lit 13),   -- 764
      .br (.eq (.var "op") (.lit 0)) 800,   -- 765
      .br (.eq (.var "tab") (.lit 0)) 799,   -- 766
      .assign "nt" (.lit 0),   -- 767
      .choose "ns" (.lit 5),   -- 768
      .br (.ne (.var "ns") (.lit 0)) 782,   -- 769
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 770
      .br (.eq (.var "sk") (.lit 0)) 780,   -- 771
      .assign "j" (.lit 0),   -- 772
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 779,   -- 773
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 774
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 775
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 776
      .assign "j" (.add (.var "j") (.lit 1)),   -- 777
      .jmp 773,   -- 778
      .jmp 781,   -- 779
      .assign "ns" (.lit 0),   -- 780
      .jmp 782,   -- 781
      .br (.ne (.var "ns") (.lit 0)) 797,   -- 782
      .choose "nt" (.lit 4),   -- 783
      .br (.ne (.var "nt") (.lit 0)) 793,   -- 784
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 785
      .br (.eq (.var "ok") (.lit 0)) 791,   -- 786
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 787
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 788
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 789
      .jmp 792,   -- 790
      .assign "nt" (.lit 0),   -- 791
      .jmp 793,   -- 792
      .br (.eq (.var "nt") (.lit 0)) 796,   -- 793
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 794
      .jmp 796,   -- 795
      .jmp 797,   -- 796
      .assign "tab" (.var "nt"),   -- 797
      .jmp 799,   -- 798
      .jmp 1459,   -- 799
      .br (.eq (.var "op") (.lit 1)) 901,   -- 800
      .br (.ne (.var "tab") (.lit 0)) 900,   -- 801
      .assign "src" (.var "tab"),   -- 802
      .assign "l" (.var "src"),   -- 803
      .assign "me" .cpu,   -- 804
      .load "self" (Ref.at "current" (.var "me")),   -- 805
      .br .tt 812,   -- 806
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 807
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 811,   -- 808
      .jmp 812,   -- 809
      .jmp 811,   -- 810
      .jmp 806,   -- 811
      .load "sl" (Ref.at "stor" (.var "src")),   -- 812
      .load "n" (Ref.at "cap" (.var "src")),   -- 813
      .br (.lt (.sym "FD_SMALL" 64) (.var "n")) 846,   -- 814
      .assign "nt" (.lit 0),   -- 815
      .choose "ns" (.lit 5),   -- 816
      .br (.ne (.var "ns") (.lit 0)) 830,   -- 817
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 818
      .br (.eq (.var "sk") (.lit 0)) 828,   -- 819
      .assign "j" (.lit 0),   -- 820
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 827,   -- 821
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 822
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 823
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 824
      .assign "j" (.add (.var "j") (.lit 1)),   -- 825
      .jmp 821,   -- 826
      .jmp 829,   -- 827
      .assign "ns" (.lit 0),   -- 828
      .jmp 830,   -- 829
      .br (.ne (.var "ns") (.lit 0)) 845,   -- 830
      .choose "nt" (.lit 4),   -- 831
      .br (.ne (.var "nt") (.lit 0)) 841,   -- 832
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 833
      .br (.eq (.var "ok") (.lit 0)) 839,   -- 834
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_MAX" 1024),   -- 835
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 836
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 837
      .jmp 840,   -- 838
      .assign "nt" (.lit 0),   -- 839
      .jmp 841,   -- 840
      .br (.eq (.var "nt") (.lit 0)) 844,   -- 841
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 842
      .jmp 844,   -- 843
      .jmp 845,   -- 844
      .jmp 876,   -- 845
      .assign "nt" (.lit 0),   -- 846
      .choose "ns" (.lit 5),   -- 847
      .br (.ne (.var "ns") (.lit 0)) 861,   -- 848
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 849
      .br (.eq (.var "sk") (.lit 0)) 859,   -- 850
      .assign "j" (.lit 0),   -- 851
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 858,   -- 852
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 853
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 854
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 855
      .assign "j" (.add (.var "j") (.lit 1)),   -- 856
      .jmp 852,   -- 857
      .jmp 860,   -- 858
      .assign "ns" (.lit 0),   -- 859
      .jmp 861,   -- 860
      .br (.ne (.var "ns") (.lit 0)) 876,   -- 861
      .choose "nt" (.lit 4),   -- 862
      .br (.ne (.var "nt") (.lit 0)) 872,   -- 863
      .cas "ok" (Ref.at "tlive" (.var "nt")) (.lit 0) (.lit 1),   -- 864
      .br (.eq (.var "ok") (.lit 0)) 870,   -- 865
      .store (Ref.at "cap" (.var "nt")) (.sym "FD_SMALL" 64),   -- 866
      .store (Ref.at "stor" (.var "nt")) (.var "ns"),   -- 867
      .store (Ref.at "refs" (.var "nt")) (.lit 1),   -- 868
      .jmp 871,   -- 869
      .assign "nt" (.lit 0),   -- 870
      .jmp 872,   -- 871
      .br (.eq (.var "nt") (.lit 0)) 875,   -- 872
      .xchg "_" (Ref.at "slive" (.var "ns")) (.lit 0),   -- 873
      .jmp 875,   -- 874
      .jmp 876,   -- 875
      .br (.eq (.var "nt") (.sym "NULL" 0)) 880,   -- 876
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 877
      .jmp 893,   -- 878
      .jmp 880,   -- 879
      .load "nsl" (Ref.at "stor" (.var "nt")),   -- 880
      .assign "i" (.lit 0),   -- 881
      .br (.lt (.var "i") (.var "n")) 892,   -- 882
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 883
      .br (.ne (.var "f") (.sym "NULL" 0)) 888,   -- 884
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 885
      .store (Ref.at "pslot" (.add (.mul (.var "nsl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 886
      .jmp 888,   -- 887
      .load "e" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 888
      .store (Ref.at "pclx" (.add (.mul (.var "nsl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "e"),   -- 889
      .assign "i" (.add (.var "i") (.lit 1)),   -- 890
      .jmp 882,   -- 891
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 892
      .br (.ne (.var "nt") (.lit 0)) 899,   -- 893
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "nt"),   -- 894
      .br (.ne (.var "bx") (.lit 0)) 898,   -- 895
      .assign "pt" (.var "nt"),   -- 896
      .jmp 898,   -- 897
      .jmp 899,   -- 898
      .jmp 900,   -- 899
      .jmp 1459,   -- 900
      .br (.eq (.var "op") (.lit 2)) 911,   -- 901
      .br (.ne (.var "tab") (.lit 0)) 910,   -- 902
      .assign "fdt" (.var "tab"),   -- 903
      .fetchAdd "_" (Ref.at "refs" (.var "fdt")) (.lit 1),   -- 904
      .cas "bx" (Ref.scalar "box") (.lit 0) (.var "tab"),   -- 905
      .br (.ne (.var "bx") (.lit 0)) 909,   -- 906
      .assign "pt" (.var "tab"),   -- 907
      .jmp 909,   -- 908
      .jmp 910,   -- 909
      .jmp 1459,   -- 910
      .br (.eq (.var "op") (.lit 3)) 916,   -- 911
      .br (.eq (.var "tab") (.lit 0)) 915,   -- 912
      .xchg "tab" (Ref.scalar "box") (.lit 0),   -- 913
      .jmp 915,   -- 914
      .jmp 1459,   -- 915
      .br (.eq (.var "op") (.lit 4)) 922,   -- 916
      .br (.ne (.var "tab") (.lit 0)) 921,   -- 917
      .assign "pt" (.var "tab"),   -- 918
      .assign "tab" (.lit 0),   -- 919
      .jmp 921,   -- 920
      .jmp 1459,   -- 921
      .br (.eq (.var "op") (.lit 5)) 1008,   -- 922
      .br (.ne (.var "tab") (.lit 0)) 1007,   -- 923
      .choose "nf" (.lit 3),   -- 924
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 925
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 926
      .br (.eq (.var "ok") (.lit 0)) 1006,   -- 927
      .assign "fdt" (.var "tab"),   -- 928
      .assign "f" (.var "nf"),   -- 929
      .choose "cloexec" (.lit 2),   -- 930
      .choose "minfd" (.lit 1025),   -- 931
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 932
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1001,   -- 933
      .assign "l" (.var "fdt"),   -- 934
      .assign "me" .cpu,   -- 935
      .load "self" (Ref.at "current" (.var "me")),   -- 936
      .br .tt 943,   -- 937
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 938
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 942,   -- 939
      .jmp 943,   -- 940
      .jmp 942,   -- 941
      .jmp 937,   -- 942
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 943
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 944
      .assign "i" (.var "minfd"),   -- 945
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 999,   -- 946
      .br (.lt (.var "i") (.var "n")) 959,   -- 947
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 948
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 949
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 957,   -- 950
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 951
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 952
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 953
      .assign "r" (.var "i"),   -- 954
      .jmp 1002,   -- 955
      .jmp 957,   -- 956
      .assign "i" (.add (.var "i") (.lit 1)),   -- 957
      .jmp 998,   -- 958
      .assign "gr" (.lit 0),   -- 959
      .choose "ns" (.lit 5),   -- 960
      .br (.ne (.var "ns") (.lit 0)) 974,   -- 961
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 962
      .br (.eq (.var "sk") (.lit 0)) 972,   -- 963
      .assign "j" (.lit 0),   -- 964
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 971,   -- 965
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 966
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 967
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 968
      .assign "j" (.add (.var "j") (.lit 1)),   -- 969
      .jmp 965,   -- 970
      .jmp 973,   -- 971
      .assign "ns" (.lit 0),   -- 972
      .jmp 974,   -- 973
      .br (.ne (.var "ns") (.sym "NULL" 0)) 991,   -- 974
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 975
      .assign "j" (.lit 0),   -- 976
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 986,   -- 977
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 978
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 979
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 980
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 981
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 982
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 983
      .assign "j" (.add (.var "j") (.lit 1)),   -- 984
      .jmp 977,   -- 985
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 986
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 987
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 988
      .assign "gr" (.lit 1),   -- 989
      .jmp 991,   -- 990
      .br (.eq (.var "gr") (.lit 0)) 996,   -- 991
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 992
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 993
      .jmp 1002,   -- 994
      .jmp 996,   -- 995
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 996
      .assign "n" (.sym "FD_MAX" 1024),   -- 997
      .jmp 946,   -- 998
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 999
      .jmp 1002,   -- 1000
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1001
      .br (.lt (.var "r") (.sym "FD_MAX" 1024)) 1004,   -- 1002
      .jmp 1005,   -- 1003
      .assign "pf" (.var "f"),   -- 1004
      .jmp 1006,   -- 1005
      .jmp 1007,   -- 1006
      .jmp 1459,   -- 1007
      .br (.eq (.var "op") (.lit 6)) 1036,   -- 1008
      .br (.ne (.var "tab") (.lit 0)) 1035,   -- 1009
      .assign "fdt" (.var "tab"),   -- 1010
      .choose "fd" (.lit 1025),   -- 1011
      .assign "f" (.sym "NULL" 0),   -- 1012
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1033,   -- 1013
      .assign "l" (.var "fdt"),   -- 1014
      .assign "me" .cpu,   -- 1015
      .load "self" (Ref.at "current" (.var "me")),   -- 1016
      .br .tt 1023,   -- 1017
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1018
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1022,   -- 1019
      .jmp 1023,   -- 1020
      .jmp 1022,   -- 1021
      .jmp 1017,   -- 1022
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1023
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1024
      .br (.lt (.var "fd") (.var "n")) 1031,   -- 1025
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1026
      .br (.ne (.var "f") (.sym "NULL" 0)) 1030,   -- 1027
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1028
      .jmp 1030,   -- 1029
      .jmp 1031,   -- 1030
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1031
      .jmp 1033,   -- 1032
      .assign "pf" (.var "f"),   -- 1033
      .jmp 1035,   -- 1034
      .jmp 1459,   -- 1035
      .br (.eq (.var "op") (.lit 7)) 1072,   -- 1036
      .br (.ne (.var "tab") (.lit 0)) 1071,   -- 1037
      .assign "fdt" (.var "tab"),   -- 1038
      .choose "fd" (.lit 1025),   -- 1039
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1040
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1070,   -- 1041
      .assign "l" (.var "fdt"),   -- 1042
      .assign "me" .cpu,   -- 1043
      .load "self" (Ref.at "current" (.var "me")),   -- 1044
      .br .tt 1051,   -- 1045
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1046
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1050,   -- 1047
      .jmp 1051,   -- 1048
      .jmp 1050,   -- 1049
      .jmp 1045,   -- 1050
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1051
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1052
      .br (.lt (.var "fd") (.var "n")) 1058,   -- 1053
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1054
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.sym "NULL" 0),   -- 1055
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1056
      .jmp 1059,   -- 1057
      .assign "f" (.sym "NULL" 0),   -- 1058
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1059
      .br (.ne (.var "f") (.sym "NULL" 0)) 1069,   -- 1060
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1061
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1062
      .br (.ne (.var "sn") (.var "ov")) 1067,   -- 1063
      .assign "ov" (.var "sn"),   -- 1064
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1065
      .jmp 1063,   -- 1066
      .assign "r" (.lit 0),   -- 1067
      .jmp 1069,   -- 1068
      .jmp 1070,   -- 1069
      .jmp 1071,   -- 1070
      .jmp 1459,   -- 1071
      .br (.eq (.var "op") (.lit 8)) 1166,   -- 1072
      .br (.ne (.var "tab") (.lit 0)) 1165,   -- 1073
      .assign "fdt" (.var "tab"),   -- 1074
      .choose "oldfd" (.lit 1025),   -- 1075
      .choose "newfd" (.lit 1025),   -- 1076
      .choose "cloexec" (.lit 2),   -- 1077
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1078
      .br (.and (.lt (.var "oldfd") (.sym "FD_MAX" 1024)) (.lt (.var "newfd") (.sym "FD_MAX" 1024))) 1164,   -- 1079
      .assign "l" (.var "fdt"),   -- 1080
      .assign "me" .cpu,   -- 1081
      .load "self" (Ref.at "current" (.var "me")),   -- 1082
      .br .tt 1089,   -- 1083
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1084
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1088,   -- 1085
      .jmp 1089,   -- 1086
      .jmp 1088,   -- 1087
      .jmp 1083,   -- 1088
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1089
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1090
      .br (.lt (.var "oldfd") (.var "n")) 1094,   -- 1091
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "oldfd"))),   -- 1092
      .jmp 1095,   -- 1093
      .assign "f" (.sym "NULL" 0),   -- 1094
      .br (.eq (.var "f") (.sym "NULL" 0)) 1099,   -- 1095
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1096
      .jmp 1164,   -- 1097
      .jmp 1099,   -- 1098
      .br (.lt (.var "newfd") (.var "n")) 1101,   -- 1099
      .jmp 1140,   -- 1100
      .assign "gr" (.lit 0),   -- 1101
      .choose "ns" (.lit 5),   -- 1102
      .br (.ne (.var "ns") (.lit 0)) 1116,   -- 1103
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1104
      .br (.eq (.var "sk") (.lit 0)) 1114,   -- 1105
      .assign "j" (.lit 0),   -- 1106
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1113,   -- 1107
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1108
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1109
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1110
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1111
      .jmp 1107,   -- 1112
      .jmp 1115,   -- 1113
      .assign "ns" (.lit 0),   -- 1114
      .jmp 1116,   -- 1115
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1133,   -- 1116
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1117
      .assign "j" (.lit 0),   -- 1118
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1128,   -- 1119
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1120
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1121
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1122
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1123
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1124
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1125
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1126
      .jmp 1119,   -- 1127
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1128
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1129
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1130
      .assign "gr" (.lit 1),   -- 1131
      .jmp 1133,   -- 1132
      .br (.eq (.var "gr") (.lit 0)) 1138,   -- 1133
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1134
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1135
      .jmp 1164,   -- 1136
      .jmp 1138,   -- 1137
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1138
      .assign "n" (.sym "FD_MAX" 1024),   -- 1139
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1140
      .br (.ne (.var "rv") (.lit 0)) 1146,   -- 1141
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1142
      .assign "r" (.sym "ERR(EBUSY)" 18446744073709551600),   -- 1143
      .jmp 1164,   -- 1144
      .jmp 1146,   -- 1145
      .load "of" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))),   -- 1146
      .br (.ne (.var "of") (.var "f")) 1151,   -- 1147
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1148
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "f"),   -- 1149
      .jmp 1152,   -- 1150
      .assign "of" (.sym "NULL" 0),   -- 1151
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "newfd"))) (.var "cloexec"),   -- 1152
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1153
      .br (.ne (.var "of") (.sym "NULL" 0)) 1162,   -- 1154
      .load "ov" (Ref.at "fcnt" (.var "of")),   -- 1155
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1156
      .br (.ne (.var "sn") (.var "ov")) 1161,   -- 1157
      .assign "ov" (.var "sn"),   -- 1158
      .cas "sn" (Ref.at "fcnt" (.var "of")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1159
      .jmp 1157,   -- 1160
      .jmp 1162,   -- 1161
      .assign "r" (.var "newfd"),   -- 1162
      .jmp 1164,   -- 1163
      .jmp 1165,   -- 1164
      .jmp 1459,   -- 1165
      .br (.eq (.var "op") (.lit 9)) 1193,   -- 1166
      .br (.ne (.var "tab") (.lit 0)) 1192,   -- 1167
      .assign "fdt" (.var "tab"),   -- 1168
      .choose "fd" (.lit 1025),   -- 1169
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1170
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1191,   -- 1171
      .assign "l" (.var "fdt"),   -- 1172
      .assign "me" .cpu,   -- 1173
      .load "self" (Ref.at "current" (.var "me")),   -- 1174
      .br .tt 1181,   -- 1175
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1176
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1180,   -- 1177
      .jmp 1181,   -- 1178
      .jmp 1180,   -- 1179
      .jmp 1175,   -- 1180
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1181
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1182
      .br (.lt (.var "fd") (.var "n")) 1189,   -- 1183
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1184
      .br (.ne (.var "f") (.sym "NULL" 0)) 1188,   -- 1185
      .load "r" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1186
      .jmp 1188,   -- 1187
      .jmp 1189,   -- 1188
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1189
      .jmp 1191,   -- 1190
      .jmp 1192,   -- 1191
      .jmp 1459,   -- 1192
      .br (.eq (.var "op") (.lit 10)) 1222,   -- 1193
      .br (.ne (.var "tab") (.lit 0)) 1221,   -- 1194
      .assign "fdt" (.var "tab"),   -- 1195
      .choose "fd" (.lit 1025),   -- 1196
      .choose "on" (.lit 2),   -- 1197
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1198
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1220,   -- 1199
      .assign "l" (.var "fdt"),   -- 1200
      .assign "me" .cpu,   -- 1201
      .load "self" (Ref.at "current" (.var "me")),   -- 1202
      .br .tt 1209,   -- 1203
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1204
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1208,   -- 1205
      .jmp 1209,   -- 1206
      .jmp 1208,   -- 1207
      .jmp 1203,   -- 1208
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1209
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1210
      .br (.lt (.var "fd") (.var "n")) 1218,   -- 1211
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1212
      .br (.ne (.var "f") (.sym "NULL" 0)) 1217,   -- 1213
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 1214
      .assign "r" (.lit 0),   -- 1215
      .jmp 1217,   -- 1216
      .jmp 1218,   -- 1217
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1218
      .jmp 1220,   -- 1219
      .jmp 1221,   -- 1220
      .jmp 1459,   -- 1221
      .br (.eq (.var "op") (.lit 11)) 1419,   -- 1222
      .br (.ne (.var "tab") (.lit 0)) 1418,   -- 1223
      .assign "fdt" (.var "tab"),   -- 1224
      .assign "rb" (.sym "FD_MAX" 1024),   -- 1225
      .choose "minfd" (.lit 1025),   -- 1226
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1227
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1295,   -- 1228
      .assign "l" (.var "fdt"),   -- 1229
      .assign "me" .cpu,   -- 1230
      .load "self" (Ref.at "current" (.var "me")),   -- 1231
      .br .tt 1238,   -- 1232
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1233
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1237,   -- 1234
      .jmp 1238,   -- 1235
      .jmp 1237,   -- 1236
      .jmp 1232,   -- 1237
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1238
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1239
      .assign "i" (.var "minfd"),   -- 1240
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1293,   -- 1241
      .br (.lt (.var "i") (.var "n")) 1253,   -- 1242
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1243
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1244
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1251,   -- 1245
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1246
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1247
      .assign "r" (.var "i"),   -- 1248
      .jmp 1296,   -- 1249
      .jmp 1251,   -- 1250
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1251
      .jmp 1292,   -- 1252
      .assign "gr" (.lit 0),   -- 1253
      .choose "ns" (.lit 5),   -- 1254
      .br (.ne (.var "ns") (.lit 0)) 1268,   -- 1255
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1256
      .br (.eq (.var "sk") (.lit 0)) 1266,   -- 1257
      .assign "j" (.lit 0),   -- 1258
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1265,   -- 1259
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1260
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1261
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1262
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1263
      .jmp 1259,   -- 1264
      .jmp 1267,   -- 1265
      .assign "ns" (.lit 0),   -- 1266
      .jmp 1268,   -- 1267
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1285,   -- 1268
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1269
      .assign "j" (.lit 0),   -- 1270
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1280,   -- 1271
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1272
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1273
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1274
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1275
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1276
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1277
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1278
      .jmp 1271,   -- 1279
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1280
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1281
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1282
      .assign "gr" (.lit 1),   -- 1283
      .jmp 1285,   -- 1284
      .br (.eq (.var "gr") (.lit 0)) 1290,   -- 1285
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1286
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1287
      .jmp 1296,   -- 1288
      .jmp 1290,   -- 1289
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1290
      .assign "n" (.sym "FD_MAX" 1024),   -- 1291
      .jmp 1241,   -- 1292
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1293
      .jmp 1296,   -- 1294
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1295
      .assign "ra" (.var "r"),   -- 1296
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 1417,   -- 1297
      .choose "two" (.lit 2),   -- 1298
      .br (.ne (.var "two") (.lit 0)) 1372,   -- 1299
      .choose "minfd" (.lit 1025),   -- 1300
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1301
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1369,   -- 1302
      .assign "l" (.var "fdt"),   -- 1303
      .assign "me" .cpu,   -- 1304
      .load "self" (Ref.at "current" (.var "me")),   -- 1305
      .br .tt 1312,   -- 1306
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1307
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1311,   -- 1308
      .jmp 1312,   -- 1309
      .jmp 1311,   -- 1310
      .jmp 1306,   -- 1311
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1312
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1313
      .assign "i" (.var "minfd"),   -- 1314
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1367,   -- 1315
      .br (.lt (.var "i") (.var "n")) 1327,   -- 1316
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1317
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1318
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1325,   -- 1319
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1320
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1321
      .assign "r" (.var "i"),   -- 1322
      .jmp 1370,   -- 1323
      .jmp 1325,   -- 1324
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1325
      .jmp 1366,   -- 1326
      .assign "gr" (.lit 0),   -- 1327
      .choose "ns" (.lit 5),   -- 1328
      .br (.ne (.var "ns") (.lit 0)) 1342,   -- 1329
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1330
      .br (.eq (.var "sk") (.lit 0)) 1340,   -- 1331
      .assign "j" (.lit 0),   -- 1332
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1339,   -- 1333
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1334
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1335
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1336
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1337
      .jmp 1333,   -- 1338
      .jmp 1341,   -- 1339
      .assign "ns" (.lit 0),   -- 1340
      .jmp 1342,   -- 1341
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1359,   -- 1342
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1343
      .assign "j" (.lit 0),   -- 1344
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1354,   -- 1345
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1346
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1347
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1348
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1349
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1350
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1351
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1352
      .jmp 1345,   -- 1353
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1354
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1355
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1356
      .assign "gr" (.lit 1),   -- 1357
      .jmp 1359,   -- 1358
      .br (.eq (.var "gr") (.lit 0)) 1364,   -- 1359
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1360
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1361
      .jmp 1370,   -- 1362
      .jmp 1364,   -- 1363
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1364
      .assign "n" (.sym "FD_MAX" 1024),   -- 1365
      .jmp 1315,   -- 1366
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1367
      .jmp 1370,   -- 1368
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1369
      .assign "rb" (.var "r"),   -- 1370
      .jmp 1372,   -- 1371
      .br (.lt (.var "ra") (.sym "FD_MAX" 1024)) 1416,   -- 1372
      .assign "fd" (.var "ra"),   -- 1373
      .assign "f" (.sym "NULL" 0),   -- 1374
      .choose "go" (.lit 2),   -- 1375
      .br (.ne (.var "go") (.lit 0)) 1384,   -- 1376
      .choose "nf" (.lit 3),   -- 1377
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1378
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1379
      .br (.eq (.var "ok") (.lit 0)) 1383,   -- 1380
      .assign "f" (.var "nf"),   -- 1381
      .jmp 1383,   -- 1382
      .jmp 1384,   -- 1383
      .br (.ne (.var "f") (.sym "NULL" 0)) 1401,   -- 1384
      .choose "cloexec" (.lit 2),   -- 1385
      .assign "l" (.var "fdt"),   -- 1386
      .assign "me" .cpu,   -- 1387
      .load "self" (Ref.at "current" (.var "me")),   -- 1388
      .br .tt 1395,   -- 1389
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1390
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1394,   -- 1391
      .jmp 1395,   -- 1392
      .jmp 1394,   -- 1393
      .jmp 1389,   -- 1394
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1395
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1396
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 1397
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 1398
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1399
      .jmp 1413,   -- 1400
      .assign "l" (.var "fdt"),   -- 1401
      .assign "me" .cpu,   -- 1402
      .load "self" (Ref.at "current" (.var "me")),   -- 1403
      .br .tt 1410,   -- 1404
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1405
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1409,   -- 1406
      .jmp 1410,   -- 1407
      .jmp 1409,   -- 1408
      .jmp 1404,   -- 1409
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1410
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 1411
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1412
      .assign "ra" (.var "rb"),   -- 1413
      .assign "rb" (.sym "FD_MAX" 1024),   -- 1414
      .jmp 1372,   -- 1415
      .jmp 1417,   -- 1416
      .jmp 1418,   -- 1417
      .jmp 1459,   -- 1418
      .br (.ne (.var "tab") (.lit 0)) 1459,   -- 1419
      .assign "fdt" (.var "tab"),   -- 1420
      .assign "i" (.lit 0),   -- 1421
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1458,   -- 1422
      .assign "l" (.var "fdt"),   -- 1423
      .assign "me" .cpu,   -- 1424
      .load "self" (Ref.at "current" (.var "me")),   -- 1425
      .br .tt 1432,   -- 1426
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1427
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1431,   -- 1428
      .jmp 1432,   -- 1429
      .jmp 1431,   -- 1430
      .jmp 1426,   -- 1431
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1432
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1433
      .assign "f" (.sym "NULL" 0),   -- 1434
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "f") (.sym "NULL" 0))) 1445,   -- 1435
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1436
      .load "e" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1437
      .br (.and (.ne (.var "s") (.sym "NULL" 0)) (.ne (.var "e") (.lit 0))) 1443,   -- 1438
      .assign "f" (.var "s"),   -- 1439
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 1440
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 1441
      .jmp 1443,   -- 1442
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1443
      .jmp 1435,   -- 1444
      .br (.lt (.var "i") (.var "n")) 1447,   -- 1445
      .jmp 1448,   -- 1446
      .assign "i" (.sym "FD_MAX" 1024),   -- 1447
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1448
      .br (.ne (.var "f") (.sym "NULL" 0)) 1457,   -- 1449
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1450
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1451
      .br (.ne (.var "sn") (.var "ov")) 1456,   -- 1452
      .assign "ov" (.var "sn"),   -- 1453
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1454
      .jmp 1452,   -- 1455
      .jmp 1457,   -- 1456
      .jmp 1422,   -- 1457
      .jmp 1459,   -- 1458
      .br (.ne (.var "pt") (.lit 0)) 1492,   -- 1459
      .assign "fdt" (.var "pt"),   -- 1460
      .load "ov" (Ref.at "refs" (.var "fdt")),   -- 1461
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1462
      .br (.ne (.var "sn") (.var "ov")) 1467,   -- 1463
      .assign "ov" (.var "sn"),   -- 1464
      .cas "sn" (Ref.at "refs" (.var "fdt")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1465
      .jmp 1463,   -- 1466
      .br (.ne (.var "ov") (.lit 1)) 1470,   -- 1467
      .jmp 1490,   -- 1468
      .jmp 1470,   -- 1469
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1470
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1471
      .assign "i" (.lit 0),   -- 1472
      .br (.lt (.var "i") (.var "n")) 1487,   -- 1473
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1474
      .br (.ne (.var "f") (.sym "NULL" 0)) 1484,   -- 1475
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.sym "NULL" 0),   -- 1476
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1477
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1478
      .br (.ne (.var "sn") (.var "ov")) 1483,   -- 1479
      .assign "ov" (.var "sn"),   -- 1480
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1481
      .jmp 1479,   -- 1482
      .jmp 1484,   -- 1483
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 0),   -- 1484
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1485
      .jmp 1473,   -- 1486
      .store (Ref.at "stor" (.var "fdt")) (.lit 0),   -- 1487
      .xchg "_" (Ref.at "slive" (.var "sl")) (.lit 0),   -- 1488
      .xchg "_" (Ref.at "tlive" (.var "fdt")) (.lit 0),   -- 1489
      .assign "pt" (.lit 0),   -- 1490
      .jmp 1492,   -- 1491
      .br (.ne (.var "pf") (.lit 0)) 1502,   -- 1492
      .assign "f" (.var "pf"),   -- 1493
      .load "ov" (Ref.at "fcnt" (.var "f")),   -- 1494
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1495
      .br (.ne (.var "sn") (.var "ov")) 1500,   -- 1496
      .assign "ov" (.var "sn"),   -- 1497
      .cas "sn" (Ref.at "fcnt" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1498
      .jmp 1496,   -- 1499
      .assign "pf" (.lit 0),   -- 1500
      .jmp 1502,   -- 1501
      .choose "op" (.lit 16),   -- 1502
      .br (.eq (.var "op") (.lit 13)) 1808,   -- 1503
      .choose "fd" (.lit 1025),   -- 1504
      .choose "cloexec" (.lit 2),   -- 1505
      .choose "minfd" (.lit 1025),   -- 1506
      .choose "on" (.lit 2),   -- 1507
      .choose "kind" (.lit 2),   -- 1508
      .br (.eq (.var "kind") (.lit 0)) 1622,   -- 1509
      .assign "cmd" (.lit 0),   -- 1510
      .assign "fdt" (.var "tab"),   -- 1511
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1515,   -- 1512
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1513
      .jmp 1621,   -- 1514
      .assign "f" (.sym "NULL" 0),   -- 1515
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1536,   -- 1516
      .assign "l" (.var "fdt"),   -- 1517
      .assign "me" .cpu,   -- 1518
      .load "self" (Ref.at "current" (.var "me")),   -- 1519
      .br .tt 1526,   -- 1520
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1521
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1525,   -- 1522
      .jmp 1526,   -- 1523
      .jmp 1525,   -- 1524
      .jmp 1520,   -- 1525
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1526
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1527
      .br (.lt (.var "fd") (.var "n")) 1534,   -- 1528
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1529
      .br (.ne (.var "f") (.sym "NULL" 0)) 1533,   -- 1530
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1531
      .jmp 1533,   -- 1532
      .jmp 1534,   -- 1533
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1534
      .jmp 1536,   -- 1535
      .assign "hf" (.var "f"),   -- 1536
      .br (.eq (.var "hf") (.sym "NULL" 0)) 1540,   -- 1537
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1538
      .jmp 1621,   -- 1539
      .assign "rf" (.lit 0),   -- 1540
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1541
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1610,   -- 1542
      .assign "l" (.var "fdt"),   -- 1543
      .assign "me" .cpu,   -- 1544
      .load "self" (Ref.at "current" (.var "me")),   -- 1545
      .br .tt 1552,   -- 1546
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1547
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1551,   -- 1548
      .jmp 1552,   -- 1549
      .jmp 1551,   -- 1550
      .jmp 1546,   -- 1551
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1552
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1553
      .assign "i" (.var "minfd"),   -- 1554
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1608,   -- 1555
      .br (.lt (.var "i") (.var "n")) 1568,   -- 1556
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1557
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1558
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1566,   -- 1559
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1560
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1561
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1562
      .assign "r" (.var "i"),   -- 1563
      .jmp 1611,   -- 1564
      .jmp 1566,   -- 1565
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1566
      .jmp 1607,   -- 1567
      .assign "gr" (.lit 0),   -- 1568
      .choose "ns" (.lit 5),   -- 1569
      .br (.ne (.var "ns") (.lit 0)) 1583,   -- 1570
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1571
      .br (.eq (.var "sk") (.lit 0)) 1581,   -- 1572
      .assign "j" (.lit 0),   -- 1573
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1580,   -- 1574
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1575
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1576
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1577
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1578
      .jmp 1574,   -- 1579
      .jmp 1582,   -- 1580
      .assign "ns" (.lit 0),   -- 1581
      .jmp 1583,   -- 1582
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1600,   -- 1583
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1584
      .assign "j" (.lit 0),   -- 1585
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1595,   -- 1586
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1587
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1588
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1589
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1590
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1591
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1592
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1593
      .jmp 1586,   -- 1594
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1595
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1596
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1597
      .assign "gr" (.lit 1),   -- 1598
      .jmp 1600,   -- 1599
      .br (.eq (.var "gr") (.lit 0)) 1605,   -- 1600
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1601
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1602
      .jmp 1611,   -- 1603
      .jmp 1605,   -- 1604
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1605
      .assign "n" (.sym "FD_MAX" 1024),   -- 1606
      .jmp 1555,   -- 1607
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1608
      .jmp 1611,   -- 1609
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1610
      .assign "cr" (.var "r"),   -- 1611
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1621,   -- 1612
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1613
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1614
      .br (.ne (.var "sn") (.var "ov")) 1619,   -- 1615
      .assign "ov" (.var "sn"),   -- 1616
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1617
      .jmp 1615,   -- 1618
      .assign "g_" (.lit 0),   -- 1619
      .jmp 1621,   -- 1620
      .jmp 1807,   -- 1621
      .choose "cmd" (.lit 1031),   -- 1622
      .assign "fdt" (.var "tab"),   -- 1623
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1627,   -- 1624
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1625
      .jmp 1807,   -- 1626
      .assign "f" (.sym "NULL" 0),   -- 1627
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1648,   -- 1628
      .assign "l" (.var "fdt"),   -- 1629
      .assign "me" .cpu,   -- 1630
      .load "self" (Ref.at "current" (.var "me")),   -- 1631
      .br .tt 1638,   -- 1632
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1633
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1637,   -- 1634
      .jmp 1638,   -- 1635
      .jmp 1637,   -- 1636
      .jmp 1632,   -- 1637
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1638
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1639
      .br (.lt (.var "fd") (.var "n")) 1646,   -- 1640
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1641
      .br (.ne (.var "f") (.sym "NULL" 0)) 1645,   -- 1642
      .fetchAdd "_" (Ref.at "fcnt" (.var "f")) (.lit 1),   -- 1643
      .jmp 1645,   -- 1644
      .jmp 1646,   -- 1645
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1646
      .jmp 1648,   -- 1647
      .assign "hf" (.var "f"),   -- 1648
      .br (.eq (.var "hf") (.sym "NULL" 0)) 1652,   -- 1649
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1650
      .jmp 1807,   -- 1651
      .choose "rf" (.lit 2),   -- 1652
      .br (.and (.ne (.var "rf") (.lit 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD" 0)) (.and (.ne (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030)) (.and (.ne (.var "cmd") (.sym "F_GETFD" 1)) (.and (.ne (.var "cmd") (.sym "F_SETFD" 2)) (.ne (.var "cmd") (.sym "F_GETFL" 3))))))) 1662,   -- 1653
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1654
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1655
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1656
      .br (.ne (.var "sn") (.var "ov")) 1661,   -- 1657
      .assign "ov" (.var "sn"),   -- 1658
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1659
      .jmp 1657,   -- 1660
      .jmp 1807,   -- 1661
      .br (.or (.eq (.var "cmd") (.sym "F_DUPFD" 0)) (.eq (.var "cmd") (.sym "F_DUPFD_CLOEXEC" 1030))) 1743,   -- 1662
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1663
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1732,   -- 1664
      .assign "l" (.var "fdt"),   -- 1665
      .assign "me" .cpu,   -- 1666
      .load "self" (Ref.at "current" (.var "me")),   -- 1667
      .br .tt 1674,   -- 1668
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1669
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1673,   -- 1670
      .jmp 1674,   -- 1671
      .jmp 1673,   -- 1672
      .jmp 1668,   -- 1673
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1674
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1675
      .assign "i" (.var "minfd"),   -- 1676
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1730,   -- 1677
      .br (.lt (.var "i") (.var "n")) 1690,   -- 1678
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1679
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1680
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1688,   -- 1681
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "f"),   -- 1682
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.var "cloexec"),   -- 1683
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1684
      .assign "r" (.var "i"),   -- 1685
      .jmp 1733,   -- 1686
      .jmp 1688,   -- 1687
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1688
      .jmp 1729,   -- 1689
      .assign "gr" (.lit 0),   -- 1690
      .choose "ns" (.lit 5),   -- 1691
      .br (.ne (.var "ns") (.lit 0)) 1705,   -- 1692
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1693
      .br (.eq (.var "sk") (.lit 0)) 1703,   -- 1694
      .assign "j" (.lit 0),   -- 1695
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1702,   -- 1696
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1697
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1698
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1699
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1700
      .jmp 1696,   -- 1701
      .jmp 1704,   -- 1702
      .assign "ns" (.lit 0),   -- 1703
      .jmp 1705,   -- 1704
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1722,   -- 1705
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1706
      .assign "j" (.lit 0),   -- 1707
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1717,   -- 1708
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1709
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1710
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1711
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1712
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1713
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1714
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1715
      .jmp 1708,   -- 1716
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1717
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1718
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1719
      .assign "gr" (.lit 1),   -- 1720
      .jmp 1722,   -- 1721
      .br (.eq (.var "gr") (.lit 0)) 1727,   -- 1722
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1723
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1724
      .jmp 1733,   -- 1725
      .jmp 1727,   -- 1726
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1727
      .assign "n" (.sym "FD_MAX" 1024),   -- 1728
      .jmp 1677,   -- 1729
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1730
      .jmp 1733,   -- 1731
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1732
      .assign "cr" (.var "r"),   -- 1733
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 1742,   -- 1734
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1735
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1736
      .br (.ne (.var "sn") (.var "ov")) 1741,   -- 1737
      .assign "ov" (.var "sn"),   -- 1738
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1739
      .jmp 1737,   -- 1740
      .jmp 1742,   -- 1741
      .jmp 1807,   -- 1742
      .br (.eq (.var "cmd") (.sym "F_GETFD" 1)) 1767,   -- 1743
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1744
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1765,   -- 1745
      .assign "l" (.var "fdt"),   -- 1746
      .assign "me" .cpu,   -- 1747
      .load "self" (Ref.at "current" (.var "me")),   -- 1748
      .br .tt 1755,   -- 1749
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1750
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1754,   -- 1751
      .jmp 1755,   -- 1752
      .jmp 1754,   -- 1753
      .jmp 1749,   -- 1754
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1755
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1756
      .br (.lt (.var "fd") (.var "n")) 1763,   -- 1757
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1758
      .br (.ne (.var "f") (.sym "NULL" 0)) 1762,   -- 1759
      .load "r" (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1760
      .jmp 1762,   -- 1761
      .jmp 1763,   -- 1762
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1763
      .jmp 1765,   -- 1764
      .assign "cr" (.var "r"),   -- 1765
      .jmp 1801,   -- 1766
      .br (.eq (.var "cmd") (.sym "F_SETFD" 2)) 1792,   -- 1767
      .assign "r" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1768
      .br (.lt (.var "fd") (.sym "FD_MAX" 1024)) 1790,   -- 1769
      .assign "l" (.var "fdt"),   -- 1770
      .assign "me" .cpu,   -- 1771
      .load "self" (Ref.at "current" (.var "me")),   -- 1772
      .br .tt 1779,   -- 1773
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1774
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1778,   -- 1775
      .jmp 1779,   -- 1776
      .jmp 1778,   -- 1777
      .jmp 1773,   -- 1778
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1779
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1780
      .br (.lt (.var "fd") (.var "n")) 1788,   -- 1781
      .load "f" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))),   -- 1782
      .br (.ne (.var "f") (.sym "NULL" 0)) 1787,   -- 1783
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "on"),   -- 1784
      .assign "r" (.lit 0),   -- 1785
      .jmp 1787,   -- 1786
      .jmp 1788,   -- 1787
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1788
      .jmp 1790,   -- 1789
      .assign "cr" (.var "r"),   -- 1790
      .jmp 1801,   -- 1791
      .br (.eq (.var "cmd") (.sym "F_GETFL" 3)) 1795,   -- 1792
      .load "cr" (Ref.at "aflags" (.var "hf")),   -- 1793
      .jmp 1801,   -- 1794
      .br (.eq (.var "cmd") (.sym "F_SETFL" 4)) 1800,   -- 1795
      .assign "sets" (.add (.var "sets") (.lit 1)),   -- 1796
      .assign "setf" (.var "hf"),   -- 1797
      .assign "cr" (.lit 0),   -- 1798
      .jmp 1801,   -- 1799
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1800
      .load "ov" (Ref.at "fcnt" (.var "hf")),   -- 1801
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1802
      .br (.ne (.var "sn") (.var "ov")) 1807,   -- 1803
      .assign "ov" (.var "sn"),   -- 1804
      .cas "sn" (Ref.at "fcnt" (.var "hf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1805
      .jmp 1803,   -- 1806
      .jmp 2136,   -- 1807
      .br (.eq (.var "op") (.lit 14)) 2120,   -- 1808
      .assign "fdt" (.var "tab"),   -- 1809
      .br (.eq (.var "fdt") (.sym "NULL" 0)) 1813,   -- 1810
      .assign "pr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 1811
      .jmp 2031,   -- 1812
      .choose "fl" (.lit 2),   -- 1813
      .br (.eq (.var "fl") (.lit 0)) 1817,   -- 1814
      .assign "pr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1815
      .jmp 2031,   -- 1816
      .choose "nf" (.lit 3),   -- 1817
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1818
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1819
      .br (.eq (.var "ok") (.lit 0)) 1837,   -- 1820
      .assign "fa" (.var "nf"),   -- 1821
      .choose "nf" (.lit 3),   -- 1822
      .assign "nf" (.add (.var "nf") (.lit 1)),   -- 1823
      .cas "ok" (Ref.at "fcnt" (.var "nf")) (.lit 0) (.lit 1),   -- 1824
      .br (.eq (.var "ok") (.lit 0)) 1829,   -- 1825
      .assign "fb" (.var "nf"),   -- 1826
      .assign "pr" (.lit 0),   -- 1827
      .jmp 1836,   -- 1828
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 1829
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1830
      .br (.ne (.var "sn") (.var "ov")) 1835,   -- 1831
      .assign "ov" (.var "sn"),   -- 1832
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1833
      .jmp 1831,   -- 1834
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1835
      .jmp 1838,   -- 1836
      .assign "pr" (.sym "ERR(ENFILE)" 18446744073709551593),   -- 1837
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 2031,   -- 1838
      .assign "minfd" (.lit 0),   -- 1839
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1840
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1908,   -- 1841
      .assign "l" (.var "fdt"),   -- 1842
      .assign "me" .cpu,   -- 1843
      .load "self" (Ref.at "current" (.var "me")),   -- 1844
      .br .tt 1851,   -- 1845
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1846
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1850,   -- 1847
      .jmp 1851,   -- 1848
      .jmp 1850,   -- 1849
      .jmp 1845,   -- 1850
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1851
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1852
      .assign "i" (.var "minfd"),   -- 1853
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1906,   -- 1854
      .br (.lt (.var "i") (.var "n")) 1866,   -- 1855
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1856
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1857
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1864,   -- 1858
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1859
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1860
      .assign "r" (.var "i"),   -- 1861
      .jmp 1909,   -- 1862
      .jmp 1864,   -- 1863
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1864
      .jmp 1905,   -- 1865
      .assign "gr" (.lit 0),   -- 1866
      .choose "ns" (.lit 5),   -- 1867
      .br (.ne (.var "ns") (.lit 0)) 1881,   -- 1868
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1869
      .br (.eq (.var "sk") (.lit 0)) 1879,   -- 1870
      .assign "j" (.lit 0),   -- 1871
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1878,   -- 1872
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1873
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1874
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1875
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1876
      .jmp 1872,   -- 1877
      .jmp 1880,   -- 1878
      .assign "ns" (.lit 0),   -- 1879
      .jmp 1881,   -- 1880
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1898,   -- 1881
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1882
      .assign "j" (.lit 0),   -- 1883
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1893,   -- 1884
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1885
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1886
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1887
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1888
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1889
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1890
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1891
      .jmp 1884,   -- 1892
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1893
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1894
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1895
      .assign "gr" (.lit 1),   -- 1896
      .jmp 1898,   -- 1897
      .br (.eq (.var "gr") (.lit 0)) 1903,   -- 1898
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1899
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1900
      .jmp 1909,   -- 1901
      .jmp 1903,   -- 1902
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1903
      .assign "n" (.sym "FD_MAX" 1024),   -- 1904
      .jmp 1854,   -- 1905
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1906
      .jmp 1909,   -- 1907
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1908
      .assign "ra" (.var "r"),   -- 1909
      .br (.lt (.var "ra") (.sym "ERR_FIRST" 18446744073709547521)) 2017,   -- 1910
      .assign "minfd" (.lit 0),   -- 1911
      .assign "r" (.sym "ERR(EMFILE)" 18446744073709551592),   -- 1912
      .br (.lt (.var "minfd") (.sym "FD_MAX" 1024)) 1980,   -- 1913
      .assign "l" (.var "fdt"),   -- 1914
      .assign "me" .cpu,   -- 1915
      .load "self" (Ref.at "current" (.var "me")),   -- 1916
      .br .tt 1923,   -- 1917
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1918
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1922,   -- 1919
      .jmp 1923,   -- 1920
      .jmp 1922,   -- 1921
      .jmp 1917,   -- 1922
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1923
      .load "n" (Ref.at "cap" (.var "fdt")),   -- 1924
      .assign "i" (.var "minfd"),   -- 1925
      .br (.lt (.var "i") (.sym "FD_MAX" 1024)) 1978,   -- 1926
      .br (.lt (.var "i") (.var "n")) 1938,   -- 1927
      .load "s" (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1928
      .load "rv" (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))),   -- 1929
      .br (.and (.eq (.var "s") (.sym "NULL" 0)) (.eq (.var "rv") (.lit 0))) 1936,   -- 1930
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "i"))) (.lit 1),   -- 1931
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1932
      .assign "r" (.var "i"),   -- 1933
      .jmp 1981,   -- 1934
      .jmp 1936,   -- 1935
      .assign "i" (.add (.var "i") (.lit 1)),   -- 1936
      .jmp 1977,   -- 1937
      .assign "gr" (.lit 0),   -- 1938
      .choose "ns" (.lit 5),   -- 1939
      .br (.ne (.var "ns") (.lit 0)) 1953,   -- 1940
      .cas "sk" (Ref.at "slive" (.var "ns")) (.lit 0) (.lit 1),   -- 1941
      .br (.eq (.var "sk") (.lit 0)) 1951,   -- 1942
      .assign "j" (.lit 0),   -- 1943
      .br (.lt (.var "j") (.sym "FD_MAX" 1024)) 1950,   -- 1944
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1945
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1946
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.lit 0),   -- 1947
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1948
      .jmp 1944,   -- 1949
      .jmp 1952,   -- 1950
      .assign "ns" (.lit 0),   -- 1951
      .jmp 1953,   -- 1952
      .br (.ne (.var "ns") (.sym "NULL" 0)) 1970,   -- 1953
      .load "os" (Ref.at "stor" (.var "fdt")),   -- 1954
      .assign "j" (.lit 0),   -- 1955
      .br (.lt (.var "j") (.sym "FD_SMALL" 64)) 1965,   -- 1956
      .load "gf" (Ref.at "pslot" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1957
      .store (Ref.at "pslot" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gf"),   -- 1958
      .load "ge" (Ref.at "pclx" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1959
      .store (Ref.at "pclx" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "ge"),   -- 1960
      .load "gv" (Ref.at "prsv" (.add (.mul (.var "os") (.sym "FD_MAX" 1024)) (.var "j"))),   -- 1961
      .store (Ref.at "prsv" (.add (.mul (.var "ns") (.sym "FD_MAX" 1024)) (.var "j"))) (.var "gv"),   -- 1962
      .assign "j" (.add (.var "j") (.lit 1)),   -- 1963
      .jmp 1956,   -- 1964
      .store (Ref.at "stor" (.var "fdt")) (.var "ns"),   -- 1965
      .store (Ref.at "cap" (.var "fdt")) (.sym "FD_MAX" 1024),   -- 1966
      .xchg "_" (Ref.at "slive" (.var "os")) (.lit 0),   -- 1967
      .assign "gr" (.lit 1),   -- 1968
      .jmp 1970,   -- 1969
      .br (.eq (.var "gr") (.lit 0)) 1975,   -- 1970
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1971
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 1972
      .jmp 1981,   -- 1973
      .jmp 1975,   -- 1974
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 1975
      .assign "n" (.sym "FD_MAX" 1024),   -- 1976
      .jmp 1926,   -- 1977
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 1978
      .jmp 1981,   -- 1979
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 1980
      .assign "rb" (.var "r"),   -- 1981
      .br (.lt (.var "rb") (.sym "ERR_FIRST" 18446744073709547521)) 1990,   -- 1982
      .assign "kT" (.var "fdt"),   -- 1983
      .assign "kA" (.var "ra"),   -- 1984
      .assign "kB" (.var "rb"),   -- 1985
      .assign "kRd" (.var "fa"),   -- 1986
      .assign "kWr" (.var "fb"),   -- 1987
      .assign "pr" (.lit 0),   -- 1988
      .jmp 2016,   -- 1989
      .assign "fd" (.var "ra"),   -- 1990
      .assign "l" (.var "fdt"),   -- 1991
      .assign "me" .cpu,   -- 1992
      .load "self" (Ref.at "current" (.var "me")),   -- 1993
      .br .tt 2000,   -- 1994
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 1995
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 1999,   -- 1996
      .jmp 2000,   -- 1997
      .jmp 1999,   -- 1998
      .jmp 1994,   -- 1999
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2000
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2001
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2002
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2003
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2004
      .br (.ne (.var "sn") (.var "ov")) 2009,   -- 2005
      .assign "ov" (.var "sn"),   -- 2006
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2007
      .jmp 2005,   -- 2008
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2009
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2010
      .br (.ne (.var "sn") (.var "ov")) 2015,   -- 2011
      .assign "ov" (.var "sn"),   -- 2012
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2013
      .jmp 2011,   -- 2014
      .assign "pr" (.var "rb"),   -- 2015
      .jmp 2030,   -- 2016
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2017
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2018
      .br (.ne (.var "sn") (.var "ov")) 2023,   -- 2019
      .assign "ov" (.var "sn"),   -- 2020
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2021
      .jmp 2019,   -- 2022
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2023
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2024
      .br (.ne (.var "sn") (.var "ov")) 2029,   -- 2025
      .assign "ov" (.var "sn"),   -- 2026
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2027
      .jmp 2025,   -- 2028
      .assign "pr" (.var "ra"),   -- 2029
      .jmp 2031,   -- 2030
      .br (.lt (.var "pr") (.sym "ERR_FIRST" 18446744073709547521)) 2119,   -- 2031
      .choose "go" (.lit 2),   -- 2032
      .br (.ne (.var "go") (.lit 0)) 2079,   -- 2033
      .assign "fdt" (.var "kT"),   -- 2034
      .assign "ra" (.var "kA"),   -- 2035
      .assign "rb" (.var "kB"),   -- 2036
      .assign "fa" (.var "kRd"),   -- 2037
      .assign "fb" (.var "kWr"),   -- 2038
      .assign "fd" (.var "ra"),   -- 2039
      .assign "l" (.var "fdt"),   -- 2040
      .assign "me" .cpu,   -- 2041
      .load "self" (Ref.at "current" (.var "me")),   -- 2042
      .br .tt 2049,   -- 2043
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2044
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2048,   -- 2045
      .jmp 2049,   -- 2046
      .jmp 2048,   -- 2047
      .jmp 2043,   -- 2048
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2049
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2050
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2051
      .assign "fd" (.var "rb"),   -- 2052
      .assign "l" (.var "fdt"),   -- 2053
      .assign "me" .cpu,   -- 2054
      .load "self" (Ref.at "current" (.var "me")),   -- 2055
      .br .tt 2062,   -- 2056
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2057
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2061,   -- 2058
      .jmp 2062,   -- 2059
      .jmp 2061,   -- 2060
      .jmp 2056,   -- 2061
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2062
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2063
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2064
      .load "ov" (Ref.at "fcnt" (.var "fa")),   -- 2065
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2066
      .br (.ne (.var "sn") (.var "ov")) 2071,   -- 2067
      .assign "ov" (.var "sn"),   -- 2068
      .cas "sn" (Ref.at "fcnt" (.var "fa")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2069
      .jmp 2067,   -- 2070
      .load "ov" (Ref.at "fcnt" (.var "fb")),   -- 2071
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2072
      .br (.ne (.var "sn") (.var "ov")) 2077,   -- 2073
      .assign "ov" (.var "sn"),   -- 2074
      .cas "sn" (Ref.at "fcnt" (.var "fb")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2075
      .jmp 2073,   -- 2076
      .assign "pr" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 2077
      .jmp 2118,   -- 2078
      .assign "fdt" (.var "kT"),   -- 2079
      .assign "ra" (.var "kA"),   -- 2080
      .assign "rb" (.var "kB"),   -- 2081
      .assign "fa" (.var "kRd"),   -- 2082
      .assign "fb" (.var "kWr"),   -- 2083
      .assign "fd" (.var "ra"),   -- 2084
      .assign "f" (.var "fa"),   -- 2085
      .choose "cloexec" (.lit 2),   -- 2086
      .assign "l" (.var "fdt"),   -- 2087
      .assign "me" .cpu,   -- 2088
      .load "self" (Ref.at "current" (.var "me")),   -- 2089
      .br .tt 2096,   -- 2090
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2091
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2095,   -- 2092
      .jmp 2096,   -- 2093
      .jmp 2095,   -- 2094
      .jmp 2090,   -- 2095
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2096
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2097
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 2098
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 2099
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2100
      .assign "fd" (.var "rb"),   -- 2101
      .assign "f" (.var "fb"),   -- 2102
      .choose "cloexec" (.lit 2),   -- 2103
      .assign "l" (.var "fdt"),   -- 2104
      .assign "me" .cpu,   -- 2105
      .load "self" (Ref.at "current" (.var "me")),   -- 2106
      .br .tt 2113,   -- 2107
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2108
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2112,   -- 2109
      .jmp 2113,   -- 2110
      .jmp 2112,   -- 2111
      .jmp 2107,   -- 2112
      .load "sl" (Ref.at "stor" (.var "fdt")),   -- 2113
      .store (Ref.at "prsv" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.lit 0),   -- 2114
      .store (Ref.at "pslot" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "f"),   -- 2115
      .store (Ref.at "pclx" (.add (.mul (.var "sl") (.sym "FD_MAX" 1024)) (.var "fd"))) (.var "cloexec"),   -- 2116
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2117
      .jmp 2119,   -- 2118
      .jmp 2136,   -- 2119
      .br (.eq (.var "op") (.lit 15)) 2136,   -- 2120
      .br (.ne (.var "tab") (.lit 0)) 2135,   -- 2121
      .assign "fdt" (.var "tab"),   -- 2122
      .assign "l" (.var "fdt"),   -- 2123
      .assign "me" .cpu,   -- 2124
      .load "self" (Ref.at "current" (.var "me")),   -- 2125
      .br .tt 2132,   -- 2126
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 2127
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 2131,   -- 2128
      .jmp 2132,   -- 2129
      .jmp 2131,   -- 2130
      .jmp 2126,   -- 2131
      .load "r" (Ref.at "cap" (.var "fdt")),   -- 2132
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 2133
      .jmp 2135,   -- 2134
      .jmp 2136,   -- 2135
      .jmp 2   -- 2136
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = 2137 := by decide +kernel

/-- The pc map, printed from `phiAll`. -/
def phiT : List Nat :=
  [0, 1, 2, 3, 3, 3, 3, 3, 248, 249, 250, 251, 251, 251, 252, 253, 254, 255, 256, 257, 258, 259,
   260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 3, 3, 733, 733, 733, 733,
   733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 734, 735,
   736, 737, 738, 739, 740, 741, 2, 3, 251, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261,
   262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 3, 3, 733, 733, 733, 733, 733, 733,
   733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 734, 735, 736, 737,
   738, 739, 740, 741, 2, 3, 251, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263,
   264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 3, 3, 733, 733, 733, 733, 733, 733, 733, 733,
   733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 734, 735, 736, 737, 738, 739,
   740, 741, 2, 3, 251, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265,
   266, 267, 268, 269, 270, 271, 272, 273, 3, 3, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733,
   733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 733, 734, 735, 736, 737, 738, 739, 740, 741,
   2, 3, 251, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267,
   268, 269, 270, 271, 272, 273, 3, 3, 733, 733, 733, 734, 735, 736, 737, 738, 739, 740, 741, 2,
   3, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268,
   269, 270, 271, 272, 273, 3, 3, 733, 733, 733, 733, 733, 733, 733, 734, 735, 736, 737, 738, 739,
   740, 741, 2, 3, 3, 3, 3, 276, 277, 278, 279, 279, 118, 118, 279, 280, 281, 282, 283, 284, 285,
   286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304,
   305, 306, 307, 308, 309, 309, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 249, 250, 251, 252, 253, 254,
   255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273,
   3, 3, 733, 734, 735, 736, 737, 738, 739, 740, 741, 2, 3, 3, 3, 313, 314, 315, 316, 317, 318,
   319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337,
   338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356,
   357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375,
   376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394,
   395, 396, 397, 398, 399, 400, 401, 402, 403, 403, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
   3, 3, 3, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329,
   330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348,
   349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367,
   368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386,
   387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 403, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
   3, 3, 3, 163, 164, 165, 166, 166, 166, 166, 166, 166, 166, 167, 168, 169, 170, 171, 172, 173,
   174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
   193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211,
   212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230,
   231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 241, 243, 244, 733, 734, 735, 736, 737,
   738, 739, 740, 741, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
   14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
   38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
   62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
   86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107,
   108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126,
   127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145,
   146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164,
   165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183,
   184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202,
   203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221,
   222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259,
   260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
   279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297,
   298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316,
   317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335,
   336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354,
   355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373,
   374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392,
   393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411,
   412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430,
   431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449,
   450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468,
   469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487,
   488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506,
   507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525,
   526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544,
   545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563,
   564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582,
   583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601,
   602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620,
   621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639,
   640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658,
   659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677,
   678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696,
   697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715,
   716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734,
   735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 747, 747, 748, 749, 750, 750,
   751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769,
   770, 771, 772, 773, 774, 774, 775, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796,
   797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815,
   816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834,
   835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853,
   854, 855, 855, 856, 857, 858, 859, 860, 861, 862, 863, 921, 747, 748, 749, 750, 750, 751, 752,
   753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771,
   772, 773, 774, 774, 775, 776, 777, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788,
   789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807,
   808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826,
   827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845,
   846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 855, 856, 857, 858, 859, 860, 861, 862, 863,
   864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882,
   883, 884, 885, 886, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900,
   901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 910, 911, 912, 912, 913, 914, 914, 914, 914,
   915, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932,
   933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951,
   952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970,
   971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989,
   990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006,
   1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022,
   1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038,
   1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054,
   1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070,
   1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086,
   1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102,
   1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118,
   1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134,
   1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150,
   1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166,
   1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182,
   1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198,
   1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214,
   1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230,
   1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246,
   1247, 1248, 1249, 1250]

#guard phiT == phiAll

/-- The map: fd.lean's words and locals kept (files/fd_inv.lean's
`rmap` names them), the joined program's own dropped: a call's
results and answers, the test's choices. -/
def m : RMap :=
  { keepW := Fdg.rmap.keepW, keepL := Fdg.rmap.keepL, φ := fun p => phiT.getD p 1251 }

/-- `phiT` as a trie (model/Trie.lean), so the kernel reads the pc
map in a dozen steps and not by a walk down the list at every pc of
the checks below. Printed by `#eval IO.println (Tr.ofList
phiT.toArray).src`; `mT_ok` is the check that it is the list. -/
def mT : Tr Nat :=
  (.node (some 0) (.node (some 1) (.node (some 3) (.node (some 3) (.node (some 253) (.node (some
  269) (.node (some 738) (.node (some 251) (.node (some 265) (.node (some 3) (.node (some 262)
  (.node (some 1161) .nil .nil) .nil) (.node (some 771) .nil .nil)) (.node (some 6) (.node (some
  518) .nil .nil) (.node (some 910) .nil .nil))) (.node (some 257) (.node (some 3) (.node (some
  390) .nil .nil) (.node (some 785) .nil .nil)) (.node (some 134) (.node (some 646) .nil .nil)
  (.node (some 1033) .nil .nil)))) (.node (some 258) (.node (some 2) (.node (some 363) (.node
  (some 326) (.node (some 1225) .nil .nil) .nil) (.node (some 843) .nil .nil)) (.node (some 70)
  (.node (some 582) .nil .nil) (.node (some 969) .nil .nil))) (.node (some 345) (.node (some 206)
  (.node (some 454) .nil .nil) (.node (some 849) .nil .nil)) (.node (some 198) (.node (some 710)
  .nil .nil) (.node (some 1097) .nil .nil))))) (.node (some 733) (.node (some 733) (.node (some
  259) (.node (some 331) (.node (some 294) (.node (some 1193) .nil .nil) .nil) (.node (some 811)
  .nil .nil)) (.node (some 38) (.node (some 550) .nil .nil) (.node (some 937) .nil .nil))) (.node
  (some 313) (.node (some 174) (.node (some 422) .nil .nil) (.node (some 817) .nil .nil)) (.node
  (some 166) (.node (some 678) .nil .nil) (.node (some 1065) .nil .nil)))) (.node (some 733)
  (.node (some 299) (.node (some 395) (.node (some 358) .nil .nil) (.node (some 755) .nil .nil))
  (.node (some 102) (.node (some 614) .nil .nil) (.node (some 1001) .nil .nil))) (.node (some 377)
  (.node (some 238) (.node (some 486) .nil .nil) (.node (some 880) .nil .nil)) (.node (some 230)
  (.node (some 742) .nil .nil) (.node (some 1129) .nil .nil)))))) (.node (some 733) (.node (some
  260) (.node (some 267) (.node (some 736) (.node (some 315) (.node (some 278) (.node (some 1177)
  .nil .nil) .nil) (.node (some 795) .nil .nil)) (.node (some 22) (.node (some 534) .nil .nil)
  (.node (some 921) .nil .nil))) (.node (some 273) (.node (some 164) (.node (some 406) .nil .nil)
  (.node (some 801) .nil .nil)) (.node (some 150) (.node (some 662) .nil .nil) (.node (some 1049)
  .nil .nil)))) (.node (some 3) (.node (some 283) (.node (some 379) (.node (some 342) (.node (some
  1241) .nil .nil) .nil) (.node (some 858) .nil .nil)) (.node (some 86) (.node (some 598) .nil
  .nil) (.node (some 985) .nil .nil))) (.node (some 361) (.node (some 222) (.node (some 470) .nil
  .nil) (.node (some 864) .nil .nil)) (.node (some 214) (.node (some 726) .nil .nil) (.node (some
  1113) .nil .nil))))) (.node (some 733) (.node (some 736) (.node (some 3) (.node (some 347)
  (.node (some 310) (.node (some 1209) .nil .nil) .nil) (.node (some 827) .nil .nil)) (.node (some
  54) (.node (some 566) .nil .nil) (.node (some 953) .nil .nil))) (.node (some 329) (.node (some
  190) (.node (some 438) .nil .nil) (.node (some 833) .nil .nil)) (.node (some 182) (.node (some
  694) .nil .nil) (.node (some 1081) .nil .nil)))) (.node (some 3) (.node (some 3) (.node (some 3)
  (.node (some 374) .nil .nil) (.node (some 771) .nil .nil)) (.node (some 118) (.node (some 630)
  .nil .nil) (.node (some 1017) .nil .nil))) (.node (some 393) (.node (some 2) (.node (some 502)
  .nil .nil) (.node (some 895) .nil .nil)) (.node (some 246) (.node (some 755) .nil .nil) (.node
  (some 1145) .nil .nil))))))) (.node (some 261) (.node (some 733) (.node (some 252) (.node (some
  259) (.node (some 273) (.node (some 3) (.node (some 270) (.node (some 1169) .nil .nil) .nil)
  (.node (some 787) .nil .nil)) (.node (some 14) (.node (some 526) .nil .nil) (.node (some 914)
  .nil .nil))) (.node (some 265) (.node (some 3) (.node (some 398) .nil .nil) (.node (some 793)
  .nil .nil)) (.node (some 142) (.node (some 654) .nil .nil) (.node (some 1041) .nil .nil))))
  (.node (some 266) (.node (some 279) (.node (some 371) (.node (some 334) (.node (some 1233) .nil
  .nil) .nil) (.node (some 851) .nil .nil)) (.node (some 78) (.node (some 590) .nil .nil) (.node
  (some 977) .nil .nil))) (.node (some 353) (.node (some 214) (.node (some 462) .nil .nil) (.node
  (some 856) .nil .nil)) (.node (some 206) (.node (some 718) .nil .nil) (.node (some 1105) .nil
  .nil))))) (.node (some 733) (.node (some 733) (.node (some 267) (.node (some 339) (.node (some
  302) (.node (some 1201) .nil .nil) .nil) (.node (some 819) .nil .nil)) (.node (some 46) (.node
  (some 558) .nil .nil) (.node (some 945) .nil .nil))) (.node (some 321) (.node (some 182) (.node
  (some 430) .nil .nil) (.node (some 825) .nil .nil)) (.node (some 174) (.node (some 686) .nil
  .nil) (.node (some 1073) .nil .nil)))) (.node (some 735) (.node (some 307) (.node (some 403)
  (.node (some 366) .nil .nil) (.node (some 763) .nil .nil)) (.node (some 110) (.node (some 622)
  .nil .nil) (.node (some 1009) .nil .nil))) (.node (some 385) (.node (some 734) (.node (some 494)
  .nil .nil) (.node (some 887) .nil .nil)) (.node (some 238) (.node (some 748) .nil .nil) (.node
  (some 1137) .nil .nil)))))) (.node (some 733) (.node (some 268) (.node (some 3) (.node (some
  251) (.node (some 323) (.node (some 286) (.node (some 1185) .nil .nil) .nil) (.node (some 803)
  .nil .nil)) (.node (some 30) (.node (some 542) .nil .nil) (.node (some 929) .nil .nil))) (.node
  (some 738) (.node (some 166) (.node (some 414) .nil .nil) (.node (some 809) .nil .nil)) (.node
  (some 158) (.node (some 670) .nil .nil) (.node (some 1057) .nil .nil)))) (.node (some 733)
  (.node (some 291) (.node (some 387) (.node (some 350) (.node (some 1249) .nil .nil) .nil) (.node
  (some 748) .nil .nil)) (.node (some 94) (.node (some 606) .nil .nil) (.node (some 993) .nil
  .nil))) (.node (some 369) (.node (some 230) (.node (some 478) .nil .nil) (.node (some 872) .nil
  .nil)) (.node (some 222) (.node (some 734) .nil .nil) (.node (some 1121) .nil .nil))))) (.node
  (some 737) (.node (some 251) (.node (some 734) (.node (some 355) (.node (some 318) (.node (some
  1217) .nil .nil) .nil) (.node (some 835) .nil .nil)) (.node (some 62) (.node (some 574) .nil
  .nil) (.node (some 961) .nil .nil))) (.node (some 337) (.node (some 198) (.node (some 446) .nil
  .nil) (.node (some 841) .nil .nil)) (.node (some 190) (.node (some 702) .nil .nil) (.node (some
  1089) .nil .nil)))) (.node (some 257) (.node (some 249) (.node (some 3) (.node (some 382) .nil
  .nil) (.node (some 777) .nil .nil)) (.node (some 126) (.node (some 638) .nil .nil) (.node (some
  1025) .nil .nil))) (.node (some 401) (.node (some 3) (.node (some 510) .nil .nil) (.node (some
  903) .nil .nil)) (.node (some 254) (.node (some 763) .nil .nil) (.node (some 1153) .nil
  .nil)))))))) (.node (some 251) (.node (some 257) (.node (some 273) (.node (some 2) (.node (some
  255) (.node (some 269) (.node (some 3) (.node (some 266) (.node (some 1165) .nil .nil) .nil)
  (.node (some 774) .nil .nil)) (.node (some 10) (.node (some 522) .nil .nil) (.node (some 913)
  .nil .nil))) (.node (some 261) (.node (some 3) (.node (some 394) .nil .nil) (.node (some 789)
  .nil .nil)) (.node (some 138) (.node (some 650) .nil .nil) (.node (some 1037) .nil .nil))))
  (.node (some 262) (.node (some 3) (.node (some 367) (.node (some 330) (.node (some 1229) .nil
  .nil) .nil) (.node (some 847) .nil .nil)) (.node (some 74) (.node (some 586) .nil .nil) (.node
  (some 973) .nil .nil))) (.node (some 349) (.node (some 210) (.node (some 458) .nil .nil) (.node
  (some 853) .nil .nil)) (.node (some 202) (.node (some 714) .nil .nil) (.node (some 1101) .nil
  .nil))))) (.node (some 733) (.node (some 733) (.node (some 263) (.node (some 335) (.node (some
  298) (.node (some 1197) .nil .nil) .nil) (.node (some 815) .nil .nil)) (.node (some 42) (.node
  (some 554) .nil .nil) (.node (some 941) .nil .nil))) (.node (some 317) (.node (some 178) (.node
  (some 426) .nil .nil) (.node (some 821) .nil .nil)) (.node (some 170) (.node (some 682) .nil
  .nil) (.node (some 1069) .nil .nil)))) (.node (some 733) (.node (some 303) (.node (some 399)
  (.node (some 362) .nil .nil) (.node (some 759) .nil .nil)) (.node (some 106) (.node (some 618)
  .nil .nil) (.node (some 1005) .nil .nil))) (.node (some 381) (.node (some 241) (.node (some 490)
  .nil .nil) (.node (some 884) .nil .nil)) (.node (some 234) (.node (some 746) .nil .nil) (.node
  (some 1133) .nil .nil)))))) (.node (some 733) (.node (some 264) (.node (some 271) (.node (some
  740) (.node (some 319) (.node (some 282) (.node (some 1181) .nil .nil) .nil) (.node (some 799)
  .nil .nil)) (.node (some 26) (.node (some 538) .nil .nil) (.node (some 925) .nil .nil))) (.node
  (some 734) (.node (some 166) (.node (some 410) .nil .nil) (.node (some 805) .nil .nil)) (.node
  (some 154) (.node (some 666) .nil .nil) (.node (some 1053) .nil .nil)))) (.node (some 733)
  (.node (some 287) (.node (some 383) (.node (some 346) (.node (some 1245) .nil .nil) .nil) (.node
  (some 862) .nil .nil)) (.node (some 90) (.node (some 602) .nil .nil) (.node (some 989) .nil
  .nil))) (.node (some 365) (.node (some 226) (.node (some 474) .nil .nil) (.node (some 868) .nil
  .nil)) (.node (some 218) (.node (some 730) .nil .nil) (.node (some 1117) .nil .nil))))) (.node
  (some 733) (.node (some 740) (.node (some 733) (.node (some 351) (.node (some 314) (.node (some
  1213) .nil .nil) .nil) (.node (some 831) .nil .nil)) (.node (some 58) (.node (some 570) .nil
  .nil) (.node (some 957) .nil .nil))) (.node (some 333) (.node (some 194) (.node (some 442) .nil
  .nil) (.node (some 837) .nil .nil)) (.node (some 186) (.node (some 698) .nil .nil) (.node (some
  1085) .nil .nil)))) (.node (some 253) (.node (some 3) (.node (some 3) (.node (some 378) .nil
  .nil) (.node (some 774) .nil .nil)) (.node (some 122) (.node (some 634) .nil .nil) (.node (some
  1021) .nil .nil))) (.node (some 397) (.node (some 3) (.node (some 506) .nil .nil) (.node (some
  899) .nil .nil)) (.node (some 250) (.node (some 759) .nil .nil) (.node (some 1149) .nil
  .nil))))))) (.node (some 265) (.node (some 733) (.node (some 256) (.node (some 263) (.node (some
  733) (.node (some 3) (.node (some 274) (.node (some 1173) .nil .nil) .nil) (.node (some 791)
  .nil .nil)) (.node (some 18) (.node (some 530) .nil .nil) (.node (some 917) .nil .nil))) (.node
  (some 269) (.node (some 3) (.node (some 402) .nil .nil) (.node (some 797) .nil .nil)) (.node
  (some 146) (.node (some 658) .nil .nil) (.node (some 1045) .nil .nil)))) (.node (some 270)
  (.node (some 279) (.node (some 375) (.node (some 338) (.node (some 1237) .nil .nil) .nil) (.node
  (some 855) .nil .nil)) (.node (some 82) (.node (some 594) .nil .nil) (.node (some 981) .nil
  .nil))) (.node (some 357) (.node (some 218) (.node (some 466) .nil .nil) (.node (some 860) .nil
  .nil)) (.node (some 210) (.node (some 722) .nil .nil) (.node (some 1109) .nil .nil))))) (.node
  (some 733) (.node (some 733) (.node (some 271) (.node (some 343) (.node (some 306) (.node (some
  1205) .nil .nil) .nil) (.node (some 823) .nil .nil)) (.node (some 50) (.node (some 562) .nil
  .nil) (.node (some 949) .nil .nil))) (.node (some 325) (.node (some 186) (.node (some 434) .nil
  .nil) (.node (some 829) .nil .nil)) (.node (some 178) (.node (some 690) .nil .nil) (.node (some
  1077) .nil .nil)))) (.node (some 739) (.node (some 3) (.node (some 3) (.node (some 370) .nil
  .nil) (.node (some 767) .nil .nil)) (.node (some 114) (.node (some 626) .nil .nil) (.node (some
  1013) .nil .nil))) (.node (some 389) (.node (some 738) (.node (some 498) .nil .nil) (.node (some
  891) .nil .nil)) (.node (some 242) (.node (some 751) .nil .nil) (.node (some 1141) .nil
  .nil)))))) (.node (some 734) (.node (some 272) (.node (some 733) (.node (some 255) (.node (some
  327) (.node (some 290) (.node (some 1189) .nil .nil) .nil) (.node (some 807) .nil .nil)) (.node
  (some 34) (.node (some 546) .nil .nil) (.node (some 933) .nil .nil))) (.node (some 2) (.node
  (some 170) (.node (some 418) .nil .nil) (.node (some 813) .nil .nil)) (.node (some 162) (.node
  (some 674) .nil .nil) (.node (some 1061) .nil .nil)))) (.node (some 733) (.node (some 295)
  (.node (some 391) (.node (some 354) .nil .nil) (.node (some 751) .nil .nil)) (.node (some 98)
  (.node (some 610) .nil .nil) (.node (some 997) .nil .nil))) (.node (some 373) (.node (some 234)
  (.node (some 482) .nil .nil) (.node (some 876) .nil .nil)) (.node (some 226) (.node (some 738)
  .nil .nil) (.node (some 1125) .nil .nil))))) (.node (some 741) (.node (some 254) (.node (some
  738) (.node (some 359) (.node (some 322) (.node (some 1221) .nil .nil) .nil) (.node (some 839)
  .nil .nil)) (.node (some 66) (.node (some 578) .nil .nil) (.node (some 965) .nil .nil))) (.node
  (some 341) (.node (some 202) (.node (some 450) .nil .nil) (.node (some 845) .nil .nil)) (.node
  (some 194) (.node (some 706) .nil .nil) (.node (some 1093) .nil .nil)))) (.node (some 261)
  (.node (some 253) (.node (some 3) (.node (some 386) .nil .nil) (.node (some 781) .nil .nil))
  (.node (some 130) (.node (some 642) .nil .nil) (.node (some 1029) .nil .nil))) (.node (some 3)
  (.node (some 3) (.node (some 514) .nil .nil) (.node (some 907) .nil .nil)) (.node (some 258)
  (.node (some 767) .nil .nil) (.node (some 1157) .nil .nil))))))))) (.node (some 3) (.node (some
  249) (.node (some 255) (.node (some 271) (.node (some 740) (.node (some 253) (.node (some 267)
  (.node (some 3) (.node (some 264) (.node (some 1163) .nil .nil) .nil) (.node (some 773) .nil
  .nil)) (.node (some 8) (.node (some 520) .nil .nil) (.node (some 912) .nil .nil))) (.node (some
  259) (.node (some 3) (.node (some 392) .nil .nil) (.node (some 787) .nil .nil)) (.node (some
  136) (.node (some 648) .nil .nil) (.node (some 1035) .nil .nil)))) (.node (some 260) (.node
  (some 3) (.node (some 365) (.node (some 328) (.node (some 1227) .nil .nil) .nil) (.node (some
  845) .nil .nil)) (.node (some 72) (.node (some 584) .nil .nil) (.node (some 971) .nil .nil)))
  (.node (some 347) (.node (some 208) (.node (some 456) .nil .nil) (.node (some 851) .nil .nil))
  (.node (some 200) (.node (some 712) .nil .nil) (.node (some 1099) .nil .nil))))) (.node (some
  733) (.node (some 733) (.node (some 261) (.node (some 333) (.node (some 296) (.node (some 1195)
  .nil .nil) .nil) (.node (some 813) .nil .nil)) (.node (some 40) (.node (some 552) .nil .nil)
  (.node (some 939) .nil .nil))) (.node (some 315) (.node (some 176) (.node (some 424) .nil .nil)
  (.node (some 819) .nil .nil)) (.node (some 168) (.node (some 680) .nil .nil) (.node (some 1067)
  .nil .nil)))) (.node (some 733) (.node (some 301) (.node (some 397) (.node (some 360) .nil .nil)
  (.node (some 757) .nil .nil)) (.node (some 104) (.node (some 616) .nil .nil) (.node (some 1003)
  .nil .nil))) (.node (some 379) (.node (some 240) (.node (some 488) .nil .nil) (.node (some 882)
  .nil .nil)) (.node (some 232) (.node (some 744) .nil .nil) (.node (some 1131) .nil .nil))))))
  (.node (some 733) (.node (some 262) (.node (some 269) (.node (some 738) (.node (some 317) (.node
  (some 280) (.node (some 1179) .nil .nil) .nil) (.node (some 797) .nil .nil)) (.node (some 24)
  (.node (some 536) .nil .nil) (.node (some 923) .nil .nil))) (.node (some 3) (.node (some 166)
  (.node (some 408) .nil .nil) (.node (some 803) .nil .nil)) (.node (some 152) (.node (some 664)
  .nil .nil) (.node (some 1051) .nil .nil)))) (.node (some 733) (.node (some 285) (.node (some
  381) (.node (some 344) (.node (some 1243) .nil .nil) .nil) (.node (some 860) .nil .nil)) (.node
  (some 88) (.node (some 600) .nil .nil) (.node (some 987) .nil .nil))) (.node (some 363) (.node
  (some 224) (.node (some 472) .nil .nil) (.node (some 866) .nil .nil)) (.node (some 216) (.node
  (some 728) .nil .nil) (.node (some 1115) .nil .nil))))) (.node (some 733) (.node (some 738)
  (.node (some 733) (.node (some 349) (.node (some 312) (.node (some 1211) .nil .nil) .nil) (.node
  (some 829) .nil .nil)) (.node (some 56) (.node (some 568) .nil .nil) (.node (some 955) .nil
  .nil))) (.node (some 331) (.node (some 192) (.node (some 440) .nil .nil) (.node (some 835) .nil
  .nil)) (.node (some 184) (.node (some 696) .nil .nil) (.node (some 1083) .nil .nil)))) (.node
  (some 251) (.node (some 3) (.node (some 3) (.node (some 376) .nil .nil) (.node (some 773) .nil
  .nil)) (.node (some 120) (.node (some 632) .nil .nil) (.node (some 1019) .nil .nil))) (.node
  (some 395) (.node (some 3) (.node (some 504) .nil .nil) (.node (some 897) .nil .nil)) (.node
  (some 248) (.node (some 757) .nil .nil) (.node (some 1147) .nil .nil))))))) (.node (some 263)
  (.node (some 733) (.node (some 254) (.node (some 261) (.node (some 3) (.node (some 3) (.node
  (some 272) (.node (some 1171) .nil .nil) .nil) (.node (some 789) .nil .nil)) (.node (some 16)
  (.node (some 528) .nil .nil) (.node (some 915) .nil .nil))) (.node (some 267) (.node (some 3)
  (.node (some 400) .nil .nil) (.node (some 795) .nil .nil)) (.node (some 144) (.node (some 656)
  .nil .nil) (.node (some 1043) .nil .nil)))) (.node (some 268) (.node (some 118) (.node (some
  373) (.node (some 336) (.node (some 1235) .nil .nil) .nil) (.node (some 853) .nil .nil)) (.node
  (some 80) (.node (some 592) .nil .nil) (.node (some 979) .nil .nil))) (.node (some 355) (.node
  (some 216) (.node (some 464) .nil .nil) (.node (some 858) .nil .nil)) (.node (some 208) (.node
  (some 720) .nil .nil) (.node (some 1107) .nil .nil))))) (.node (some 733) (.node (some 733)
  (.node (some 269) (.node (some 341) (.node (some 304) (.node (some 1203) .nil .nil) .nil) (.node
  (some 821) .nil .nil)) (.node (some 48) (.node (some 560) .nil .nil) (.node (some 947) .nil
  .nil))) (.node (some 323) (.node (some 184) (.node (some 432) .nil .nil) (.node (some 827) .nil
  .nil)) (.node (some 176) (.node (some 688) .nil .nil) (.node (some 1075) .nil .nil)))) (.node
  (some 737) (.node (some 309) (.node (some 3) (.node (some 368) .nil .nil) (.node (some 765) .nil
  .nil)) (.node (some 112) (.node (some 624) .nil .nil) (.node (some 1011) .nil .nil))) (.node
  (some 387) (.node (some 736) (.node (some 496) .nil .nil) (.node (some 889) .nil .nil)) (.node
  (some 240) (.node (some 750) .nil .nil) (.node (some 1139) .nil .nil)))))) (.node (some 733)
  (.node (some 270) (.node (some 733) (.node (some 253) (.node (some 325) (.node (some 288) (.node
  (some 1187) .nil .nil) .nil) (.node (some 805) .nil .nil)) (.node (some 32) (.node (some 544)
  .nil .nil) (.node (some 931) .nil .nil))) (.node (some 740) (.node (some 168) (.node (some 416)
  .nil .nil) (.node (some 811) .nil .nil)) (.node (some 160) (.node (some 672) .nil .nil) (.node
  (some 1059) .nil .nil)))) (.node (some 733) (.node (some 293) (.node (some 389) (.node (some
  352) .nil .nil) (.node (some 750) .nil .nil)) (.node (some 96) (.node (some 608) .nil .nil)
  (.node (some 995) .nil .nil))) (.node (some 371) (.node (some 232) (.node (some 480) .nil .nil)
  (.node (some 874) .nil .nil)) (.node (some 224) (.node (some 736) .nil .nil) (.node (some 1123)
  .nil .nil))))) (.node (some 739) (.node (some 252) (.node (some 736) (.node (some 357) (.node
  (some 320) (.node (some 1219) .nil .nil) .nil) (.node (some 837) .nil .nil)) (.node (some 64)
  (.node (some 576) .nil .nil) (.node (some 963) .nil .nil))) (.node (some 339) (.node (some 200)
  (.node (some 448) .nil .nil) (.node (some 843) .nil .nil)) (.node (some 192) (.node (some 704)
  .nil .nil) (.node (some 1091) .nil .nil)))) (.node (some 259) (.node (some 251) (.node (some 3)
  (.node (some 384) .nil .nil) (.node (some 779) .nil .nil)) (.node (some 128) (.node (some 640)
  .nil .nil) (.node (some 1027) .nil .nil))) (.node (some 403) (.node (some 3) (.node (some 512)
  .nil .nil) (.node (some 905) .nil .nil)) (.node (some 256) (.node (some 765) .nil .nil) (.node
  (some 1155) .nil .nil)))))))) (.node (some 251) (.node (some 259) (.node (some 3) (.node (some
  251) (.node (some 257) (.node (some 271) (.node (some 3) (.node (some 268) (.node (some 1167)
  .nil .nil) .nil) (.node (some 785) .nil .nil)) (.node (some 12) (.node (some 524) .nil .nil)
  (.node (some 914) .nil .nil))) (.node (some 263) (.node (some 3) (.node (some 396) .nil .nil)
  (.node (some 791) .nil .nil)) (.node (some 140) (.node (some 652) .nil .nil) (.node (some 1039)
  .nil .nil)))) (.node (some 264) (.node (some 277) (.node (some 369) (.node (some 332) (.node
  (some 1231) .nil .nil) .nil) (.node (some 849) .nil .nil)) (.node (some 76) (.node (some 588)
  .nil .nil) (.node (some 975) .nil .nil))) (.node (some 351) (.node (some 212) (.node (some 460)
  .nil .nil) (.node (some 855) .nil .nil)) (.node (some 204) (.node (some 716) .nil .nil) (.node
  (some 1103) .nil .nil))))) (.node (some 733) (.node (some 733) (.node (some 265) (.node (some
  337) (.node (some 300) (.node (some 1199) .nil .nil) .nil) (.node (some 817) .nil .nil)) (.node
  (some 44) (.node (some 556) .nil .nil) (.node (some 943) .nil .nil))) (.node (some 319) (.node
  (some 180) (.node (some 428) .nil .nil) (.node (some 823) .nil .nil)) (.node (some 172) (.node
  (some 684) .nil .nil) (.node (some 1071) .nil .nil)))) (.node (some 733) (.node (some 305)
  (.node (some 401) (.node (some 364) .nil .nil) (.node (some 761) .nil .nil)) (.node (some 108)
  (.node (some 620) .nil .nil) (.node (some 1007) .nil .nil))) (.node (some 383) (.node (some 244)
  (.node (some 492) .nil .nil) (.node (some 886) .nil .nil)) (.node (some 236) (.node (some 747)
  .nil .nil) (.node (some 1135) .nil .nil)))))) (.node (some 733) (.node (some 266) (.node (some
  273) (.node (some 2) (.node (some 321) (.node (some 284) (.node (some 1183) .nil .nil) .nil)
  (.node (some 801) .nil .nil)) (.node (some 28) (.node (some 540) .nil .nil) (.node (some 927)
  .nil .nil))) (.node (some 736) (.node (some 166) (.node (some 412) .nil .nil) (.node (some 807)
  .nil .nil)) (.node (some 156) (.node (some 668) .nil .nil) (.node (some 1055) .nil .nil))))
  (.node (some 733) (.node (some 289) (.node (some 385) (.node (some 348) (.node (some 1247) .nil
  .nil) .nil) (.node (some 921) .nil .nil)) (.node (some 92) (.node (some 604) .nil .nil) (.node
  (some 991) .nil .nil))) (.node (some 367) (.node (some 228) (.node (some 476) .nil .nil) (.node
  (some 870) .nil .nil)) (.node (some 220) (.node (some 732) .nil .nil) (.node (some 1119) .nil
  .nil))))) (.node (some 735) (.node (some 2) (.node (some 733) (.node (some 353) (.node (some
  316) (.node (some 1215) .nil .nil) .nil) (.node (some 833) .nil .nil)) (.node (some 60) (.node
  (some 572) .nil .nil) (.node (some 959) .nil .nil))) (.node (some 335) (.node (some 196) (.node
  (some 444) .nil .nil) (.node (some 839) .nil .nil)) (.node (some 188) (.node (some 700) .nil
  .nil) (.node (some 1087) .nil .nil)))) (.node (some 255) (.node (some 3) (.node (some 3) (.node
  (some 380) .nil .nil) (.node (some 776) .nil .nil)) (.node (some 124) (.node (some 636) .nil
  .nil) (.node (some 1023) .nil .nil))) (.node (some 399) (.node (some 3) (.node (some 508) .nil
  .nil) (.node (some 901) .nil .nil)) (.node (some 252) (.node (some 761) .nil .nil) (.node (some
  1151) .nil .nil))))))) (.node (some 267) (.node (some 733) (.node (some 258) (.node (some 265)
  (.node (some 734) (.node (some 313) (.node (some 276) (.node (some 1175) .nil .nil) .nil) (.node
  (some 793) .nil .nil)) (.node (some 20) (.node (some 532) .nil .nil) (.node (some 919) .nil
  .nil))) (.node (some 271) (.node (some 3) (.node (some 404) .nil .nil) (.node (some 799) .nil
  .nil)) (.node (some 148) (.node (some 660) .nil .nil) (.node (some 1047) .nil .nil)))) (.node
  (some 272) (.node (some 281) (.node (some 377) (.node (some 340) (.node (some 1239) .nil .nil)
  .nil) (.node (some 856) .nil .nil)) (.node (some 84) (.node (some 596) .nil .nil) (.node (some
  983) .nil .nil))) (.node (some 359) (.node (some 220) (.node (some 468) .nil .nil) (.node (some
  862) .nil .nil)) (.node (some 212) (.node (some 724) .nil .nil) (.node (some 1111) .nil
  .nil))))) (.node (some 733) (.node (some 734) (.node (some 273) (.node (some 345) (.node (some
  308) (.node (some 1207) .nil .nil) .nil) (.node (some 825) .nil .nil)) (.node (some 52) (.node
  (some 564) .nil .nil) (.node (some 951) .nil .nil))) (.node (some 327) (.node (some 188) (.node
  (some 436) .nil .nil) (.node (some 831) .nil .nil)) (.node (some 180) (.node (some 692) .nil
  .nil) (.node (some 1079) .nil .nil)))) (.node (some 741) (.node (some 3) (.node (some 3) (.node
  (some 372) .nil .nil) (.node (some 769) .nil .nil)) (.node (some 116) (.node (some 628) .nil
  .nil) (.node (some 1015) .nil .nil))) (.node (some 391) (.node (some 740) (.node (some 500) .nil
  .nil) (.node (some 893) .nil .nil)) (.node (some 244) (.node (some 753) .nil .nil) (.node (some
  1143) .nil .nil)))))) (.node (some 736) (.node (some 3) (.node (some 733) (.node (some 257)
  (.node (some 329) (.node (some 292) (.node (some 1191) .nil .nil) .nil) (.node (some 809) .nil
  .nil)) (.node (some 36) (.node (some 548) .nil .nil) (.node (some 935) .nil .nil))) (.node (some
  3) (.node (some 172) (.node (some 420) .nil .nil) (.node (some 815) .nil .nil)) (.node (some
  164) (.node (some 676) .nil .nil) (.node (some 1063) .nil .nil)))) (.node (some 733) (.node
  (some 297) (.node (some 393) (.node (some 356) .nil .nil) (.node (some 753) .nil .nil)) (.node
  (some 100) (.node (some 612) .nil .nil) (.node (some 999) .nil .nil))) (.node (some 375) (.node
  (some 236) (.node (some 484) .nil .nil) (.node (some 878) .nil .nil)) (.node (some 228) (.node
  (some 740) .nil .nil) (.node (some 1127) .nil .nil))))) (.node (some 3) (.node (some 256) (.node
  (some 740) (.node (some 361) (.node (some 324) (.node (some 1223) .nil .nil) .nil) (.node (some
  841) .nil .nil)) (.node (some 68) (.node (some 580) .nil .nil) (.node (some 967) .nil .nil)))
  (.node (some 343) (.node (some 204) (.node (some 452) .nil .nil) (.node (some 847) .nil .nil))
  (.node (some 196) (.node (some 708) .nil .nil) (.node (some 1095) .nil .nil)))) (.node (some
  263) (.node (some 255) (.node (some 3) (.node (some 388) .nil .nil) (.node (some 783) .nil
  .nil)) (.node (some 132) (.node (some 644) .nil .nil) (.node (some 1031) .nil .nil))) (.node
  (some 3) (.node (some 4) (.node (some 516) .nil .nil) (.node (some 909) .nil .nil)) (.node (some
  260) (.node (some 769) .nil .nil) (.node (some 1159) .nil .nil)))))))))) (.node (some 2) (.node
  (some 3) (.node (some 248) (.node (some 254) (.node (some 270) (.node (some 739) (.node (some
  252) (.node (some 266) (.node (some 3) (.node (some 263) (.node (some 1162) .nil .nil) .nil)
  (.node (some 772) .nil .nil)) (.node (some 7) (.node (some 519) .nil .nil) (.node (some 911)
  .nil .nil))) (.node (some 258) (.node (some 3) (.node (some 391) .nil .nil) (.node (some 786)
  .nil .nil)) (.node (some 135) (.node (some 647) .nil .nil) (.node (some 1034) .nil .nil))))
  (.node (some 259) (.node (some 3) (.node (some 364) (.node (some 327) (.node (some 1226) .nil
  .nil) .nil) (.node (some 844) .nil .nil)) (.node (some 71) (.node (some 583) .nil .nil) (.node
  (some 970) .nil .nil))) (.node (some 346) (.node (some 207) (.node (some 455) .nil .nil) (.node
  (some 850) .nil .nil)) (.node (some 199) (.node (some 711) .nil .nil) (.node (some 1098) .nil
  .nil))))) (.node (some 733) (.node (some 733) (.node (some 260) (.node (some 332) (.node (some
  295) (.node (some 1194) .nil .nil) .nil) (.node (some 812) .nil .nil)) (.node (some 39) (.node
  (some 551) .nil .nil) (.node (some 938) .nil .nil))) (.node (some 314) (.node (some 175) (.node
  (some 423) .nil .nil) (.node (some 818) .nil .nil)) (.node (some 167) (.node (some 679) .nil
  .nil) (.node (some 1066) .nil .nil)))) (.node (some 733) (.node (some 300) (.node (some 396)
  (.node (some 359) .nil .nil) (.node (some 756) .nil .nil)) (.node (some 103) (.node (some 615)
  .nil .nil) (.node (some 1002) .nil .nil))) (.node (some 378) (.node (some 239) (.node (some 487)
  .nil .nil) (.node (some 881) .nil .nil)) (.node (some 231) (.node (some 743) .nil .nil) (.node
  (some 1130) .nil .nil)))))) (.node (some 733) (.node (some 261) (.node (some 268) (.node (some
  737) (.node (some 316) (.node (some 279) (.node (some 1178) .nil .nil) .nil) (.node (some 796)
  .nil .nil)) (.node (some 23) (.node (some 535) .nil .nil) (.node (some 922) .nil .nil))) (.node
  (some 3) (.node (some 165) (.node (some 407) .nil .nil) (.node (some 802) .nil .nil)) (.node
  (some 151) (.node (some 663) .nil .nil) (.node (some 1050) .nil .nil)))) (.node (some 3) (.node
  (some 284) (.node (some 380) (.node (some 343) (.node (some 1242) .nil .nil) .nil) (.node (some
  859) .nil .nil)) (.node (some 87) (.node (some 599) .nil .nil) (.node (some 986) .nil .nil)))
  (.node (some 362) (.node (some 223) (.node (some 471) .nil .nil) (.node (some 865) .nil .nil))
  (.node (some 215) (.node (some 727) .nil .nil) (.node (some 1114) .nil .nil))))) (.node (some
  733) (.node (some 737) (.node (some 733) (.node (some 348) (.node (some 311) (.node (some 1210)
  .nil .nil) .nil) (.node (some 828) .nil .nil)) (.node (some 55) (.node (some 567) .nil .nil)
  (.node (some 954) .nil .nil))) (.node (some 330) (.node (some 191) (.node (some 439) .nil .nil)
  (.node (some 834) .nil .nil)) (.node (some 183) (.node (some 695) .nil .nil) (.node (some 1082)
  .nil .nil)))) (.node (some 251) (.node (some 3) (.node (some 3) (.node (some 375) .nil .nil)
  (.node (some 772) .nil .nil)) (.node (some 119) (.node (some 631) .nil .nil) (.node (some 1018)
  .nil .nil))) (.node (some 394) (.node (some 3) (.node (some 503) .nil .nil) (.node (some 896)
  .nil .nil)) (.node (some 247) (.node (some 756) .nil .nil) (.node (some 1146) .nil .nil)))))))
  (.node (some 262) (.node (some 733) (.node (some 253) (.node (some 260) (.node (some 3) (.node
  (some 3) (.node (some 271) (.node (some 1170) .nil .nil) .nil) (.node (some 788) .nil .nil))
  (.node (some 15) (.node (some 527) .nil .nil) (.node (some 915) .nil .nil))) (.node (some 266)
  (.node (some 3) (.node (some 399) .nil .nil) (.node (some 794) .nil .nil)) (.node (some 143)
  (.node (some 655) .nil .nil) (.node (some 1042) .nil .nil)))) (.node (some 267) (.node (some
  279) (.node (some 372) (.node (some 335) (.node (some 1234) .nil .nil) .nil) (.node (some 852)
  .nil .nil)) (.node (some 79) (.node (some 591) .nil .nil) (.node (some 978) .nil .nil))) (.node
  (some 354) (.node (some 215) (.node (some 463) .nil .nil) (.node (some 857) .nil .nil)) (.node
  (some 207) (.node (some 719) .nil .nil) (.node (some 1106) .nil .nil))))) (.node (some 733)
  (.node (some 733) (.node (some 268) (.node (some 340) (.node (some 303) (.node (some 1202) .nil
  .nil) .nil) (.node (some 820) .nil .nil)) (.node (some 47) (.node (some 559) .nil .nil) (.node
  (some 946) .nil .nil))) (.node (some 322) (.node (some 183) (.node (some 431) .nil .nil) (.node
  (some 826) .nil .nil)) (.node (some 175) (.node (some 687) .nil .nil) (.node (some 1074) .nil
  .nil)))) (.node (some 736) (.node (some 308) (.node (some 403) (.node (some 367) .nil .nil)
  (.node (some 764) .nil .nil)) (.node (some 111) (.node (some 623) .nil .nil) (.node (some 1010)
  .nil .nil))) (.node (some 386) (.node (some 735) (.node (some 495) .nil .nil) (.node (some 888)
  .nil .nil)) (.node (some 239) (.node (some 749) .nil .nil) (.node (some 1138) .nil .nil))))))
  (.node (some 733) (.node (some 269) (.node (some 733) (.node (some 252) (.node (some 324) (.node
  (some 287) (.node (some 1186) .nil .nil) .nil) (.node (some 804) .nil .nil)) (.node (some 31)
  (.node (some 543) .nil .nil) (.node (some 930) .nil .nil))) (.node (some 739) (.node (some 167)
  (.node (some 415) .nil .nil) (.node (some 810) .nil .nil)) (.node (some 159) (.node (some 671)
  .nil .nil) (.node (some 1058) .nil .nil)))) (.node (some 733) (.node (some 292) (.node (some
  388) (.node (some 351) (.node (some 1250) .nil .nil) .nil) (.node (some 749) .nil .nil)) (.node
  (some 95) (.node (some 607) .nil .nil) (.node (some 994) .nil .nil))) (.node (some 370) (.node
  (some 231) (.node (some 479) .nil .nil) (.node (some 873) .nil .nil)) (.node (some 223) (.node
  (some 735) .nil .nil) (.node (some 1122) .nil .nil))))) (.node (some 738) (.node (some 251)
  (.node (some 735) (.node (some 356) (.node (some 319) (.node (some 1218) .nil .nil) .nil) (.node
  (some 836) .nil .nil)) (.node (some 63) (.node (some 575) .nil .nil) (.node (some 962) .nil
  .nil))) (.node (some 338) (.node (some 199) (.node (some 447) .nil .nil) (.node (some 842) .nil
  .nil)) (.node (some 191) (.node (some 703) .nil .nil) (.node (some 1090) .nil .nil)))) (.node
  (some 258) (.node (some 250) (.node (some 3) (.node (some 383) .nil .nil) (.node (some 778) .nil
  .nil)) (.node (some 127) (.node (some 639) .nil .nil) (.node (some 1026) .nil .nil))) (.node
  (some 402) (.node (some 3) (.node (some 511) .nil .nil) (.node (some 904) .nil .nil)) (.node
  (some 255) (.node (some 764) .nil .nil) (.node (some 1154) .nil .nil)))))))) (.node (some 251)
  (.node (some 258) (.node (some 3) (.node (some 3) (.node (some 256) (.node (some 270) (.node
  (some 3) (.node (some 267) (.node (some 1166) .nil .nil) .nil) (.node (some 775) .nil .nil))
  (.node (some 11) (.node (some 523) .nil .nil) (.node (some 914) .nil .nil))) (.node (some 262)
  (.node (some 3) (.node (some 395) .nil .nil) (.node (some 790) .nil .nil)) (.node (some 139)
  (.node (some 651) .nil .nil) (.node (some 1038) .nil .nil)))) (.node (some 263) (.node (some
  276) (.node (some 368) (.node (some 331) (.node (some 1230) .nil .nil) .nil) (.node (some 848)
  .nil .nil)) (.node (some 75) (.node (some 587) .nil .nil) (.node (some 974) .nil .nil))) (.node
  (some 350) (.node (some 211) (.node (some 459) .nil .nil) (.node (some 854) .nil .nil)) (.node
  (some 203) (.node (some 715) .nil .nil) (.node (some 1102) .nil .nil))))) (.node (some 733)
  (.node (some 733) (.node (some 264) (.node (some 336) (.node (some 299) (.node (some 1198) .nil
  .nil) .nil) (.node (some 816) .nil .nil)) (.node (some 43) (.node (some 555) .nil .nil) (.node
  (some 942) .nil .nil))) (.node (some 318) (.node (some 179) (.node (some 427) .nil .nil) (.node
  (some 822) .nil .nil)) (.node (some 171) (.node (some 683) .nil .nil) (.node (some 1070) .nil
  .nil)))) (.node (some 733) (.node (some 304) (.node (some 400) (.node (some 363) .nil .nil)
  (.node (some 760) .nil .nil)) (.node (some 107) (.node (some 619) .nil .nil) (.node (some 1006)
  .nil .nil))) (.node (some 382) (.node (some 243) (.node (some 491) .nil .nil) (.node (some 885)
  .nil .nil)) (.node (some 235) (.node (some 747) .nil .nil) (.node (some 1134) .nil .nil))))))
  (.node (some 733) (.node (some 265) (.node (some 272) (.node (some 741) (.node (some 320) (.node
  (some 283) (.node (some 1182) .nil .nil) .nil) (.node (some 800) .nil .nil)) (.node (some 27)
  (.node (some 539) .nil .nil) (.node (some 926) .nil .nil))) (.node (some 735) (.node (some 166)
  (.node (some 411) .nil .nil) (.node (some 806) .nil .nil)) (.node (some 155) (.node (some 667)
  .nil .nil) (.node (some 1054) .nil .nil)))) (.node (some 733) (.node (some 288) (.node (some
  384) (.node (some 347) (.node (some 1246) .nil .nil) .nil) (.node (some 863) .nil .nil)) (.node
  (some 91) (.node (some 603) .nil .nil) (.node (some 990) .nil .nil))) (.node (some 366) (.node
  (some 227) (.node (some 475) .nil .nil) (.node (some 869) .nil .nil)) (.node (some 219) (.node
  (some 731) .nil .nil) (.node (some 1118) .nil .nil))))) (.node (some 734) (.node (some 741)
  (.node (some 733) (.node (some 352) (.node (some 315) (.node (some 1214) .nil .nil) .nil) (.node
  (some 832) .nil .nil)) (.node (some 59) (.node (some 571) .nil .nil) (.node (some 958) .nil
  .nil))) (.node (some 334) (.node (some 195) (.node (some 443) .nil .nil) (.node (some 838) .nil
  .nil)) (.node (some 187) (.node (some 699) .nil .nil) (.node (some 1086) .nil .nil)))) (.node
  (some 254) (.node (some 3) (.node (some 3) (.node (some 379) .nil .nil) (.node (some 775) .nil
  .nil)) (.node (some 123) (.node (some 635) .nil .nil) (.node (some 1022) .nil .nil))) (.node
  (some 398) (.node (some 3) (.node (some 507) .nil .nil) (.node (some 900) .nil .nil)) (.node
  (some 251) (.node (some 760) .nil .nil) (.node (some 1150) .nil .nil))))))) (.node (some 266)
  (.node (some 733) (.node (some 257) (.node (some 264) (.node (some 733) (.node (some 3) (.node
  (some 275) (.node (some 1174) .nil .nil) .nil) (.node (some 792) .nil .nil)) (.node (some 19)
  (.node (some 531) .nil .nil) (.node (some 918) .nil .nil))) (.node (some 270) (.node (some 3)
  (.node (some 403) .nil .nil) (.node (some 798) .nil .nil)) (.node (some 147) (.node (some 659)
  .nil .nil) (.node (some 1046) .nil .nil)))) (.node (some 271) (.node (some 280) (.node (some
  376) (.node (some 339) (.node (some 1238) .nil .nil) .nil) (.node (some 855) .nil .nil)) (.node
  (some 83) (.node (some 595) .nil .nil) (.node (some 982) .nil .nil))) (.node (some 358) (.node
  (some 219) (.node (some 467) .nil .nil) (.node (some 861) .nil .nil)) (.node (some 211) (.node
  (some 723) .nil .nil) (.node (some 1110) .nil .nil))))) (.node (some 733) (.node (some 733)
  (.node (some 272) (.node (some 344) (.node (some 307) (.node (some 1206) .nil .nil) .nil) (.node
  (some 824) .nil .nil)) (.node (some 51) (.node (some 563) .nil .nil) (.node (some 950) .nil
  .nil))) (.node (some 326) (.node (some 187) (.node (some 435) .nil .nil) (.node (some 830) .nil
  .nil)) (.node (some 179) (.node (some 691) .nil .nil) (.node (some 1078) .nil .nil)))) (.node
  (some 740) (.node (some 3) (.node (some 3) (.node (some 371) .nil .nil) (.node (some 768) .nil
  .nil)) (.node (some 115) (.node (some 627) .nil .nil) (.node (some 1014) .nil .nil))) (.node
  (some 390) (.node (some 739) (.node (some 499) .nil .nil) (.node (some 892) .nil .nil)) (.node
  (some 243) (.node (some 752) .nil .nil) (.node (some 1142) .nil .nil)))))) (.node (some 735)
  (.node (some 273) (.node (some 733) (.node (some 256) (.node (some 328) (.node (some 291) (.node
  (some 1190) .nil .nil) .nil) (.node (some 808) .nil .nil)) (.node (some 35) (.node (some 547)
  .nil .nil) (.node (some 934) .nil .nil))) (.node (some 3) (.node (some 171) (.node (some 419)
  .nil .nil) (.node (some 814) .nil .nil)) (.node (some 163) (.node (some 675) .nil .nil) (.node
  (some 1062) .nil .nil)))) (.node (some 733) (.node (some 296) (.node (some 392) (.node (some
  355) .nil .nil) (.node (some 752) .nil .nil)) (.node (some 99) (.node (some 611) .nil .nil)
  (.node (some 998) .nil .nil))) (.node (some 374) (.node (some 235) (.node (some 483) .nil .nil)
  (.node (some 877) .nil .nil)) (.node (some 227) (.node (some 739) .nil .nil) (.node (some 1126)
  .nil .nil))))) (.node (some 2) (.node (some 255) (.node (some 739) (.node (some 360) (.node
  (some 323) (.node (some 1222) .nil .nil) .nil) (.node (some 840) .nil .nil)) (.node (some 67)
  (.node (some 579) .nil .nil) (.node (some 966) .nil .nil))) (.node (some 342) (.node (some 203)
  (.node (some 451) .nil .nil) (.node (some 846) .nil .nil)) (.node (some 195) (.node (some 707)
  .nil .nil) (.node (some 1094) .nil .nil)))) (.node (some 262) (.node (some 254) (.node (some 3)
  (.node (some 387) .nil .nil) (.node (some 782) .nil .nil)) (.node (some 131) (.node (some 643)
  .nil .nil) (.node (some 1030) .nil .nil))) (.node (some 3) (.node (some 3) (.node (some 515)
  .nil .nil) (.node (some 908) .nil .nil)) (.node (some 259) (.node (some 768) .nil .nil) (.node
  (some 1158) .nil .nil))))))))) (.node (some 3) (.node (some 250) (.node (some 256) (.node (some
  272) (.node (some 741) (.node (some 254) (.node (some 268) (.node (some 3) (.node (some 265)
  (.node (some 1164) .nil .nil) .nil) (.node (some 774) .nil .nil)) (.node (some 9) (.node (some
  521) .nil .nil) (.node (some 912) .nil .nil))) (.node (some 260) (.node (some 3) (.node (some
  393) .nil .nil) (.node (some 788) .nil .nil)) (.node (some 137) (.node (some 649) .nil .nil)
  (.node (some 1036) .nil .nil)))) (.node (some 261) (.node (some 3) (.node (some 366) (.node
  (some 329) (.node (some 1228) .nil .nil) .nil) (.node (some 846) .nil .nil)) (.node (some 73)
  (.node (some 585) .nil .nil) (.node (some 972) .nil .nil))) (.node (some 348) (.node (some 209)
  (.node (some 457) .nil .nil) (.node (some 852) .nil .nil)) (.node (some 201) (.node (some 713)
  .nil .nil) (.node (some 1100) .nil .nil))))) (.node (some 733) (.node (some 733) (.node (some
  262) (.node (some 334) (.node (some 297) (.node (some 1196) .nil .nil) .nil) (.node (some 814)
  .nil .nil)) (.node (some 41) (.node (some 553) .nil .nil) (.node (some 940) .nil .nil))) (.node
  (some 316) (.node (some 177) (.node (some 425) .nil .nil) (.node (some 820) .nil .nil)) (.node
  (some 169) (.node (some 681) .nil .nil) (.node (some 1068) .nil .nil)))) (.node (some 733)
  (.node (some 302) (.node (some 398) (.node (some 361) .nil .nil) (.node (some 758) .nil .nil))
  (.node (some 105) (.node (some 617) .nil .nil) (.node (some 1004) .nil .nil))) (.node (some 380)
  (.node (some 241) (.node (some 489) .nil .nil) (.node (some 883) .nil .nil)) (.node (some 233)
  (.node (some 745) .nil .nil) (.node (some 1132) .nil .nil)))))) (.node (some 733) (.node (some
  263) (.node (some 270) (.node (some 739) (.node (some 318) (.node (some 281) (.node (some 1180)
  .nil .nil) .nil) (.node (some 798) .nil .nil)) (.node (some 25) (.node (some 537) .nil .nil)
  (.node (some 924) .nil .nil))) (.node (some 733) (.node (some 166) (.node (some 409) .nil .nil)
  (.node (some 804) .nil .nil)) (.node (some 153) (.node (some 665) .nil .nil) (.node (some 1052)
  .nil .nil)))) (.node (some 733) (.node (some 286) (.node (some 382) (.node (some 345) (.node
  (some 1244) .nil .nil) .nil) (.node (some 861) .nil .nil)) (.node (some 89) (.node (some 601)
  .nil .nil) (.node (some 988) .nil .nil))) (.node (some 364) (.node (some 225) (.node (some 473)
  .nil .nil) (.node (some 867) .nil .nil)) (.node (some 217) (.node (some 729) .nil .nil) (.node
  (some 1116) .nil .nil))))) (.node (some 733) (.node (some 739) (.node (some 733) (.node (some
  350) (.node (some 313) (.node (some 1212) .nil .nil) .nil) (.node (some 830) .nil .nil)) (.node
  (some 57) (.node (some 569) .nil .nil) (.node (some 956) .nil .nil))) (.node (some 332) (.node
  (some 193) (.node (some 441) .nil .nil) (.node (some 836) .nil .nil)) (.node (some 185) (.node
  (some 697) .nil .nil) (.node (some 1084) .nil .nil)))) (.node (some 252) (.node (some 3) (.node
  (some 3) (.node (some 377) .nil .nil) (.node (some 774) .nil .nil)) (.node (some 121) (.node
  (some 633) .nil .nil) (.node (some 1020) .nil .nil))) (.node (some 396) (.node (some 3) (.node
  (some 505) .nil .nil) (.node (some 898) .nil .nil)) (.node (some 249) (.node (some 758) .nil
  .nil) (.node (some 1148) .nil .nil))))))) (.node (some 264) (.node (some 733) (.node (some 255)
  (.node (some 262) (.node (some 733) (.node (some 3) (.node (some 273) (.node (some 1172) .nil
  .nil) .nil) (.node (some 790) .nil .nil)) (.node (some 17) (.node (some 529) .nil .nil) (.node
  (some 916) .nil .nil))) (.node (some 268) (.node (some 3) (.node (some 401) .nil .nil) (.node
  (some 796) .nil .nil)) (.node (some 145) (.node (some 657) .nil .nil) (.node (some 1044) .nil
  .nil)))) (.node (some 269) (.node (some 118) (.node (some 374) (.node (some 337) (.node (some
  1236) .nil .nil) .nil) (.node (some 854) .nil .nil)) (.node (some 81) (.node (some 593) .nil
  .nil) (.node (some 980) .nil .nil))) (.node (some 356) (.node (some 217) (.node (some 465) .nil
  .nil) (.node (some 859) .nil .nil)) (.node (some 209) (.node (some 721) .nil .nil) (.node (some
  1108) .nil .nil))))) (.node (some 733) (.node (some 733) (.node (some 270) (.node (some 342)
  (.node (some 305) (.node (some 1204) .nil .nil) .nil) (.node (some 822) .nil .nil)) (.node (some
  49) (.node (some 561) .nil .nil) (.node (some 948) .nil .nil))) (.node (some 324) (.node (some
  185) (.node (some 433) .nil .nil) (.node (some 828) .nil .nil)) (.node (some 177) (.node (some
  689) .nil .nil) (.node (some 1076) .nil .nil)))) (.node (some 738) (.node (some 309) (.node
  (some 3) (.node (some 369) .nil .nil) (.node (some 766) .nil .nil)) (.node (some 113) (.node
  (some 625) .nil .nil) (.node (some 1012) .nil .nil))) (.node (some 388) (.node (some 737) (.node
  (some 497) .nil .nil) (.node (some 890) .nil .nil)) (.node (some 241) (.node (some 750) .nil
  .nil) (.node (some 1140) .nil .nil)))))) (.node (some 733) (.node (some 271) (.node (some 733)
  (.node (some 254) (.node (some 326) (.node (some 289) (.node (some 1188) .nil .nil) .nil) (.node
  (some 806) .nil .nil)) (.node (some 33) (.node (some 545) .nil .nil) (.node (some 932) .nil
  .nil))) (.node (some 741) (.node (some 169) (.node (some 417) .nil .nil) (.node (some 812) .nil
  .nil)) (.node (some 161) (.node (some 673) .nil .nil) (.node (some 1060) .nil .nil)))) (.node
  (some 733) (.node (some 294) (.node (some 390) (.node (some 353) .nil .nil) (.node (some 750)
  .nil .nil)) (.node (some 97) (.node (some 609) .nil .nil) (.node (some 996) .nil .nil))) (.node
  (some 372) (.node (some 233) (.node (some 481) .nil .nil) (.node (some 875) .nil .nil)) (.node
  (some 225) (.node (some 737) .nil .nil) (.node (some 1124) .nil .nil))))) (.node (some 740)
  (.node (some 253) (.node (some 737) (.node (some 358) (.node (some 321) (.node (some 1220) .nil
  .nil) .nil) (.node (some 838) .nil .nil)) (.node (some 65) (.node (some 577) .nil .nil) (.node
  (some 964) .nil .nil))) (.node (some 340) (.node (some 201) (.node (some 449) .nil .nil) (.node
  (some 844) .nil .nil)) (.node (some 193) (.node (some 705) .nil .nil) (.node (some 1092) .nil
  .nil)))) (.node (some 260) (.node (some 252) (.node (some 3) (.node (some 385) .nil .nil) (.node
  (some 780) .nil .nil)) (.node (some 129) (.node (some 641) .nil .nil) (.node (some 1028) .nil
  .nil))) (.node (some 403) (.node (some 3) (.node (some 513) .nil .nil) (.node (some 906) .nil
  .nil)) (.node (some 257) (.node (some 766) .nil .nil) (.node (some 1156) .nil .nil))))))))
  (.node (some 252) (.node (some 260) (.node (some 733) (.node (some 251) (.node (some 258) (.node
  (some 272) (.node (some 3) (.node (some 269) (.node (some 1168) .nil .nil) .nil) (.node (some
  786) .nil .nil)) (.node (some 13) (.node (some 525) .nil .nil) (.node (some 914) .nil .nil)))
  (.node (some 264) (.node (some 3) (.node (some 397) .nil .nil) (.node (some 792) .nil .nil))
  (.node (some 141) (.node (some 653) .nil .nil) (.node (some 1040) .nil .nil)))) (.node (some
  265) (.node (some 278) (.node (some 370) (.node (some 333) (.node (some 1232) .nil .nil) .nil)
  (.node (some 850) .nil .nil)) (.node (some 77) (.node (some 589) .nil .nil) (.node (some 976)
  .nil .nil))) (.node (some 352) (.node (some 213) (.node (some 461) .nil .nil) (.node (some 855)
  .nil .nil)) (.node (some 205) (.node (some 717) .nil .nil) (.node (some 1104) .nil .nil)))))
  (.node (some 733) (.node (some 733) (.node (some 266) (.node (some 338) (.node (some 301) (.node
  (some 1200) .nil .nil) .nil) (.node (some 818) .nil .nil)) (.node (some 45) (.node (some 557)
  .nil .nil) (.node (some 944) .nil .nil))) (.node (some 320) (.node (some 181) (.node (some 429)
  .nil .nil) (.node (some 824) .nil .nil)) (.node (some 173) (.node (some 685) .nil .nil) (.node
  (some 1072) .nil .nil)))) (.node (some 734) (.node (some 306) (.node (some 402) (.node (some
  365) .nil .nil) (.node (some 762) .nil .nil)) (.node (some 109) (.node (some 621) .nil .nil)
  (.node (some 1008) .nil .nil))) (.node (some 384) (.node (some 733) (.node (some 493) .nil .nil)
  (.node (some 886) .nil .nil)) (.node (some 237) (.node (some 747) .nil .nil) (.node (some 1136)
  .nil .nil)))))) (.node (some 733) (.node (some 267) (.node (some 3) (.node (some 3) (.node (some
  322) (.node (some 285) (.node (some 1184) .nil .nil) .nil) (.node (some 802) .nil .nil)) (.node
  (some 29) (.node (some 541) .nil .nil) (.node (some 928) .nil .nil))) (.node (some 737) (.node
  (some 166) (.node (some 413) .nil .nil) (.node (some 808) .nil .nil)) (.node (some 157) (.node
  (some 669) .nil .nil) (.node (some 1056) .nil .nil)))) (.node (some 733) (.node (some 290)
  (.node (some 386) (.node (some 349) (.node (some 1248) .nil .nil) .nil) (.node (some 747) .nil
  .nil)) (.node (some 93) (.node (some 605) .nil .nil) (.node (some 992) .nil .nil))) (.node (some
  368) (.node (some 229) (.node (some 477) .nil .nil) (.node (some 871) .nil .nil)) (.node (some
  221) (.node (some 733) .nil .nil) (.node (some 1120) .nil .nil))))) (.node (some 736) (.node
  (some 3) (.node (some 733) (.node (some 354) (.node (some 317) (.node (some 1216) .nil .nil)
  .nil) (.node (some 834) .nil .nil)) (.node (some 61) (.node (some 573) .nil .nil) (.node (some
  960) .nil .nil))) (.node (some 336) (.node (some 197) (.node (some 445) .nil .nil) (.node (some
  840) .nil .nil)) (.node (some 189) (.node (some 701) .nil .nil) (.node (some 1088) .nil .nil))))
  (.node (some 256) (.node (some 3) (.node (some 3) (.node (some 381) .nil .nil) (.node (some 777)
  .nil .nil)) (.node (some 125) (.node (some 637) .nil .nil) (.node (some 1024) .nil .nil)))
  (.node (some 400) (.node (some 3) (.node (some 509) .nil .nil) (.node (some 902) .nil .nil))
  (.node (some 253) (.node (some 762) .nil .nil) (.node (some 1152) .nil .nil))))))) (.node (some
  268) (.node (some 733) (.node (some 259) (.node (some 266) (.node (some 735) (.node (some 314)
  (.node (some 277) (.node (some 1176) .nil .nil) .nil) (.node (some 794) .nil .nil)) (.node (some
  21) (.node (some 533) .nil .nil) (.node (some 920) .nil .nil))) (.node (some 272) (.node (some
  163) (.node (some 405) .nil .nil) (.node (some 800) .nil .nil)) (.node (some 149) (.node (some
  661) .nil .nil) (.node (some 1048) .nil .nil)))) (.node (some 273) (.node (some 282) (.node
  (some 378) (.node (some 341) (.node (some 1240) .nil .nil) .nil) (.node (some 857) .nil .nil))
  (.node (some 85) (.node (some 597) .nil .nil) (.node (some 984) .nil .nil))) (.node (some 360)
  (.node (some 221) (.node (some 469) .nil .nil) (.node (some 863) .nil .nil)) (.node (some 213)
  (.node (some 725) .nil .nil) (.node (some 1112) .nil .nil))))) (.node (some 733) (.node (some
  735) (.node (some 3) (.node (some 346) (.node (some 309) (.node (some 1208) .nil .nil) .nil)
  (.node (some 826) .nil .nil)) (.node (some 53) (.node (some 565) .nil .nil) (.node (some 952)
  .nil .nil))) (.node (some 328) (.node (some 189) (.node (some 437) .nil .nil) (.node (some 832)
  .nil .nil)) (.node (some 181) (.node (some 693) .nil .nil) (.node (some 1080) .nil .nil))))
  (.node (some 2) (.node (some 3) (.node (some 3) (.node (some 373) .nil .nil) (.node (some 770)
  .nil .nil)) (.node (some 117) (.node (some 629) .nil .nil) (.node (some 1016) .nil .nil)))
  (.node (some 392) (.node (some 741) (.node (some 501) .nil .nil) (.node (some 894) .nil .nil))
  (.node (some 245) (.node (some 754) .nil .nil) (.node (some 1144) .nil .nil)))))) (.node (some
  737) (.node (some 3) (.node (some 733) (.node (some 258) (.node (some 330) (.node (some 293)
  (.node (some 1192) .nil .nil) .nil) (.node (some 810) .nil .nil)) (.node (some 37) (.node (some
  549) .nil .nil) (.node (some 936) .nil .nil))) (.node (some 3) (.node (some 173) (.node (some
  421) .nil .nil) (.node (some 816) .nil .nil)) (.node (some 165) (.node (some 677) .nil .nil)
  (.node (some 1064) .nil .nil)))) (.node (some 733) (.node (some 298) (.node (some 394) (.node
  (some 357) .nil .nil) (.node (some 754) .nil .nil)) (.node (some 101) (.node (some 613) .nil
  .nil) (.node (some 1000) .nil .nil))) (.node (some 376) (.node (some 237) (.node (some 485) .nil
  .nil) (.node (some 879) .nil .nil)) (.node (some 229) (.node (some 741) .nil .nil) (.node (some
  1128) .nil .nil))))) (.node (some 251) (.node (some 257) (.node (some 741) (.node (some 362)
  (.node (some 325) (.node (some 1224) .nil .nil) .nil) (.node (some 842) .nil .nil)) (.node (some
  69) (.node (some 581) .nil .nil) (.node (some 968) .nil .nil))) (.node (some 344) (.node (some
  205) (.node (some 453) .nil .nil) (.node (some 848) .nil .nil)) (.node (some 197) (.node (some
  709) .nil .nil) (.node (some 1096) .nil .nil)))) (.node (some 264) (.node (some 256) (.node
  (some 3) (.node (some 389) .nil .nil) (.node (some 784) .nil .nil)) (.node (some 133) (.node
  (some 645) .nil .nil) (.node (some 1032) .nil .nil))) (.node (some 3) (.node (some 5) (.node
  (some 517) .nil .nil) (.node (some 910) .nil .nil)) (.node (some 261) (.node (some 770) .nil
  .nil) (.node (some 1160) .nil .nil)))))))))))

set_option maxRecDepth 100000 in
theorem mT_ok : mT.holds 0 phiT = true := by decide +kernel

theorem phiT_length : phiT.length = 2137 := by decide +kernel

/-- `m` with its pc map read from the trie: the same map (`m_eq`),
for the kernel's evaluation only. -/
def mF : RMap :=
  { keepW := m.keepW, keepL := m.keepL, φ := fun p => (mT.idx 2137 p).getD 1251 }

theorem m_eq : m = mF := by
  show RMap.mk m.keepW m.keepL m.φ = _
  unfold mF
  congr 1
  funext p
  rw [Tr.idx_eq mT_ok phiT_length]
  rfl

/-- Where fd.lean's round begins. -/
def roundAt : Nat := 764

/-- The six calls' arm: where fd.lean's sixth operation is chosen
(the ghost), its test for a table, and each call's test for a file
after its get. -/
def glueOp6 : Nat := 7
def glueTab6 : Nat := 8
def glueNull : List Nat := [35, 92, 149, 206, 263, 301, 399]

/-- sys_close's arm: where fd.lean's seventh operation is chosen, its
test for a table, the call's own assignment of the table, its test of
it, the branch that test never takes, and the round's end. -/
def glueOp7 : Nat := 323
def glueTab7 : Nat := 324
def glueSame : Nat := 327
def glueBrF : Nat := 328
def glueDead : List Nat := [329, 330]
def glueTail : Nat := 362
/-- sys_dup's and sys_fcntl's places. In sys_dup's arm: the ghost
that makes the request F_DUPFD, where fd.lean's operation chooses
its request; the ghost at the install, where it chooses that the
file refuses nothing and walks its two tests of the request to the
install. In each call, the test of the install's result. -/
def glueCmd0 : Nat := 1510
def gluePa : Nat := 1540
def glueBrJ : Nat := 1612
def glueBr : Nat := 1734
def glueBrs : List Nat := [glueBrJ, glueBr]
/-- In each of the six calls, after its put: where fd.lean's round
makes its second choice (the second of the three ghosts). -/
def glueXo : List Nat := [66, 123, 180, 237, 276, 318, 410, 750]

/-- sys_dup2's and sys_dup3's places (grain c17). At the first call on the table,
the ghost where fd.lean's program chooses its sixth operation (the
lookup, when the descriptors are equal) or its eighth (fd_dup2); the
assignments that hand over the descriptors the call compared, where
that operation chooses them; the round's end after fd_dup2. The test
for a file after the lookup and the second choice after the put are
the six calls' (`glueNull`, `glueXo`). -/
def glueW6 : List Nat := [374]
def glueW8 : List Nat := [414, 524]
def glueCh : List Nat := [376, 416, 417, 526, 527]
def glueT403 : List Nat := [506, 616]

/-- sys_openat's places (grain c17): the ghost at the open where
fd.lean's program chooses its fifth operation; the text's test of
the open's answer, where fd.lean's operation tests its exchange; the
test of the install's answer, where it tests its own; the ghost
after the put's record of the file, where its round walks to its
drop. Its put's second choice is the six calls' (`glueXo`). -/
def glueW5 : List Nat := [653]
def glueGO : Nat := 663
def glueGI : Nat := 739
def glueGN : Nat := 741

/-- From the open's answer to the text's test of it. -/
def inGO (p : Nat) : Bool := 658 ≤ p && p ≤ 663

/-- Inside the arms of the calls that first take the table in the
middle of their text, past the arm's test for one. -/
def inTab (p : Nat) : Bool :=
  (369 ≤ p && p ≤ 507) || (514 ≤ p && p ≤ 617) || (620 ≤ p && p ≤ 761)

/-! The glue instructions are what the simulation's lemmas take them
to be, and stand where they say. -/

theorem roundAt_ok : progL[roundAt]? = some (.choose "op" (.lit 13)) ∧ m.φ roundAt = 3 := by
  decide +kernel

theorem glueOp6_ok :
    progL[glueOp6]? = some (.assign "op" (.lit 6)) ∧ m.φ glueOp6 = 3 ∧ m.φ (glueOp6 + 1) = 248 := by
  decide +kernel

theorem glueTab6_ok :
    ∃ q, progL[glueTab6]? = some (.br (.ne (.var "tab") (.lit 0)) q) ∧ m.φ glueTab6 = 248 ∧
      m.φ (glueTab6 + 1) = 249 ∧ m.φ q = 3 :=
  ⟨321, by decide +kernel⟩

def nullAt (p : Nat) : Bool :=
  match progL[p]? with
  | some (.br c q) =>
      c == .eq (.var "f") (.sym "NULL" 0) && m.φ p == 273 && m.φ (p + 1) == 3 && m.φ q == 733
  | _ => false

theorem glueNull_ok : glueNull.all nullAt = true := by decide +kernel

theorem glueOp7_ok :
    progL[glueOp7]? = some (.assign "op" (.lit 7)) ∧ m.φ glueOp7 = 3 ∧ m.φ (glueOp7 + 1) = 276 := by
  decide +kernel

theorem glueTab7_ok :
    ∃ q, progL[glueTab7]? = some (.br (.ne (.var "tab") (.lit 0)) q) ∧ m.φ glueTab7 = 276 ∧
      m.φ (glueTab7 + 1) = 277 ∧ m.φ q = 3 :=
  ⟨364, by decide +kernel⟩

theorem glueSame_ok :
    progL[glueSame]? = some (.assign "fdt" (.var "tab")) ∧ m.φ glueSame = 279 ∧
      m.φ (glueSame + 1) = 279 := by
  decide +kernel

theorem glueBrF_ok :
    ∃ q, progL[glueBrF]? = some (.br (.eq (.var "fdt") (.sym "NULL" 0)) q) ∧ m.φ glueBrF = 279 ∧
      m.φ q = 279 :=
  ⟨331, by decide +kernel⟩

theorem glueDead_ok : glueDead.all (fun p => m.φ p == 118) = true := by decide +kernel

theorem glueTail_ok :
    progL[glueTail]? = some (.assign "g_" (.lit 0)) ∧ m.φ glueTail = 309 ∧
      m.φ (glueTail + 1) = 3 := by
  decide +kernel

def xoAt (p : Nat) : Bool :=
  progL[p]? == some (.assign "g_" (.lit 0)) && m.φ p == 741 && m.φ (p + 1) == 2

theorem glueXo_ok : glueXo.all xoAt = true := by decide +kernel

theorem glueCmd0_ok :
    progL[glueCmd0]? = some (.assign "cmd" (.lit 0)) ∧ m.φ glueCmd0 = 747 ∧
      m.φ (glueCmd0 + 1) = 748 := by
  decide +kernel

theorem gluePa_ok :
    progL[gluePa]? = some (.assign "rf" (.lit 0)) ∧ m.φ gluePa = 775 ∧ m.φ (gluePa + 1) = 785 := by
  decide +kernel

/-- IS_ERR of the caller's result, fdtab.lean's `isErr`. -/
def isErrCr : Cond := .lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")

theorem glueBr_ok :
    ∃ q, progL[glueBr]? = some (.br isErrCr q) ∧ m.φ glueBr = 855 ∧ m.φ (glueBr + 1) = 856 ∧
      m.φ q = 863 :=
  ⟨1742, by decide +kernel⟩

theorem glueBrJ_ok :
    ∃ q, progL[glueBrJ]? = some (.br isErrCr q) ∧ m.φ glueBrJ = 855 ∧ m.φ (glueBrJ + 1) = 856 ∧
      m.φ q = 921 :=
  ⟨1621, by decide +kernel⟩

def walkAt (j q : Nat) (p : Nat) : Bool :=
  progL[p]? == some (.assign "op" (.lit j)) && m.φ p == 3 && m.φ (p + 1) == q && inTab p

theorem glueW6_ok : glueW6.all (walkAt 6 249) = true := by decide +kernel
theorem glueW8_ok : glueW8.all (walkAt 8 313) = true := by decide +kernel

/-- A descriptor the test picked, handed to the place where fd.lean's
operation chooses one. -/
def chAt (p : Nat) : Bool :=
  match progL[p]? with
  | some (.assign x (.var y)) =>
      (y == "xo" || y == "xn") && Fdg.progPL[m.φ p]? == some (.choose x (.lit 1025)) &&
        m.φ (p + 1) == m.φ p + 1 && m.keepL x
  | _ => false

theorem glueCh_ok : glueCh.all chAt = true := by decide +kernel

def t403At (p : Nat) : Bool :=
  progL[p]? == some (.assign "g_" (.lit 0)) && m.φ p == 403 && m.φ (p + 1) == 3

theorem glueT403_ok : glueT403.all t403At = true := by decide +kernel

theorem glueW5_ok : glueW5.all (walkAt 5 163) = true := by decide +kernel

/-- `!IS_ERR` of the caller's result, opencall.lean's `notErr`. -/
def notErrCr : Cond := .lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)

theorem glueGO_ok :
    ∃ q, progL[glueGO]? = some (.br notErrCr q) ∧ m.φ glueGO = 166 ∧ m.φ (glueGO + 1) = 167 ∧
      m.φ q = 3 ∧ inTab glueGO = true :=
  ⟨754, by decide +kernel⟩

theorem glueGI_ok :
    ∃ q, progL[glueGI]? = some (.br isErrCr q) ∧ m.φ glueGI = 241 ∧ m.φ (glueGI + 1) = 243 ∧
      m.φ q = 3 :=
  ⟨753, by decide +kernel⟩

theorem glueGN_ok :
    progL[glueGN]? = some (.assign "g_" (.lit 0)) ∧ m.φ glueGN = 244 ∧ m.φ (glueGN + 1) = 733 := by
  decide +kernel

/-- The open's answer, the one assignment to it. -/
def enfI : Instr := .assign "cr" enfE

/-- One instruction's kind. -/
def cls (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
      stutterOK m p ins || matchOK m Fdg.progPL p ins || p == glueOp6 || p == glueTab6 ||
        glueNull.contains p || p == glueOp7 || p == glueTab7 || p == glueSame || p == glueBrF ||
        p == glueTail || glueDead.contains p || glueXo.contains p || p == glueCmd0 ||
        p == gluePa || p == glueBr || p == glueBrJ || glueW6.contains p || glueW8.contains p ||
        glueCh.contains p || glueT403.contains p || glueW5.contains p || p == glueGO ||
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
def inCall (p : Nat) : Bool := p < roundAt && 733 ≤ m.φ p && m.φ p ≤ 738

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
  stutterOK m p ins || matchOK m Fdg.progPL p ins || p == glueOp6 || p == glueTab6 ||
    glueNull.contains p || p == glueOp7 || p == glueTab7 || p == glueSame || p == glueBrF ||
    p == glueTail || glueDead.contains p || glueXo.contains p || p == glueCmd0 ||
    p == gluePa || p == glueBr || p == glueBrJ || glueW6.contains p || glueW8.contains p ||
    glueCh.contains p || glueT403.contains p || glueW5.contains p || p == glueGO ||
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
theorem all_chunk14 : (List.range' 1400 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk15 : (List.range' 1500 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk16 : (List.range' 1600 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk17 : (List.range' 1700 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk18 : (List.range' 1800 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk19 : (List.range' 1900 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk20 : (List.range' 2000 100).all allAt = true := by all_chunk
set_option maxRecDepth 100000 in
theorem all_chunk21 : (List.range' 2100 37).all allAt = true := by all_chunk

theorem all_at (p : Nat) (hp : p < 2137) : allAt p = true := by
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
  by_cases h14 : p < 1500
  · exact List.all_eq_true.1 all_chunk14 p (hmem 1400 100 (by omega) (by omega))
  by_cases h15 : p < 1600
  · exact List.all_eq_true.1 all_chunk15 p (hmem 1500 100 (by omega) (by omega))
  by_cases h16 : p < 1700
  · exact List.all_eq_true.1 all_chunk16 p (hmem 1600 100 (by omega) (by omega))
  by_cases h17 : p < 1800
  · exact List.all_eq_true.1 all_chunk17 p (hmem 1700 100 (by omega) (by omega))
  by_cases h18 : p < 1900
  · exact List.all_eq_true.1 all_chunk18 p (hmem 1800 100 (by omega) (by omega))
  by_cases h19 : p < 2000
  · exact List.all_eq_true.1 all_chunk19 p (hmem 1900 100 (by omega) (by omega))
  by_cases h20 : p < 2100
  · exact List.all_eq_true.1 all_chunk20 p (hmem 2000 100 (by omega) (by omega))
  exact List.all_eq_true.1 all_chunk21 p (hmem 2100 37 (by omega) (by omega))

theorem cls_all (p : Nat) (hp : p < 2137) :
    cls p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem rec_at (p : Nat) (hp : p < 2137) :
    recG (glueNull ++ [glueGN]) "pf" "f" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem cr_at (p : Nat) (hp : p < 2137) :
    recG (glueBrs ++ [glueGI]) "cr" "r" p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem cmd_at (p : Nat) (hp : p < 2137) :
    cmdAt p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem tab_at (p : Nat) (hp : p < 2137) :
    regOK progL inTab ["tab"] eTab p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.1.2

theorem xo_at (p : Nat) (hp : p < 2137) :
    regOK progL (fun _ => true) ["xo", "xn"] eCh p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.1.2

theorem go_at (p : Nat) (hp : p < 2137) :
    regOK progL inGO ["cr", "ok"] (fun p ins q => ins == enfI && q == p + 1) p = true := by
  have h := all_at p hp
  simp only [allAt, Bool.and_eq_true] at h
  exact h.2

/-! ## Three facts of fd.lean's own text

Regions of fd.lean's program, read in files/calls_fd_sim.lean with its
invariant at the places that enter them (`r241_inv`, `f_inv`,
`pf_inv`): the install's answer in its fifth operation, where its
three ways out meet, is a slot or an error; from that operation's
`f = nf` to the drop it walks to, the file is one; through the
round's drop of a file, the file to drop is one. -/

def eR241 (p : Nat) (_ : Instr) (_ : Nat) : Bool := p == 194 || p == 239 || p == 240 || p == 232
def eF168 (p : Nat) (_ : Instr) (_ : Nat) : Bool := p == 168
def ePf (p : Nat) (_ : Instr) (q : Nat) : Bool := p == 731 && q == 732

def absAt (p : Nat) : Bool :=
  regOK Fdg.progPL (fun q => q == 241 || q == 233) ["r"] eR241 p &&
    regOK Fdg.progPL (fun q => 169 ≤ q && q ≤ 244) ["f"] eF168 p &&
    regOK Fdg.progPL (fun q => 732 ≤ q && q ≤ 738) ["pf"] ePf p

def absIns (p : Nat) (ins : Instr) : Bool :=
  regI (fun q => q == 241 || q == 233) ["r"] eR241 p ins &&
    regI (fun q => 169 ≤ q && q ≤ 244) ["f"] eF168 p ins &&
    regI (fun q => 732 ≤ q && q ≤ 738) ["pf"] ePf p ins

/-- `absAt`'s chunks, down fd.lean's listing. -/
theorem all_absAt (lo n : Nat)
    (h : seqAll (fun p ins => absIns p ins) lo ((Fdg.progPL.drop lo).take n) = true) :
    (List.range' lo n).all absAt = true :=
  all_range'_seq (L := Fdg.progPL) (f := fun p ins => absIns p ins)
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
theorem abs_chunk8 : (List.range' 800 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk9 : (List.range' 900 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk10 : (List.range' 1000 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk11 : (List.range' 1100 100).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel
set_option maxRecDepth 100000 in
theorem abs_chunk12 : (List.range' 1200 51).all absAt = true := by
  refine all_absAt _ _ ?_; decide +kernel

theorem abs_at (p : Nat) (hp : p < 1251) : absAt p = true := by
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
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 abs_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 abs_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 abs_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 abs_chunk11 p (hmem 1100 100 (by omega) (by omega))
  exact List.all_eq_true.1 abs_chunk12 p (hmem 1200 51 (by omega) (by omega))

end Files.CallsFdg
