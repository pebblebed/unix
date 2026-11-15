-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_vn
import model.Sim
import model.Trie

/-!
# files/calls_vn_tab.lean

The joined program of files/calls_vn.lean and its pc map onto
files/vnode.lean's program, as literals, and the checks of them the
kernel runs (PLAN.md, grains c22 and c23; files/calls_fd_tab.lean is the
descriptor side's): every instruction of the joined program is a
stutter (it writes no word and no local vnode.lean's program has), a
match (vnode.lean's own instruction at the mapped place) or one of
three kinds of named place, each recognised by its text
(`namedOK`); and the one fact of the joined text the simulation
needs, that a set of places is entered only with an empty hand
(`hand_at`). files/calls_vn_sim.lean argues the named places and is
the simulation.

The literals are written by files/calls_vn_phi.py, which walks the
two listings together; nothing of it is trusted: `cls_all` is the
check of every instruction against the map, by evaluation, down the
listing in chunks with the map read from a trie (model/Trie.lean).

The named places:

* `op = j` (files/calls_vn.lean's `go`): the joined program stands
  where vnode.lean's is at its `choose` of the operation (1), and
  next where that program's operation `j` begins (`goPc`);
* `lk = 0` (`lkPick`): at vnode.lean's choice of which lookup (234),
  next past it;
* `t_ = 0` (`noStart`): at vnode.lean's test for a start to put
  (424), next where that test goes with none (437).
-/

set_option warningAsError true

namespace Files.CallsVn
open Model

set_option maxRecDepth 100000 in
-- BEGIN prog
def progL : List Instr :=
    [
      .br .tt 4761,   -- 0
      .choose "again" (.lit 2),   -- 1
      .br (.ne (.var "again") (.lit 0)) 4164,   -- 2
      .br (.and (.eq (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 4162,   -- 3
      .choose "dirfd" (.lit 18446744073709551616),   -- 4
      .choose "atflags" (.lit 18446744073709551616),   -- 5
      .choose "mode" (.lit 18446744073709551616),   -- 6
      .choose "flags" (.lit 18446744073709551616),   -- 7
      .choose "n" (.lit 18446744073709551616),   -- 8
      .choose "kind" (.lit 6),   -- 9
      .br (.eq (.var "kind") (.lit 0)) 838,   -- 10
      .choose "ce" (.lit 2),   -- 11
      .br (.ne (.var "ce") (.lit 0)) 297,   -- 12
      .choose "a" (.lit 2),   -- 13
      .br (.eq (.var "a") (.lit 0)) 17,   -- 14
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 15
      .jmp 296,   -- 16
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 219,   -- 17
      .assign "op" (.lit 13),   -- 18
      .assign "ls" (.var "hv"),   -- 19
      .assign "lk" (.lit 0),   -- 20
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 36,   -- 21
      .choose "root" (.lit 4),   -- 22
      .br (.ne (.var "root") (.lit 0)) 26,   -- 23
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 24
      .jmp 26,   -- 25
      .br (.ne (.var "root") (.sym "NULL" 0)) 35,   -- 26
      .br (.ne (.var "ls") (.sym "NULL" 0)) 31,   -- 27
      .assign "start" (.var "ls"),   -- 28
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 29
      .jmp 34,   -- 30
      .choose "start" (.lit 3),   -- 31
      .assign "start" (.add (.var "start") (.lit 1)),   -- 32
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 33
      .jmp 35,   -- 34
      .jmp 46,   -- 35
      .choose "m" (.lit 3),   -- 36
      .load "x" (Ref.at "mroot" (.var "m")),   -- 37
      .br (.ne (.var "x") (.sym "NULL" 0)) 41,   -- 38
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 39
      .jmp 41,   -- 40
      .assign "root" (.var "x"),   -- 41
      .br (.ne (.var "root") (.sym "NULL" 0)) 46,   -- 42
      .assign "start" (.var "root"),   -- 43
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 44
      .jmp 46,   -- 45
      .br (.ne (.var "root") (.sym "NULL" 0)) 209,   -- 46
      .assign "cur" (.var "start"),   -- 47
      .choose "wk" (.lit 2),   -- 48
      .br (.ne (.var "wk") (.lit 0)) 62,   -- 49
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 50
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 51
      .br (.ne (.var "sn") (.var "ov")) 56,   -- 52
      .assign "ov" (.var "sn"),   -- 53
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 54
      .jmp 52,   -- 55
      .br (.eq (.var "ov") (.lit 1)) 59,   -- 56
      .prim "vnode_release(cur)",   -- 57
      .jmp 59,   -- 58
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 59
      .assign "cur" (.var "root"),   -- 60
      .jmp 62,   -- 61
      .br .tt 199,   -- 62
      .choose "wk" (.lit 5),   -- 63
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 69,   -- 64
      .assign "w" (.var "cur"),   -- 65
      .assign "r" (.lit 0),   -- 66
      .jmp 199,   -- 67
      .jmp 69,   -- 68
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 82,   -- 69
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 70
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 71
      .br (.ne (.var "sn") (.var "ov")) 76,   -- 72
      .assign "ov" (.var "sn"),   -- 73
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 74
      .jmp 72,   -- 75
      .br (.eq (.var "ov") (.lit 1)) 79,   -- 76
      .prim "vnode_release(cur)",   -- 77
      .jmp 79,   -- 78
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 79
      .jmp 199,   -- 80
      .jmp 82,   -- 81
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 95,   -- 82
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 83
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 84
      .br (.ne (.var "sn") (.var "ov")) 89,   -- 85
      .assign "ov" (.var "sn"),   -- 86
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 87
      .jmp 85,   -- 88
      .br (.eq (.var "ov") (.lit 1)) 92,   -- 89
      .prim "vnode_release(cur)",   -- 90
      .jmp 92,   -- 91
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 92
      .jmp 199,   -- 93
      .jmp 95,   -- 94
      .assign "dir" (.var "cur"),   -- 95
      .choose "sk" (.lit 4),   -- 96
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 110,   -- 97
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 98
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 99
      .br (.ne (.var "sn") (.var "ov")) 104,   -- 100
      .assign "ov" (.var "sn"),   -- 101
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 102
      .jmp 100,   -- 103
      .br (.eq (.var "ov") (.lit 1)) 107,   -- 104
      .prim "vnode_release(dir)",   -- 105
      .jmp 107,   -- 106
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 107
      .jmp 177,   -- 108
      .jmp 110,   -- 109
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 115,   -- 110
      .assign "w" (.var "dir"),   -- 111
      .assign "r" (.lit 0),   -- 112
      .jmp 177,   -- 113
      .jmp 115,   -- 114
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 139,   -- 115
      .choose "m" (.lit 3),   -- 116
      .br (.ne (.var "m") (.sym "NULL" 0)) 138,   -- 117
      .load "x" (Ref.at "mcov" (.var "m")),   -- 118
      .br (.ne (.var "x") (.sym "NULL" 0)) 122,   -- 119
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 120
      .jmp 122,   -- 121
      .assign "c" (.var "x"),   -- 122
      .br (.ne (.var "c") (.sym "NULL" 0)) 136,   -- 123
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 124
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 125
      .br (.ne (.var "sn") (.var "ov")) 130,   -- 126
      .assign "ov" (.var "sn"),   -- 127
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 128
      .jmp 126,   -- 129
      .br (.eq (.var "ov") (.lit 1)) 133,   -- 130
      .prim "vnode_release(dir)",   -- 131
      .jmp 133,   -- 132
      .assign "dir" (.var "c"),   -- 133
      .choose "m" (.lit 3),   -- 134
      .jmp 137,   -- 135
      .assign "m" (.sym "NULL" 0),   -- 136
      .jmp 117,   -- 137
      .jmp 139,   -- 138
      .choose "w" (.lit 4),   -- 139
      .br (.ne (.var "w") (.lit 0)) 144,   -- 140
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 141
      .assign "r" (.lit 0),   -- 142
      .jmp 145,   -- 143
      .assign "r" (.lit 1),   -- 144
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 145
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 146
      .br (.ne (.var "sn") (.var "ov")) 151,   -- 147
      .assign "ov" (.var "sn"),   -- 148
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 149
      .jmp 147,   -- 150
      .br (.eq (.var "ov") (.lit 1)) 154,   -- 151
      .prim "vnode_release(dir)",   -- 152
      .jmp 154,   -- 153
      .br (.ne (.var "r") (.lit 0)) 157,   -- 154
      .jmp 177,   -- 155
      .jmp 157,   -- 156
      .choose "m" (.lit 3),   -- 157
      .br (.ne (.var "m") (.sym "NULL" 0)) 177,   -- 158
      .load "x" (Ref.at "mroot" (.var "m")),   -- 159
      .br (.ne (.var "x") (.sym "NULL" 0)) 163,   -- 160
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 161
      .jmp 163,   -- 162
      .assign "c" (.var "x"),   -- 163
      .br (.ne (.var "c") (.sym "NULL" 0)) 176,   -- 164
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 165
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 166
      .br (.ne (.var "sn") (.var "ov")) 171,   -- 167
      .assign "ov" (.var "sn"),   -- 168
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 169
      .jmp 167,   -- 170
      .br (.eq (.var "ov") (.lit 1)) 174,   -- 171
      .prim "vnode_release(w)",   -- 172
      .jmp 174,   -- 173
      .assign "w" (.var "c"),   -- 174
      .jmp 176,   -- 175
      .jmp 177,   -- 176
      .br (.ne (.var "r") (.lit 0)) 180,   -- 177
      .jmp 199,   -- 178
      .jmp 180,   -- 179
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 197,   -- 180
      .choose "nd" (.lit 2),   -- 181
      .br (.ne (.var "nd") (.lit 0)) 195,   -- 182
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 183
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 184
      .br (.ne (.var "sn") (.var "ov")) 189,   -- 185
      .assign "ov" (.var "sn"),   -- 186
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 187
      .jmp 185,   -- 188
      .br (.eq (.var "ov") (.lit 1)) 192,   -- 189
      .prim "vnode_release(w)",   -- 190
      .jmp 192,   -- 191
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 192
      .jmp 199,   -- 193
      .jmp 196,   -- 194
      .jmp 199,   -- 195
      .jmp 197,   -- 196
      .assign "cur" (.var "w"),   -- 197
      .jmp 62,   -- 198
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 199
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 200
      .br (.ne (.var "sn") (.var "ov")) 205,   -- 201
      .assign "ov" (.var "sn"),   -- 202
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 203
      .jmp 201,   -- 204
      .br (.eq (.var "ov") (.lit 1)) 208,   -- 205
      .prim "vnode_release(root)",   -- 206
      .jmp 208,   -- 207
      .jmp 210,   -- 208
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 209
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 210
      .assign "t_" (.lit 0),   -- 211
      .br (.eq (.var "r") (.lit 0)) 215,   -- 212
      .assign "hv" (.var "w"),   -- 213
      .jmp 215,   -- 214
      .assign "h_" (.lit 0),   -- 215
      .assign "h_" (.lit 0),   -- 216
      .assign "h_" (.lit 0),   -- 217
      .jmp 296,   -- 218
      .assign "op" (.lit 7),   -- 219
      .br (.eq (.var "hf") (.lit 0)) 231,   -- 220
      .choose "mf" (.lit 3),   -- 221
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 222
      .load "e" (Ref.at "fext" (.var "mf")),   -- 223
      .br (.ne (.var "e") (.lit 0)) 230,   -- 224
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 225
      .br (.eq (.var "ok") (.var "e")) 229,   -- 226
      .assign "hf" (.var "mf"),   -- 227
      .jmp 229,   -- 228
      .jmp 230,   -- 229
      .jmp 231,   -- 230
      .assign "h_" (.lit 0),   -- 231
      .assign "h_" (.lit 0),   -- 232
      .assign "h_" (.lit 0),   -- 233
      .assign "op" (.lit 6),   -- 234
      .br (.ne (.var "hf") (.lit 0)) 240,   -- 235
      .assign "f" (.var "hf"),   -- 236
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 237
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 238
      .jmp 240,   -- 239
      .assign "h_" (.lit 0),   -- 240
      .assign "h_" (.lit 0),   -- 241
      .assign "h_" (.lit 0),   -- 242
      .assign "cf" (.var "hf"),   -- 243
      .br (.eq (.var "cf") (.sym "NULL" 0)) 247,   -- 244
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 245
      .jmp 296,   -- 246
      .assign "op" (.lit 9),   -- 247
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 256,   -- 248
      .assign "f" (.var "hf"),   -- 249
      .load "x" (Ref.at "fv" (.var "f")),   -- 250
      .br (.ne (.var "x") (.sym "NULL" 0)) 254,   -- 251
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 252
      .jmp 254,   -- 253
      .assign "hv" (.var "x"),   -- 254
      .jmp 256,   -- 255
      .assign "h_" (.lit 0),   -- 256
      .assign "h_" (.lit 0),   -- 257
      .assign "h_" (.lit 0),   -- 258
      .assign "cv" (.var "hv"),   -- 259
      .br (.eq (.var "cv") (.sym "NULL" 0)) 263,   -- 260
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 261
      .jmp 265,   -- 262
      .assign "cr" (.lit 0),   -- 263
      .assign "g_" (.lit 0),   -- 264
      .assign "op" (.lit 8),   -- 265
      .br (.ne (.var "hf") (.lit 0)) 293,   -- 266
      .assign "f" (.var "hf"),   -- 267
      .assign "hf" (.lit 0),   -- 268
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 269
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 270
      .br (.ne (.var "sn") (.var "ov")) 275,   -- 271
      .assign "ov" (.var "sn"),   -- 272
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 273
      .jmp 271,   -- 274
      .br (.ne (.var "ov") (.lit 1)) 278,   -- 275
      .jmp 292,   -- 276
      .jmp 278,   -- 277
      .prim "file_release(f)",   -- 278
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 279
      .br (.ne (.var "x") (.sym "NULL" 0)) 291,   -- 280
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 281
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 282
      .br (.ne (.var "sn") (.var "ov")) 287,   -- 283
      .assign "ov" (.var "sn"),   -- 284
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 285
      .jmp 283,   -- 286
      .br (.eq (.var "ov") (.lit 1)) 290,   -- 287
      .prim "vnode_release(x)",   -- 288
      .jmp 290,   -- 289
      .jmp 291,   -- 290
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 291
      .jmp 293,   -- 292
      .assign "h_" (.lit 0),   -- 293
      .assign "h_" (.lit 0),   -- 294
      .assign "h_" (.lit 0),   -- 295
      .jmp 816,   -- 296
      .choose "b" (.lit 2),   -- 297
      .br (.ne (.var "b") (.lit 0)) 500,   -- 298
      .assign "op" (.lit 13),   -- 299
      .assign "ls" (.var "hv"),   -- 300
      .assign "lk" (.lit 0),   -- 301
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 317,   -- 302
      .choose "root" (.lit 4),   -- 303
      .br (.ne (.var "root") (.lit 0)) 307,   -- 304
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 305
      .jmp 307,   -- 306
      .br (.ne (.var "root") (.sym "NULL" 0)) 316,   -- 307
      .br (.ne (.var "ls") (.sym "NULL" 0)) 312,   -- 308
      .assign "start" (.var "ls"),   -- 309
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 310
      .jmp 315,   -- 311
      .choose "start" (.lit 3),   -- 312
      .assign "start" (.add (.var "start") (.lit 1)),   -- 313
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 314
      .jmp 316,   -- 315
      .jmp 327,   -- 316
      .choose "m" (.lit 3),   -- 317
      .load "x" (Ref.at "mroot" (.var "m")),   -- 318
      .br (.ne (.var "x") (.sym "NULL" 0)) 322,   -- 319
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 320
      .jmp 322,   -- 321
      .assign "root" (.var "x"),   -- 322
      .br (.ne (.var "root") (.sym "NULL" 0)) 327,   -- 323
      .assign "start" (.var "root"),   -- 324
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 325
      .jmp 327,   -- 326
      .br (.ne (.var "root") (.sym "NULL" 0)) 490,   -- 327
      .assign "cur" (.var "start"),   -- 328
      .choose "wk" (.lit 2),   -- 329
      .br (.ne (.var "wk") (.lit 0)) 343,   -- 330
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 331
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 332
      .br (.ne (.var "sn") (.var "ov")) 337,   -- 333
      .assign "ov" (.var "sn"),   -- 334
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 335
      .jmp 333,   -- 336
      .br (.eq (.var "ov") (.lit 1)) 340,   -- 337
      .prim "vnode_release(cur)",   -- 338
      .jmp 340,   -- 339
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 340
      .assign "cur" (.var "root"),   -- 341
      .jmp 343,   -- 342
      .br .tt 480,   -- 343
      .choose "wk" (.lit 5),   -- 344
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 350,   -- 345
      .assign "w" (.var "cur"),   -- 346
      .assign "r" (.lit 0),   -- 347
      .jmp 480,   -- 348
      .jmp 350,   -- 349
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 363,   -- 350
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 351
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 352
      .br (.ne (.var "sn") (.var "ov")) 357,   -- 353
      .assign "ov" (.var "sn"),   -- 354
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 355
      .jmp 353,   -- 356
      .br (.eq (.var "ov") (.lit 1)) 360,   -- 357
      .prim "vnode_release(cur)",   -- 358
      .jmp 360,   -- 359
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 360
      .jmp 480,   -- 361
      .jmp 363,   -- 362
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 376,   -- 363
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 364
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 365
      .br (.ne (.var "sn") (.var "ov")) 370,   -- 366
      .assign "ov" (.var "sn"),   -- 367
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 368
      .jmp 366,   -- 369
      .br (.eq (.var "ov") (.lit 1)) 373,   -- 370
      .prim "vnode_release(cur)",   -- 371
      .jmp 373,   -- 372
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 373
      .jmp 480,   -- 374
      .jmp 376,   -- 375
      .assign "dir" (.var "cur"),   -- 376
      .choose "sk" (.lit 4),   -- 377
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 391,   -- 378
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 379
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 380
      .br (.ne (.var "sn") (.var "ov")) 385,   -- 381
      .assign "ov" (.var "sn"),   -- 382
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 383
      .jmp 381,   -- 384
      .br (.eq (.var "ov") (.lit 1)) 388,   -- 385
      .prim "vnode_release(dir)",   -- 386
      .jmp 388,   -- 387
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 388
      .jmp 458,   -- 389
      .jmp 391,   -- 390
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 396,   -- 391
      .assign "w" (.var "dir"),   -- 392
      .assign "r" (.lit 0),   -- 393
      .jmp 458,   -- 394
      .jmp 396,   -- 395
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 420,   -- 396
      .choose "m" (.lit 3),   -- 397
      .br (.ne (.var "m") (.sym "NULL" 0)) 419,   -- 398
      .load "x" (Ref.at "mcov" (.var "m")),   -- 399
      .br (.ne (.var "x") (.sym "NULL" 0)) 403,   -- 400
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 401
      .jmp 403,   -- 402
      .assign "c" (.var "x"),   -- 403
      .br (.ne (.var "c") (.sym "NULL" 0)) 417,   -- 404
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 405
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 406
      .br (.ne (.var "sn") (.var "ov")) 411,   -- 407
      .assign "ov" (.var "sn"),   -- 408
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 409
      .jmp 407,   -- 410
      .br (.eq (.var "ov") (.lit 1)) 414,   -- 411
      .prim "vnode_release(dir)",   -- 412
      .jmp 414,   -- 413
      .assign "dir" (.var "c"),   -- 414
      .choose "m" (.lit 3),   -- 415
      .jmp 418,   -- 416
      .assign "m" (.sym "NULL" 0),   -- 417
      .jmp 398,   -- 418
      .jmp 420,   -- 419
      .choose "w" (.lit 4),   -- 420
      .br (.ne (.var "w") (.lit 0)) 425,   -- 421
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 422
      .assign "r" (.lit 0),   -- 423
      .jmp 426,   -- 424
      .assign "r" (.lit 1),   -- 425
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 426
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 427
      .br (.ne (.var "sn") (.var "ov")) 432,   -- 428
      .assign "ov" (.var "sn"),   -- 429
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 430
      .jmp 428,   -- 431
      .br (.eq (.var "ov") (.lit 1)) 435,   -- 432
      .prim "vnode_release(dir)",   -- 433
      .jmp 435,   -- 434
      .br (.ne (.var "r") (.lit 0)) 438,   -- 435
      .jmp 458,   -- 436
      .jmp 438,   -- 437
      .choose "m" (.lit 3),   -- 438
      .br (.ne (.var "m") (.sym "NULL" 0)) 458,   -- 439
      .load "x" (Ref.at "mroot" (.var "m")),   -- 440
      .br (.ne (.var "x") (.sym "NULL" 0)) 444,   -- 441
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 442
      .jmp 444,   -- 443
      .assign "c" (.var "x"),   -- 444
      .br (.ne (.var "c") (.sym "NULL" 0)) 457,   -- 445
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 446
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 447
      .br (.ne (.var "sn") (.var "ov")) 452,   -- 448
      .assign "ov" (.var "sn"),   -- 449
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 450
      .jmp 448,   -- 451
      .br (.eq (.var "ov") (.lit 1)) 455,   -- 452
      .prim "vnode_release(w)",   -- 453
      .jmp 455,   -- 454
      .assign "w" (.var "c"),   -- 455
      .jmp 457,   -- 456
      .jmp 458,   -- 457
      .br (.ne (.var "r") (.lit 0)) 461,   -- 458
      .jmp 480,   -- 459
      .jmp 461,   -- 460
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 478,   -- 461
      .choose "nd" (.lit 2),   -- 462
      .br (.ne (.var "nd") (.lit 0)) 476,   -- 463
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 464
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 465
      .br (.ne (.var "sn") (.var "ov")) 470,   -- 466
      .assign "ov" (.var "sn"),   -- 467
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 468
      .jmp 466,   -- 469
      .br (.eq (.var "ov") (.lit 1)) 473,   -- 470
      .prim "vnode_release(w)",   -- 471
      .jmp 473,   -- 472
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 473
      .jmp 480,   -- 474
      .jmp 477,   -- 475
      .jmp 480,   -- 476
      .jmp 478,   -- 477
      .assign "cur" (.var "w"),   -- 478
      .jmp 343,   -- 479
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 480
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 481
      .br (.ne (.var "sn") (.var "ov")) 486,   -- 482
      .assign "ov" (.var "sn"),   -- 483
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 484
      .jmp 482,   -- 485
      .br (.eq (.var "ov") (.lit 1)) 489,   -- 486
      .prim "vnode_release(root)",   -- 487
      .jmp 489,   -- 488
      .jmp 491,   -- 489
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 490
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 491
      .assign "t_" (.lit 0),   -- 492
      .br (.eq (.var "r") (.lit 0)) 496,   -- 493
      .assign "hv" (.var "w"),   -- 494
      .jmp 496,   -- 495
      .assign "h_" (.lit 0),   -- 496
      .assign "h_" (.lit 0),   -- 497
      .assign "h_" (.lit 0),   -- 498
      .jmp 816,   -- 499
      .assign "g_" (.lit 0),   -- 500
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 504,   -- 501
      .assign "cr" (.lit 0),   -- 502
      .jmp 602,   -- 503
      .assign "op" (.lit 7),   -- 504
      .br (.eq (.var "hf") (.lit 0)) 516,   -- 505
      .choose "mf" (.lit 3),   -- 506
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 507
      .load "e" (Ref.at "fext" (.var "mf")),   -- 508
      .br (.ne (.var "e") (.lit 0)) 515,   -- 509
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 510
      .br (.eq (.var "ok") (.var "e")) 514,   -- 511
      .assign "hf" (.var "mf"),   -- 512
      .jmp 514,   -- 513
      .jmp 515,   -- 514
      .jmp 516,   -- 515
      .assign "h_" (.lit 0),   -- 516
      .assign "h_" (.lit 0),   -- 517
      .assign "h_" (.lit 0),   -- 518
      .assign "op" (.lit 6),   -- 519
      .br (.ne (.var "hf") (.lit 0)) 525,   -- 520
      .assign "f" (.var "hf"),   -- 521
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 522
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 523
      .jmp 525,   -- 524
      .assign "h_" (.lit 0),   -- 525
      .assign "h_" (.lit 0),   -- 526
      .assign "h_" (.lit 0),   -- 527
      .assign "cf" (.var "hf"),   -- 528
      .br (.eq (.var "cf") (.sym "NULL" 0)) 532,   -- 529
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 530
      .jmp 602,   -- 531
      .assign "cr" (.lit 0),   -- 532
      .assign "op" (.lit 9),   -- 533
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 542,   -- 534
      .assign "f" (.var "hf"),   -- 535
      .load "x" (Ref.at "fv" (.var "f")),   -- 536
      .br (.ne (.var "x") (.sym "NULL" 0)) 540,   -- 537
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 538
      .jmp 540,   -- 539
      .assign "hv" (.var "x"),   -- 540
      .jmp 542,   -- 541
      .assign "h_" (.lit 0),   -- 542
      .assign "h_" (.lit 0),   -- 543
      .assign "h_" (.lit 0),   -- 544
      .assign "cv" (.var "hv"),   -- 545
      .br (.eq (.var "cv") (.sym "NULL" 0)) 549,   -- 546
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 547
      .jmp 571,   -- 548
      .choose "d" (.lit 2),   -- 549
      .br (.eq (.var "d") (.lit 0)) 570,   -- 550
      .assign "op" (.lit 3),   -- 551
      .br (.ne (.var "hv") (.lit 0)) 565,   -- 552
      .assign "v" (.var "hv"),   -- 553
      .assign "hv" (.lit 0),   -- 554
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 555
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 556
      .br (.ne (.var "sn") (.var "ov")) 561,   -- 557
      .assign "ov" (.var "sn"),   -- 558
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 559
      .jmp 557,   -- 560
      .br (.eq (.var "ov") (.lit 1)) 564,   -- 561
      .prim "vnode_release(v)",   -- 562
      .jmp 564,   -- 563
      .jmp 565,   -- 564
      .assign "h_" (.lit 0),   -- 565
      .assign "h_" (.lit 0),   -- 566
      .assign "h_" (.lit 0),   -- 567
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 568
      .jmp 571,   -- 569
      .assign "g_" (.lit 0),   -- 570
      .assign "op" (.lit 8),   -- 571
      .br (.ne (.var "hf") (.lit 0)) 599,   -- 572
      .assign "f" (.var "hf"),   -- 573
      .assign "hf" (.lit 0),   -- 574
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 575
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 576
      .br (.ne (.var "sn") (.var "ov")) 581,   -- 577
      .assign "ov" (.var "sn"),   -- 578
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 579
      .jmp 577,   -- 580
      .br (.ne (.var "ov") (.lit 1)) 584,   -- 581
      .jmp 598,   -- 582
      .jmp 584,   -- 583
      .prim "file_release(f)",   -- 584
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 585
      .br (.ne (.var "x") (.sym "NULL" 0)) 597,   -- 586
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 587
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 588
      .br (.ne (.var "sn") (.var "ov")) 593,   -- 589
      .assign "ov" (.var "sn"),   -- 590
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 591
      .jmp 589,   -- 592
      .br (.eq (.var "ov") (.lit 1)) 596,   -- 593
      .prim "vnode_release(x)",   -- 594
      .jmp 596,   -- 595
      .jmp 597,   -- 596
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 597
      .jmp 599,   -- 598
      .assign "h_" (.lit 0),   -- 599
      .assign "h_" (.lit 0),   -- 600
      .assign "h_" (.lit 0),   -- 601
      .br (.eq (.var "cr") (.lit 0)) 816,   -- 602
      .assign "op" (.lit 13),   -- 603
      .assign "ls" (.var "hv"),   -- 604
      .assign "lk" (.lit 0),   -- 605
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 621,   -- 606
      .choose "root" (.lit 4),   -- 607
      .br (.ne (.var "root") (.lit 0)) 611,   -- 608
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 609
      .jmp 611,   -- 610
      .br (.ne (.var "root") (.sym "NULL" 0)) 620,   -- 611
      .br (.ne (.var "ls") (.sym "NULL" 0)) 616,   -- 612
      .assign "start" (.var "ls"),   -- 613
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 614
      .jmp 619,   -- 615
      .choose "start" (.lit 3),   -- 616
      .assign "start" (.add (.var "start") (.lit 1)),   -- 617
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 618
      .jmp 620,   -- 619
      .jmp 631,   -- 620
      .choose "m" (.lit 3),   -- 621
      .load "x" (Ref.at "mroot" (.var "m")),   -- 622
      .br (.ne (.var "x") (.sym "NULL" 0)) 626,   -- 623
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 624
      .jmp 626,   -- 625
      .assign "root" (.var "x"),   -- 626
      .br (.ne (.var "root") (.sym "NULL" 0)) 631,   -- 627
      .assign "start" (.var "root"),   -- 628
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 629
      .jmp 631,   -- 630
      .br (.ne (.var "root") (.sym "NULL" 0)) 794,   -- 631
      .assign "cur" (.var "start"),   -- 632
      .choose "wk" (.lit 2),   -- 633
      .br (.ne (.var "wk") (.lit 0)) 647,   -- 634
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 635
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 636
      .br (.ne (.var "sn") (.var "ov")) 641,   -- 637
      .assign "ov" (.var "sn"),   -- 638
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 639
      .jmp 637,   -- 640
      .br (.eq (.var "ov") (.lit 1)) 644,   -- 641
      .prim "vnode_release(cur)",   -- 642
      .jmp 644,   -- 643
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 644
      .assign "cur" (.var "root"),   -- 645
      .jmp 647,   -- 646
      .br .tt 784,   -- 647
      .choose "wk" (.lit 5),   -- 648
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 654,   -- 649
      .assign "w" (.var "cur"),   -- 650
      .assign "r" (.lit 0),   -- 651
      .jmp 784,   -- 652
      .jmp 654,   -- 653
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 667,   -- 654
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 655
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 656
      .br (.ne (.var "sn") (.var "ov")) 661,   -- 657
      .assign "ov" (.var "sn"),   -- 658
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 659
      .jmp 657,   -- 660
      .br (.eq (.var "ov") (.lit 1)) 664,   -- 661
      .prim "vnode_release(cur)",   -- 662
      .jmp 664,   -- 663
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 664
      .jmp 784,   -- 665
      .jmp 667,   -- 666
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 680,   -- 667
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 668
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 669
      .br (.ne (.var "sn") (.var "ov")) 674,   -- 670
      .assign "ov" (.var "sn"),   -- 671
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 672
      .jmp 670,   -- 673
      .br (.eq (.var "ov") (.lit 1)) 677,   -- 674
      .prim "vnode_release(cur)",   -- 675
      .jmp 677,   -- 676
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 677
      .jmp 784,   -- 678
      .jmp 680,   -- 679
      .assign "dir" (.var "cur"),   -- 680
      .choose "sk" (.lit 4),   -- 681
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 695,   -- 682
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 683
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 684
      .br (.ne (.var "sn") (.var "ov")) 689,   -- 685
      .assign "ov" (.var "sn"),   -- 686
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 687
      .jmp 685,   -- 688
      .br (.eq (.var "ov") (.lit 1)) 692,   -- 689
      .prim "vnode_release(dir)",   -- 690
      .jmp 692,   -- 691
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 692
      .jmp 762,   -- 693
      .jmp 695,   -- 694
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 700,   -- 695
      .assign "w" (.var "dir"),   -- 696
      .assign "r" (.lit 0),   -- 697
      .jmp 762,   -- 698
      .jmp 700,   -- 699
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 724,   -- 700
      .choose "m" (.lit 3),   -- 701
      .br (.ne (.var "m") (.sym "NULL" 0)) 723,   -- 702
      .load "x" (Ref.at "mcov" (.var "m")),   -- 703
      .br (.ne (.var "x") (.sym "NULL" 0)) 707,   -- 704
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 705
      .jmp 707,   -- 706
      .assign "c" (.var "x"),   -- 707
      .br (.ne (.var "c") (.sym "NULL" 0)) 721,   -- 708
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 709
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 710
      .br (.ne (.var "sn") (.var "ov")) 715,   -- 711
      .assign "ov" (.var "sn"),   -- 712
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 713
      .jmp 711,   -- 714
      .br (.eq (.var "ov") (.lit 1)) 718,   -- 715
      .prim "vnode_release(dir)",   -- 716
      .jmp 718,   -- 717
      .assign "dir" (.var "c"),   -- 718
      .choose "m" (.lit 3),   -- 719
      .jmp 722,   -- 720
      .assign "m" (.sym "NULL" 0),   -- 721
      .jmp 702,   -- 722
      .jmp 724,   -- 723
      .choose "w" (.lit 4),   -- 724
      .br (.ne (.var "w") (.lit 0)) 729,   -- 725
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 726
      .assign "r" (.lit 0),   -- 727
      .jmp 730,   -- 728
      .assign "r" (.lit 1),   -- 729
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 730
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 731
      .br (.ne (.var "sn") (.var "ov")) 736,   -- 732
      .assign "ov" (.var "sn"),   -- 733
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 734
      .jmp 732,   -- 735
      .br (.eq (.var "ov") (.lit 1)) 739,   -- 736
      .prim "vnode_release(dir)",   -- 737
      .jmp 739,   -- 738
      .br (.ne (.var "r") (.lit 0)) 742,   -- 739
      .jmp 762,   -- 740
      .jmp 742,   -- 741
      .choose "m" (.lit 3),   -- 742
      .br (.ne (.var "m") (.sym "NULL" 0)) 762,   -- 743
      .load "x" (Ref.at "mroot" (.var "m")),   -- 744
      .br (.ne (.var "x") (.sym "NULL" 0)) 748,   -- 745
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 746
      .jmp 748,   -- 747
      .assign "c" (.var "x"),   -- 748
      .br (.ne (.var "c") (.sym "NULL" 0)) 761,   -- 749
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 750
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 751
      .br (.ne (.var "sn") (.var "ov")) 756,   -- 752
      .assign "ov" (.var "sn"),   -- 753
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 754
      .jmp 752,   -- 755
      .br (.eq (.var "ov") (.lit 1)) 759,   -- 756
      .prim "vnode_release(w)",   -- 757
      .jmp 759,   -- 758
      .assign "w" (.var "c"),   -- 759
      .jmp 761,   -- 760
      .jmp 762,   -- 761
      .br (.ne (.var "r") (.lit 0)) 765,   -- 762
      .jmp 784,   -- 763
      .jmp 765,   -- 764
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 782,   -- 765
      .choose "nd" (.lit 2),   -- 766
      .br (.ne (.var "nd") (.lit 0)) 780,   -- 767
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 768
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 769
      .br (.ne (.var "sn") (.var "ov")) 774,   -- 770
      .assign "ov" (.var "sn"),   -- 771
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 772
      .jmp 770,   -- 773
      .br (.eq (.var "ov") (.lit 1)) 777,   -- 774
      .prim "vnode_release(w)",   -- 775
      .jmp 777,   -- 776
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 777
      .jmp 784,   -- 778
      .jmp 781,   -- 779
      .jmp 784,   -- 780
      .jmp 782,   -- 781
      .assign "cur" (.var "w"),   -- 782
      .jmp 647,   -- 783
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 784
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 785
      .br (.ne (.var "sn") (.var "ov")) 790,   -- 786
      .assign "ov" (.var "sn"),   -- 787
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 788
      .jmp 786,   -- 789
      .br (.eq (.var "ov") (.lit 1)) 793,   -- 790
      .prim "vnode_release(root)",   -- 791
      .jmp 793,   -- 792
      .jmp 795,   -- 793
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 794
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 795
      .br (.ne (.var "ls") (.sym "NULL" 0)) 809,   -- 796
      .assign "v" (.var "hv"),   -- 797
      .assign "hv" (.lit 0),   -- 798
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 799
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 800
      .br (.ne (.var "sn") (.var "ov")) 805,   -- 801
      .assign "ov" (.var "sn"),   -- 802
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 803
      .jmp 801,   -- 804
      .br (.eq (.var "ov") (.lit 1)) 808,   -- 805
      .prim "vnode_release(v)",   -- 806
      .jmp 808,   -- 807
      .jmp 809,   -- 808
      .br (.eq (.var "r") (.lit 0)) 812,   -- 809
      .assign "hv" (.var "w"),   -- 810
      .jmp 812,   -- 811
      .assign "h_" (.lit 0),   -- 812
      .assign "h_" (.lit 0),   -- 813
      .assign "h_" (.lit 0),   -- 814
      .jmp 816,   -- 815
      .assign "cv" (.var "hv"),   -- 816
      .br (.ne (.var "cv") (.sym "NULL" 0)) 837,   -- 817
      .choose "cr" (.lit 18446744073709551616),   -- 818
      .assign "op" (.lit 3),   -- 819
      .br (.ne (.var "hv") (.lit 0)) 833,   -- 820
      .assign "v" (.var "hv"),   -- 821
      .assign "hv" (.lit 0),   -- 822
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 823
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 824
      .br (.ne (.var "sn") (.var "ov")) 829,   -- 825
      .assign "ov" (.var "sn"),   -- 826
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 827
      .jmp 825,   -- 828
      .br (.eq (.var "ov") (.lit 1)) 832,   -- 829
      .prim "vnode_release(v)",   -- 830
      .jmp 832,   -- 831
      .jmp 833,   -- 832
      .assign "h_" (.lit 0),   -- 833
      .assign "h_" (.lit 0),   -- 834
      .assign "h_" (.lit 0),   -- 835
      .jmp 837,   -- 836
      .jmp 4161,   -- 837
      .br (.eq (.var "kind") (.lit 1)) 1670,   -- 838
      .choose "cok" (.lit 2),   -- 839
      .br (.eq (.var "cok") (.lit 0)) 843,   -- 840
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 841
      .jmp 1669,   -- 842
      .choose "ce" (.lit 2),   -- 843
      .br (.ne (.var "ce") (.lit 0)) 1129,   -- 844
      .choose "a" (.lit 2),   -- 845
      .br (.eq (.var "a") (.lit 0)) 849,   -- 846
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 847
      .jmp 1128,   -- 848
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1051,   -- 849
      .assign "op" (.lit 13),   -- 850
      .assign "ls" (.var "hv"),   -- 851
      .assign "lk" (.lit 0),   -- 852
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 868,   -- 853
      .choose "root" (.lit 4),   -- 854
      .br (.ne (.var "root") (.lit 0)) 858,   -- 855
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 856
      .jmp 858,   -- 857
      .br (.ne (.var "root") (.sym "NULL" 0)) 867,   -- 858
      .br (.ne (.var "ls") (.sym "NULL" 0)) 863,   -- 859
      .assign "start" (.var "ls"),   -- 860
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 861
      .jmp 866,   -- 862
      .choose "start" (.lit 3),   -- 863
      .assign "start" (.add (.var "start") (.lit 1)),   -- 864
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 865
      .jmp 867,   -- 866
      .jmp 878,   -- 867
      .choose "m" (.lit 3),   -- 868
      .load "x" (Ref.at "mroot" (.var "m")),   -- 869
      .br (.ne (.var "x") (.sym "NULL" 0)) 873,   -- 870
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 871
      .jmp 873,   -- 872
      .assign "root" (.var "x"),   -- 873
      .br (.ne (.var "root") (.sym "NULL" 0)) 878,   -- 874
      .assign "start" (.var "root"),   -- 875
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 876
      .jmp 878,   -- 877
      .br (.ne (.var "root") (.sym "NULL" 0)) 1041,   -- 878
      .assign "cur" (.var "start"),   -- 879
      .choose "wk" (.lit 2),   -- 880
      .br (.ne (.var "wk") (.lit 0)) 894,   -- 881
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 882
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 883
      .br (.ne (.var "sn") (.var "ov")) 888,   -- 884
      .assign "ov" (.var "sn"),   -- 885
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 886
      .jmp 884,   -- 887
      .br (.eq (.var "ov") (.lit 1)) 891,   -- 888
      .prim "vnode_release(cur)",   -- 889
      .jmp 891,   -- 890
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 891
      .assign "cur" (.var "root"),   -- 892
      .jmp 894,   -- 893
      .br .tt 1031,   -- 894
      .choose "wk" (.lit 5),   -- 895
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 901,   -- 896
      .assign "w" (.var "cur"),   -- 897
      .assign "r" (.lit 0),   -- 898
      .jmp 1031,   -- 899
      .jmp 901,   -- 900
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 914,   -- 901
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 902
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 903
      .br (.ne (.var "sn") (.var "ov")) 908,   -- 904
      .assign "ov" (.var "sn"),   -- 905
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 906
      .jmp 904,   -- 907
      .br (.eq (.var "ov") (.lit 1)) 911,   -- 908
      .prim "vnode_release(cur)",   -- 909
      .jmp 911,   -- 910
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 911
      .jmp 1031,   -- 912
      .jmp 914,   -- 913
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 927,   -- 914
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 915
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 916
      .br (.ne (.var "sn") (.var "ov")) 921,   -- 917
      .assign "ov" (.var "sn"),   -- 918
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 919
      .jmp 917,   -- 920
      .br (.eq (.var "ov") (.lit 1)) 924,   -- 921
      .prim "vnode_release(cur)",   -- 922
      .jmp 924,   -- 923
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 924
      .jmp 1031,   -- 925
      .jmp 927,   -- 926
      .assign "dir" (.var "cur"),   -- 927
      .choose "sk" (.lit 4),   -- 928
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 942,   -- 929
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 930
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 931
      .br (.ne (.var "sn") (.var "ov")) 936,   -- 932
      .assign "ov" (.var "sn"),   -- 933
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 934
      .jmp 932,   -- 935
      .br (.eq (.var "ov") (.lit 1)) 939,   -- 936
      .prim "vnode_release(dir)",   -- 937
      .jmp 939,   -- 938
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 939
      .jmp 1009,   -- 940
      .jmp 942,   -- 941
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 947,   -- 942
      .assign "w" (.var "dir"),   -- 943
      .assign "r" (.lit 0),   -- 944
      .jmp 1009,   -- 945
      .jmp 947,   -- 946
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 971,   -- 947
      .choose "m" (.lit 3),   -- 948
      .br (.ne (.var "m") (.sym "NULL" 0)) 970,   -- 949
      .load "x" (Ref.at "mcov" (.var "m")),   -- 950
      .br (.ne (.var "x") (.sym "NULL" 0)) 954,   -- 951
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 952
      .jmp 954,   -- 953
      .assign "c" (.var "x"),   -- 954
      .br (.ne (.var "c") (.sym "NULL" 0)) 968,   -- 955
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 956
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 957
      .br (.ne (.var "sn") (.var "ov")) 962,   -- 958
      .assign "ov" (.var "sn"),   -- 959
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 960
      .jmp 958,   -- 961
      .br (.eq (.var "ov") (.lit 1)) 965,   -- 962
      .prim "vnode_release(dir)",   -- 963
      .jmp 965,   -- 964
      .assign "dir" (.var "c"),   -- 965
      .choose "m" (.lit 3),   -- 966
      .jmp 969,   -- 967
      .assign "m" (.sym "NULL" 0),   -- 968
      .jmp 949,   -- 969
      .jmp 971,   -- 970
      .choose "w" (.lit 4),   -- 971
      .br (.ne (.var "w") (.lit 0)) 976,   -- 972
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 973
      .assign "r" (.lit 0),   -- 974
      .jmp 977,   -- 975
      .assign "r" (.lit 1),   -- 976
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 977
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 978
      .br (.ne (.var "sn") (.var "ov")) 983,   -- 979
      .assign "ov" (.var "sn"),   -- 980
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 981
      .jmp 979,   -- 982
      .br (.eq (.var "ov") (.lit 1)) 986,   -- 983
      .prim "vnode_release(dir)",   -- 984
      .jmp 986,   -- 985
      .br (.ne (.var "r") (.lit 0)) 989,   -- 986
      .jmp 1009,   -- 987
      .jmp 989,   -- 988
      .choose "m" (.lit 3),   -- 989
      .br (.ne (.var "m") (.sym "NULL" 0)) 1009,   -- 990
      .load "x" (Ref.at "mroot" (.var "m")),   -- 991
      .br (.ne (.var "x") (.sym "NULL" 0)) 995,   -- 992
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 993
      .jmp 995,   -- 994
      .assign "c" (.var "x"),   -- 995
      .br (.ne (.var "c") (.sym "NULL" 0)) 1008,   -- 996
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 997
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 998
      .br (.ne (.var "sn") (.var "ov")) 1003,   -- 999
      .assign "ov" (.var "sn"),   -- 1000
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1001
      .jmp 999,   -- 1002
      .br (.eq (.var "ov") (.lit 1)) 1006,   -- 1003
      .prim "vnode_release(w)",   -- 1004
      .jmp 1006,   -- 1005
      .assign "w" (.var "c"),   -- 1006
      .jmp 1008,   -- 1007
      .jmp 1009,   -- 1008
      .br (.ne (.var "r") (.lit 0)) 1012,   -- 1009
      .jmp 1031,   -- 1010
      .jmp 1012,   -- 1011
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1029,   -- 1012
      .choose "nd" (.lit 2),   -- 1013
      .br (.ne (.var "nd") (.lit 0)) 1027,   -- 1014
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1015
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1016
      .br (.ne (.var "sn") (.var "ov")) 1021,   -- 1017
      .assign "ov" (.var "sn"),   -- 1018
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1019
      .jmp 1017,   -- 1020
      .br (.eq (.var "ov") (.lit 1)) 1024,   -- 1021
      .prim "vnode_release(w)",   -- 1022
      .jmp 1024,   -- 1023
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1024
      .jmp 1031,   -- 1025
      .jmp 1028,   -- 1026
      .jmp 1031,   -- 1027
      .jmp 1029,   -- 1028
      .assign "cur" (.var "w"),   -- 1029
      .jmp 894,   -- 1030
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1031
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1032
      .br (.ne (.var "sn") (.var "ov")) 1037,   -- 1033
      .assign "ov" (.var "sn"),   -- 1034
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1035
      .jmp 1033,   -- 1036
      .br (.eq (.var "ov") (.lit 1)) 1040,   -- 1037
      .prim "vnode_release(root)",   -- 1038
      .jmp 1040,   -- 1039
      .jmp 1042,   -- 1040
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1041
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1042
      .assign "t_" (.lit 0),   -- 1043
      .br (.eq (.var "r") (.lit 0)) 1047,   -- 1044
      .assign "hv" (.var "w"),   -- 1045
      .jmp 1047,   -- 1046
      .assign "h_" (.lit 0),   -- 1047
      .assign "h_" (.lit 0),   -- 1048
      .assign "h_" (.lit 0),   -- 1049
      .jmp 1128,   -- 1050
      .assign "op" (.lit 7),   -- 1051
      .br (.eq (.var "hf") (.lit 0)) 1063,   -- 1052
      .choose "mf" (.lit 3),   -- 1053
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1054
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1055
      .br (.ne (.var "e") (.lit 0)) 1062,   -- 1056
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1057
      .br (.eq (.var "ok") (.var "e")) 1061,   -- 1058
      .assign "hf" (.var "mf"),   -- 1059
      .jmp 1061,   -- 1060
      .jmp 1062,   -- 1061
      .jmp 1063,   -- 1062
      .assign "h_" (.lit 0),   -- 1063
      .assign "h_" (.lit 0),   -- 1064
      .assign "h_" (.lit 0),   -- 1065
      .assign "op" (.lit 6),   -- 1066
      .br (.ne (.var "hf") (.lit 0)) 1072,   -- 1067
      .assign "f" (.var "hf"),   -- 1068
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1069
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1070
      .jmp 1072,   -- 1071
      .assign "h_" (.lit 0),   -- 1072
      .assign "h_" (.lit 0),   -- 1073
      .assign "h_" (.lit 0),   -- 1074
      .assign "cf" (.var "hf"),   -- 1075
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1079,   -- 1076
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1077
      .jmp 1128,   -- 1078
      .assign "op" (.lit 9),   -- 1079
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1088,   -- 1080
      .assign "f" (.var "hf"),   -- 1081
      .load "x" (Ref.at "fv" (.var "f")),   -- 1082
      .br (.ne (.var "x") (.sym "NULL" 0)) 1086,   -- 1083
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1084
      .jmp 1086,   -- 1085
      .assign "hv" (.var "x"),   -- 1086
      .jmp 1088,   -- 1087
      .assign "h_" (.lit 0),   -- 1088
      .assign "h_" (.lit 0),   -- 1089
      .assign "h_" (.lit 0),   -- 1090
      .assign "cv" (.var "hv"),   -- 1091
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1095,   -- 1092
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1093
      .jmp 1097,   -- 1094
      .assign "cr" (.lit 0),   -- 1095
      .assign "g_" (.lit 0),   -- 1096
      .assign "op" (.lit 8),   -- 1097
      .br (.ne (.var "hf") (.lit 0)) 1125,   -- 1098
      .assign "f" (.var "hf"),   -- 1099
      .assign "hf" (.lit 0),   -- 1100
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1101
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1102
      .br (.ne (.var "sn") (.var "ov")) 1107,   -- 1103
      .assign "ov" (.var "sn"),   -- 1104
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1105
      .jmp 1103,   -- 1106
      .br (.ne (.var "ov") (.lit 1)) 1110,   -- 1107
      .jmp 1124,   -- 1108
      .jmp 1110,   -- 1109
      .prim "file_release(f)",   -- 1110
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1111
      .br (.ne (.var "x") (.sym "NULL" 0)) 1123,   -- 1112
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1113
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1114
      .br (.ne (.var "sn") (.var "ov")) 1119,   -- 1115
      .assign "ov" (.var "sn"),   -- 1116
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1117
      .jmp 1115,   -- 1118
      .br (.eq (.var "ov") (.lit 1)) 1122,   -- 1119
      .prim "vnode_release(x)",   -- 1120
      .jmp 1122,   -- 1121
      .jmp 1123,   -- 1122
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1123
      .jmp 1125,   -- 1124
      .assign "h_" (.lit 0),   -- 1125
      .assign "h_" (.lit 0),   -- 1126
      .assign "h_" (.lit 0),   -- 1127
      .jmp 1648,   -- 1128
      .choose "b" (.lit 2),   -- 1129
      .br (.ne (.var "b") (.lit 0)) 1332,   -- 1130
      .assign "op" (.lit 13),   -- 1131
      .assign "ls" (.var "hv"),   -- 1132
      .assign "lk" (.lit 0),   -- 1133
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1149,   -- 1134
      .choose "root" (.lit 4),   -- 1135
      .br (.ne (.var "root") (.lit 0)) 1139,   -- 1136
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1137
      .jmp 1139,   -- 1138
      .br (.ne (.var "root") (.sym "NULL" 0)) 1148,   -- 1139
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1144,   -- 1140
      .assign "start" (.var "ls"),   -- 1141
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1142
      .jmp 1147,   -- 1143
      .choose "start" (.lit 3),   -- 1144
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1145
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1146
      .jmp 1148,   -- 1147
      .jmp 1159,   -- 1148
      .choose "m" (.lit 3),   -- 1149
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1150
      .br (.ne (.var "x") (.sym "NULL" 0)) 1154,   -- 1151
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1152
      .jmp 1154,   -- 1153
      .assign "root" (.var "x"),   -- 1154
      .br (.ne (.var "root") (.sym "NULL" 0)) 1159,   -- 1155
      .assign "start" (.var "root"),   -- 1156
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1157
      .jmp 1159,   -- 1158
      .br (.ne (.var "root") (.sym "NULL" 0)) 1322,   -- 1159
      .assign "cur" (.var "start"),   -- 1160
      .choose "wk" (.lit 2),   -- 1161
      .br (.ne (.var "wk") (.lit 0)) 1175,   -- 1162
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1163
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1164
      .br (.ne (.var "sn") (.var "ov")) 1169,   -- 1165
      .assign "ov" (.var "sn"),   -- 1166
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1167
      .jmp 1165,   -- 1168
      .br (.eq (.var "ov") (.lit 1)) 1172,   -- 1169
      .prim "vnode_release(cur)",   -- 1170
      .jmp 1172,   -- 1171
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1172
      .assign "cur" (.var "root"),   -- 1173
      .jmp 1175,   -- 1174
      .br .tt 1312,   -- 1175
      .choose "wk" (.lit 5),   -- 1176
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1182,   -- 1177
      .assign "w" (.var "cur"),   -- 1178
      .assign "r" (.lit 0),   -- 1179
      .jmp 1312,   -- 1180
      .jmp 1182,   -- 1181
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1195,   -- 1182
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1183
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1184
      .br (.ne (.var "sn") (.var "ov")) 1189,   -- 1185
      .assign "ov" (.var "sn"),   -- 1186
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1187
      .jmp 1185,   -- 1188
      .br (.eq (.var "ov") (.lit 1)) 1192,   -- 1189
      .prim "vnode_release(cur)",   -- 1190
      .jmp 1192,   -- 1191
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1192
      .jmp 1312,   -- 1193
      .jmp 1195,   -- 1194
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1208,   -- 1195
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1196
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1197
      .br (.ne (.var "sn") (.var "ov")) 1202,   -- 1198
      .assign "ov" (.var "sn"),   -- 1199
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1200
      .jmp 1198,   -- 1201
      .br (.eq (.var "ov") (.lit 1)) 1205,   -- 1202
      .prim "vnode_release(cur)",   -- 1203
      .jmp 1205,   -- 1204
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1205
      .jmp 1312,   -- 1206
      .jmp 1208,   -- 1207
      .assign "dir" (.var "cur"),   -- 1208
      .choose "sk" (.lit 4),   -- 1209
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1223,   -- 1210
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1211
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1212
      .br (.ne (.var "sn") (.var "ov")) 1217,   -- 1213
      .assign "ov" (.var "sn"),   -- 1214
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1215
      .jmp 1213,   -- 1216
      .br (.eq (.var "ov") (.lit 1)) 1220,   -- 1217
      .prim "vnode_release(dir)",   -- 1218
      .jmp 1220,   -- 1219
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1220
      .jmp 1290,   -- 1221
      .jmp 1223,   -- 1222
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1228,   -- 1223
      .assign "w" (.var "dir"),   -- 1224
      .assign "r" (.lit 0),   -- 1225
      .jmp 1290,   -- 1226
      .jmp 1228,   -- 1227
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1252,   -- 1228
      .choose "m" (.lit 3),   -- 1229
      .br (.ne (.var "m") (.sym "NULL" 0)) 1251,   -- 1230
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1231
      .br (.ne (.var "x") (.sym "NULL" 0)) 1235,   -- 1232
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1233
      .jmp 1235,   -- 1234
      .assign "c" (.var "x"),   -- 1235
      .br (.ne (.var "c") (.sym "NULL" 0)) 1249,   -- 1236
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1237
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1238
      .br (.ne (.var "sn") (.var "ov")) 1243,   -- 1239
      .assign "ov" (.var "sn"),   -- 1240
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1241
      .jmp 1239,   -- 1242
      .br (.eq (.var "ov") (.lit 1)) 1246,   -- 1243
      .prim "vnode_release(dir)",   -- 1244
      .jmp 1246,   -- 1245
      .assign "dir" (.var "c"),   -- 1246
      .choose "m" (.lit 3),   -- 1247
      .jmp 1250,   -- 1248
      .assign "m" (.sym "NULL" 0),   -- 1249
      .jmp 1230,   -- 1250
      .jmp 1252,   -- 1251
      .choose "w" (.lit 4),   -- 1252
      .br (.ne (.var "w") (.lit 0)) 1257,   -- 1253
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1254
      .assign "r" (.lit 0),   -- 1255
      .jmp 1258,   -- 1256
      .assign "r" (.lit 1),   -- 1257
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1258
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1259
      .br (.ne (.var "sn") (.var "ov")) 1264,   -- 1260
      .assign "ov" (.var "sn"),   -- 1261
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1262
      .jmp 1260,   -- 1263
      .br (.eq (.var "ov") (.lit 1)) 1267,   -- 1264
      .prim "vnode_release(dir)",   -- 1265
      .jmp 1267,   -- 1266
      .br (.ne (.var "r") (.lit 0)) 1270,   -- 1267
      .jmp 1290,   -- 1268
      .jmp 1270,   -- 1269
      .choose "m" (.lit 3),   -- 1270
      .br (.ne (.var "m") (.sym "NULL" 0)) 1290,   -- 1271
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1272
      .br (.ne (.var "x") (.sym "NULL" 0)) 1276,   -- 1273
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1274
      .jmp 1276,   -- 1275
      .assign "c" (.var "x"),   -- 1276
      .br (.ne (.var "c") (.sym "NULL" 0)) 1289,   -- 1277
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1278
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1279
      .br (.ne (.var "sn") (.var "ov")) 1284,   -- 1280
      .assign "ov" (.var "sn"),   -- 1281
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1282
      .jmp 1280,   -- 1283
      .br (.eq (.var "ov") (.lit 1)) 1287,   -- 1284
      .prim "vnode_release(w)",   -- 1285
      .jmp 1287,   -- 1286
      .assign "w" (.var "c"),   -- 1287
      .jmp 1289,   -- 1288
      .jmp 1290,   -- 1289
      .br (.ne (.var "r") (.lit 0)) 1293,   -- 1290
      .jmp 1312,   -- 1291
      .jmp 1293,   -- 1292
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1310,   -- 1293
      .choose "nd" (.lit 2),   -- 1294
      .br (.ne (.var "nd") (.lit 0)) 1308,   -- 1295
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1296
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1297
      .br (.ne (.var "sn") (.var "ov")) 1302,   -- 1298
      .assign "ov" (.var "sn"),   -- 1299
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1300
      .jmp 1298,   -- 1301
      .br (.eq (.var "ov") (.lit 1)) 1305,   -- 1302
      .prim "vnode_release(w)",   -- 1303
      .jmp 1305,   -- 1304
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1305
      .jmp 1312,   -- 1306
      .jmp 1309,   -- 1307
      .jmp 1312,   -- 1308
      .jmp 1310,   -- 1309
      .assign "cur" (.var "w"),   -- 1310
      .jmp 1175,   -- 1311
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1312
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1313
      .br (.ne (.var "sn") (.var "ov")) 1318,   -- 1314
      .assign "ov" (.var "sn"),   -- 1315
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1316
      .jmp 1314,   -- 1317
      .br (.eq (.var "ov") (.lit 1)) 1321,   -- 1318
      .prim "vnode_release(root)",   -- 1319
      .jmp 1321,   -- 1320
      .jmp 1323,   -- 1321
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1322
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1323
      .assign "t_" (.lit 0),   -- 1324
      .br (.eq (.var "r") (.lit 0)) 1328,   -- 1325
      .assign "hv" (.var "w"),   -- 1326
      .jmp 1328,   -- 1327
      .assign "h_" (.lit 0),   -- 1328
      .assign "h_" (.lit 0),   -- 1329
      .assign "h_" (.lit 0),   -- 1330
      .jmp 1648,   -- 1331
      .assign "g_" (.lit 0),   -- 1332
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1336,   -- 1333
      .assign "cr" (.lit 0),   -- 1334
      .jmp 1434,   -- 1335
      .assign "op" (.lit 7),   -- 1336
      .br (.eq (.var "hf") (.lit 0)) 1348,   -- 1337
      .choose "mf" (.lit 3),   -- 1338
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1339
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1340
      .br (.ne (.var "e") (.lit 0)) 1347,   -- 1341
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1342
      .br (.eq (.var "ok") (.var "e")) 1346,   -- 1343
      .assign "hf" (.var "mf"),   -- 1344
      .jmp 1346,   -- 1345
      .jmp 1347,   -- 1346
      .jmp 1348,   -- 1347
      .assign "h_" (.lit 0),   -- 1348
      .assign "h_" (.lit 0),   -- 1349
      .assign "h_" (.lit 0),   -- 1350
      .assign "op" (.lit 6),   -- 1351
      .br (.ne (.var "hf") (.lit 0)) 1357,   -- 1352
      .assign "f" (.var "hf"),   -- 1353
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1354
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1355
      .jmp 1357,   -- 1356
      .assign "h_" (.lit 0),   -- 1357
      .assign "h_" (.lit 0),   -- 1358
      .assign "h_" (.lit 0),   -- 1359
      .assign "cf" (.var "hf"),   -- 1360
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1364,   -- 1361
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1362
      .jmp 1434,   -- 1363
      .assign "cr" (.lit 0),   -- 1364
      .assign "op" (.lit 9),   -- 1365
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1374,   -- 1366
      .assign "f" (.var "hf"),   -- 1367
      .load "x" (Ref.at "fv" (.var "f")),   -- 1368
      .br (.ne (.var "x") (.sym "NULL" 0)) 1372,   -- 1369
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1370
      .jmp 1372,   -- 1371
      .assign "hv" (.var "x"),   -- 1372
      .jmp 1374,   -- 1373
      .assign "h_" (.lit 0),   -- 1374
      .assign "h_" (.lit 0),   -- 1375
      .assign "h_" (.lit 0),   -- 1376
      .assign "cv" (.var "hv"),   -- 1377
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1381,   -- 1378
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1379
      .jmp 1403,   -- 1380
      .choose "d" (.lit 2),   -- 1381
      .br (.eq (.var "d") (.lit 0)) 1402,   -- 1382
      .assign "op" (.lit 3),   -- 1383
      .br (.ne (.var "hv") (.lit 0)) 1397,   -- 1384
      .assign "v" (.var "hv"),   -- 1385
      .assign "hv" (.lit 0),   -- 1386
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1387
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1388
      .br (.ne (.var "sn") (.var "ov")) 1393,   -- 1389
      .assign "ov" (.var "sn"),   -- 1390
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1391
      .jmp 1389,   -- 1392
      .br (.eq (.var "ov") (.lit 1)) 1396,   -- 1393
      .prim "vnode_release(v)",   -- 1394
      .jmp 1396,   -- 1395
      .jmp 1397,   -- 1396
      .assign "h_" (.lit 0),   -- 1397
      .assign "h_" (.lit 0),   -- 1398
      .assign "h_" (.lit 0),   -- 1399
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1400
      .jmp 1403,   -- 1401
      .assign "g_" (.lit 0),   -- 1402
      .assign "op" (.lit 8),   -- 1403
      .br (.ne (.var "hf") (.lit 0)) 1431,   -- 1404
      .assign "f" (.var "hf"),   -- 1405
      .assign "hf" (.lit 0),   -- 1406
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1407
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1408
      .br (.ne (.var "sn") (.var "ov")) 1413,   -- 1409
      .assign "ov" (.var "sn"),   -- 1410
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1411
      .jmp 1409,   -- 1412
      .br (.ne (.var "ov") (.lit 1)) 1416,   -- 1413
      .jmp 1430,   -- 1414
      .jmp 1416,   -- 1415
      .prim "file_release(f)",   -- 1416
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1417
      .br (.ne (.var "x") (.sym "NULL" 0)) 1429,   -- 1418
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1419
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1420
      .br (.ne (.var "sn") (.var "ov")) 1425,   -- 1421
      .assign "ov" (.var "sn"),   -- 1422
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1423
      .jmp 1421,   -- 1424
      .br (.eq (.var "ov") (.lit 1)) 1428,   -- 1425
      .prim "vnode_release(x)",   -- 1426
      .jmp 1428,   -- 1427
      .jmp 1429,   -- 1428
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1429
      .jmp 1431,   -- 1430
      .assign "h_" (.lit 0),   -- 1431
      .assign "h_" (.lit 0),   -- 1432
      .assign "h_" (.lit 0),   -- 1433
      .br (.eq (.var "cr") (.lit 0)) 1648,   -- 1434
      .assign "op" (.lit 13),   -- 1435
      .assign "ls" (.var "hv"),   -- 1436
      .assign "lk" (.lit 0),   -- 1437
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1453,   -- 1438
      .choose "root" (.lit 4),   -- 1439
      .br (.ne (.var "root") (.lit 0)) 1443,   -- 1440
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1441
      .jmp 1443,   -- 1442
      .br (.ne (.var "root") (.sym "NULL" 0)) 1452,   -- 1443
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1448,   -- 1444
      .assign "start" (.var "ls"),   -- 1445
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1446
      .jmp 1451,   -- 1447
      .choose "start" (.lit 3),   -- 1448
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1449
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1450
      .jmp 1452,   -- 1451
      .jmp 1463,   -- 1452
      .choose "m" (.lit 3),   -- 1453
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1454
      .br (.ne (.var "x") (.sym "NULL" 0)) 1458,   -- 1455
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1456
      .jmp 1458,   -- 1457
      .assign "root" (.var "x"),   -- 1458
      .br (.ne (.var "root") (.sym "NULL" 0)) 1463,   -- 1459
      .assign "start" (.var "root"),   -- 1460
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1461
      .jmp 1463,   -- 1462
      .br (.ne (.var "root") (.sym "NULL" 0)) 1626,   -- 1463
      .assign "cur" (.var "start"),   -- 1464
      .choose "wk" (.lit 2),   -- 1465
      .br (.ne (.var "wk") (.lit 0)) 1479,   -- 1466
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1467
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1468
      .br (.ne (.var "sn") (.var "ov")) 1473,   -- 1469
      .assign "ov" (.var "sn"),   -- 1470
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1471
      .jmp 1469,   -- 1472
      .br (.eq (.var "ov") (.lit 1)) 1476,   -- 1473
      .prim "vnode_release(cur)",   -- 1474
      .jmp 1476,   -- 1475
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1476
      .assign "cur" (.var "root"),   -- 1477
      .jmp 1479,   -- 1478
      .br .tt 1616,   -- 1479
      .choose "wk" (.lit 5),   -- 1480
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1486,   -- 1481
      .assign "w" (.var "cur"),   -- 1482
      .assign "r" (.lit 0),   -- 1483
      .jmp 1616,   -- 1484
      .jmp 1486,   -- 1485
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1499,   -- 1486
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1487
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1488
      .br (.ne (.var "sn") (.var "ov")) 1493,   -- 1489
      .assign "ov" (.var "sn"),   -- 1490
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1491
      .jmp 1489,   -- 1492
      .br (.eq (.var "ov") (.lit 1)) 1496,   -- 1493
      .prim "vnode_release(cur)",   -- 1494
      .jmp 1496,   -- 1495
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1496
      .jmp 1616,   -- 1497
      .jmp 1499,   -- 1498
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1512,   -- 1499
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1500
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1501
      .br (.ne (.var "sn") (.var "ov")) 1506,   -- 1502
      .assign "ov" (.var "sn"),   -- 1503
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1504
      .jmp 1502,   -- 1505
      .br (.eq (.var "ov") (.lit 1)) 1509,   -- 1506
      .prim "vnode_release(cur)",   -- 1507
      .jmp 1509,   -- 1508
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1509
      .jmp 1616,   -- 1510
      .jmp 1512,   -- 1511
      .assign "dir" (.var "cur"),   -- 1512
      .choose "sk" (.lit 4),   -- 1513
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1527,   -- 1514
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1515
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1516
      .br (.ne (.var "sn") (.var "ov")) 1521,   -- 1517
      .assign "ov" (.var "sn"),   -- 1518
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1519
      .jmp 1517,   -- 1520
      .br (.eq (.var "ov") (.lit 1)) 1524,   -- 1521
      .prim "vnode_release(dir)",   -- 1522
      .jmp 1524,   -- 1523
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1524
      .jmp 1594,   -- 1525
      .jmp 1527,   -- 1526
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1532,   -- 1527
      .assign "w" (.var "dir"),   -- 1528
      .assign "r" (.lit 0),   -- 1529
      .jmp 1594,   -- 1530
      .jmp 1532,   -- 1531
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1556,   -- 1532
      .choose "m" (.lit 3),   -- 1533
      .br (.ne (.var "m") (.sym "NULL" 0)) 1555,   -- 1534
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1535
      .br (.ne (.var "x") (.sym "NULL" 0)) 1539,   -- 1536
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1537
      .jmp 1539,   -- 1538
      .assign "c" (.var "x"),   -- 1539
      .br (.ne (.var "c") (.sym "NULL" 0)) 1553,   -- 1540
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1541
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1542
      .br (.ne (.var "sn") (.var "ov")) 1547,   -- 1543
      .assign "ov" (.var "sn"),   -- 1544
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1545
      .jmp 1543,   -- 1546
      .br (.eq (.var "ov") (.lit 1)) 1550,   -- 1547
      .prim "vnode_release(dir)",   -- 1548
      .jmp 1550,   -- 1549
      .assign "dir" (.var "c"),   -- 1550
      .choose "m" (.lit 3),   -- 1551
      .jmp 1554,   -- 1552
      .assign "m" (.sym "NULL" 0),   -- 1553
      .jmp 1534,   -- 1554
      .jmp 1556,   -- 1555
      .choose "w" (.lit 4),   -- 1556
      .br (.ne (.var "w") (.lit 0)) 1561,   -- 1557
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1558
      .assign "r" (.lit 0),   -- 1559
      .jmp 1562,   -- 1560
      .assign "r" (.lit 1),   -- 1561
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1562
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1563
      .br (.ne (.var "sn") (.var "ov")) 1568,   -- 1564
      .assign "ov" (.var "sn"),   -- 1565
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1566
      .jmp 1564,   -- 1567
      .br (.eq (.var "ov") (.lit 1)) 1571,   -- 1568
      .prim "vnode_release(dir)",   -- 1569
      .jmp 1571,   -- 1570
      .br (.ne (.var "r") (.lit 0)) 1574,   -- 1571
      .jmp 1594,   -- 1572
      .jmp 1574,   -- 1573
      .choose "m" (.lit 3),   -- 1574
      .br (.ne (.var "m") (.sym "NULL" 0)) 1594,   -- 1575
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1576
      .br (.ne (.var "x") (.sym "NULL" 0)) 1580,   -- 1577
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1578
      .jmp 1580,   -- 1579
      .assign "c" (.var "x"),   -- 1580
      .br (.ne (.var "c") (.sym "NULL" 0)) 1593,   -- 1581
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1582
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1583
      .br (.ne (.var "sn") (.var "ov")) 1588,   -- 1584
      .assign "ov" (.var "sn"),   -- 1585
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1586
      .jmp 1584,   -- 1587
      .br (.eq (.var "ov") (.lit 1)) 1591,   -- 1588
      .prim "vnode_release(w)",   -- 1589
      .jmp 1591,   -- 1590
      .assign "w" (.var "c"),   -- 1591
      .jmp 1593,   -- 1592
      .jmp 1594,   -- 1593
      .br (.ne (.var "r") (.lit 0)) 1597,   -- 1594
      .jmp 1616,   -- 1595
      .jmp 1597,   -- 1596
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1614,   -- 1597
      .choose "nd" (.lit 2),   -- 1598
      .br (.ne (.var "nd") (.lit 0)) 1612,   -- 1599
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1600
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1601
      .br (.ne (.var "sn") (.var "ov")) 1606,   -- 1602
      .assign "ov" (.var "sn"),   -- 1603
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1604
      .jmp 1602,   -- 1605
      .br (.eq (.var "ov") (.lit 1)) 1609,   -- 1606
      .prim "vnode_release(w)",   -- 1607
      .jmp 1609,   -- 1608
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1609
      .jmp 1616,   -- 1610
      .jmp 1613,   -- 1611
      .jmp 1616,   -- 1612
      .jmp 1614,   -- 1613
      .assign "cur" (.var "w"),   -- 1614
      .jmp 1479,   -- 1615
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1616
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1617
      .br (.ne (.var "sn") (.var "ov")) 1622,   -- 1618
      .assign "ov" (.var "sn"),   -- 1619
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1620
      .jmp 1618,   -- 1621
      .br (.eq (.var "ov") (.lit 1)) 1625,   -- 1622
      .prim "vnode_release(root)",   -- 1623
      .jmp 1625,   -- 1624
      .jmp 1627,   -- 1625
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1626
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1627
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1641,   -- 1628
      .assign "v" (.var "hv"),   -- 1629
      .assign "hv" (.lit 0),   -- 1630
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1631
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1632
      .br (.ne (.var "sn") (.var "ov")) 1637,   -- 1633
      .assign "ov" (.var "sn"),   -- 1634
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1635
      .jmp 1633,   -- 1636
      .br (.eq (.var "ov") (.lit 1)) 1640,   -- 1637
      .prim "vnode_release(v)",   -- 1638
      .jmp 1640,   -- 1639
      .jmp 1641,   -- 1640
      .br (.eq (.var "r") (.lit 0)) 1644,   -- 1641
      .assign "hv" (.var "w"),   -- 1642
      .jmp 1644,   -- 1643
      .assign "h_" (.lit 0),   -- 1644
      .assign "h_" (.lit 0),   -- 1645
      .assign "h_" (.lit 0),   -- 1646
      .jmp 1648,   -- 1647
      .assign "cv" (.var "hv"),   -- 1648
      .br (.ne (.var "cv") (.sym "NULL" 0)) 1669,   -- 1649
      .choose "cr" (.lit 18446744073709551616),   -- 1650
      .assign "op" (.lit 3),   -- 1651
      .br (.ne (.var "hv") (.lit 0)) 1665,   -- 1652
      .assign "v" (.var "hv"),   -- 1653
      .assign "hv" (.lit 0),   -- 1654
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1655
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1656
      .br (.ne (.var "sn") (.var "ov")) 1661,   -- 1657
      .assign "ov" (.var "sn"),   -- 1658
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1659
      .jmp 1657,   -- 1660
      .br (.eq (.var "ov") (.lit 1)) 1664,   -- 1661
      .prim "vnode_release(v)",   -- 1662
      .jmp 1664,   -- 1663
      .jmp 1665,   -- 1664
      .assign "h_" (.lit 0),   -- 1665
      .assign "h_" (.lit 0),   -- 1666
      .assign "h_" (.lit 0),   -- 1667
      .jmp 1669,   -- 1668
      .jmp 4161,   -- 1669
      .br (.eq (.var "kind") (.lit 2)) 2600,   -- 1670
      .choose "ce" (.lit 2),   -- 1671
      .br (.ne (.var "ce") (.lit 0)) 1773,   -- 1672
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1676,   -- 1673
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1674
      .jmp 1772,   -- 1675
      .assign "op" (.lit 7),   -- 1676
      .br (.eq (.var "hf") (.lit 0)) 1688,   -- 1677
      .choose "mf" (.lit 3),   -- 1678
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1679
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1680
      .br (.ne (.var "e") (.lit 0)) 1687,   -- 1681
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1682
      .br (.eq (.var "ok") (.var "e")) 1686,   -- 1683
      .assign "hf" (.var "mf"),   -- 1684
      .jmp 1686,   -- 1685
      .jmp 1687,   -- 1686
      .jmp 1688,   -- 1687
      .assign "h_" (.lit 0),   -- 1688
      .assign "h_" (.lit 0),   -- 1689
      .assign "h_" (.lit 0),   -- 1690
      .assign "op" (.lit 6),   -- 1691
      .br (.ne (.var "hf") (.lit 0)) 1697,   -- 1692
      .assign "f" (.var "hf"),   -- 1693
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1694
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1695
      .jmp 1697,   -- 1696
      .assign "h_" (.lit 0),   -- 1697
      .assign "h_" (.lit 0),   -- 1698
      .assign "h_" (.lit 0),   -- 1699
      .assign "cf" (.var "hf"),   -- 1700
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1704,   -- 1701
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1702
      .jmp 1772,   -- 1703
      .assign "op" (.lit 9),   -- 1704
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1713,   -- 1705
      .assign "f" (.var "hf"),   -- 1706
      .load "x" (Ref.at "fv" (.var "f")),   -- 1707
      .br (.ne (.var "x") (.sym "NULL" 0)) 1711,   -- 1708
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1709
      .jmp 1711,   -- 1710
      .assign "hv" (.var "x"),   -- 1711
      .jmp 1713,   -- 1712
      .assign "h_" (.lit 0),   -- 1713
      .assign "h_" (.lit 0),   -- 1714
      .assign "h_" (.lit 0),   -- 1715
      .assign "cv" (.var "hv"),   -- 1716
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1720,   -- 1717
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1718
      .jmp 1741,   -- 1719
      .choose "cr" (.lit 18446744073709551616),   -- 1720
      .br (.eq (.var "cr") (.sym "ERR(EINVAL)" 18446744073709551594)) 1724,   -- 1721
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1722
      .jmp 1724,   -- 1723
      .assign "op" (.lit 3),   -- 1724
      .br (.ne (.var "hv") (.lit 0)) 1738,   -- 1725
      .assign "v" (.var "hv"),   -- 1726
      .assign "hv" (.lit 0),   -- 1727
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1728
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1729
      .br (.ne (.var "sn") (.var "ov")) 1734,   -- 1730
      .assign "ov" (.var "sn"),   -- 1731
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1732
      .jmp 1730,   -- 1733
      .br (.eq (.var "ov") (.lit 1)) 1737,   -- 1734
      .prim "vnode_release(v)",   -- 1735
      .jmp 1737,   -- 1736
      .jmp 1738,   -- 1737
      .assign "h_" (.lit 0),   -- 1738
      .assign "h_" (.lit 0),   -- 1739
      .assign "h_" (.lit 0),   -- 1740
      .assign "op" (.lit 8),   -- 1741
      .br (.ne (.var "hf") (.lit 0)) 1769,   -- 1742
      .assign "f" (.var "hf"),   -- 1743
      .assign "hf" (.lit 0),   -- 1744
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1745
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1746
      .br (.ne (.var "sn") (.var "ov")) 1751,   -- 1747
      .assign "ov" (.var "sn"),   -- 1748
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1749
      .jmp 1747,   -- 1750
      .br (.ne (.var "ov") (.lit 1)) 1754,   -- 1751
      .jmp 1768,   -- 1752
      .jmp 1754,   -- 1753
      .prim "file_release(f)",   -- 1754
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1755
      .br (.ne (.var "x") (.sym "NULL" 0)) 1767,   -- 1756
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1757
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1758
      .br (.ne (.var "sn") (.var "ov")) 1763,   -- 1759
      .assign "ov" (.var "sn"),   -- 1760
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1761
      .jmp 1759,   -- 1762
      .br (.eq (.var "ov") (.lit 1)) 1766,   -- 1763
      .prim "vnode_release(x)",   -- 1764
      .jmp 1766,   -- 1765
      .jmp 1767,   -- 1766
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1767
      .jmp 1769,   -- 1768
      .assign "h_" (.lit 0),   -- 1769
      .assign "h_" (.lit 0),   -- 1770
      .assign "h_" (.lit 0),   -- 1771
      .jmp 2599,   -- 1772
      .choose "ce" (.lit 2),   -- 1773
      .br (.ne (.var "ce") (.lit 0)) 2059,   -- 1774
      .choose "a" (.lit 2),   -- 1775
      .br (.eq (.var "a") (.lit 0)) 1779,   -- 1776
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1777
      .jmp 2058,   -- 1778
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1981,   -- 1779
      .assign "op" (.lit 13),   -- 1780
      .assign "ls" (.var "hv"),   -- 1781
      .assign "lk" (.lit 0),   -- 1782
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1798,   -- 1783
      .choose "root" (.lit 4),   -- 1784
      .br (.ne (.var "root") (.lit 0)) 1788,   -- 1785
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1786
      .jmp 1788,   -- 1787
      .br (.ne (.var "root") (.sym "NULL" 0)) 1797,   -- 1788
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1793,   -- 1789
      .assign "start" (.var "ls"),   -- 1790
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1791
      .jmp 1796,   -- 1792
      .choose "start" (.lit 3),   -- 1793
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1794
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1795
      .jmp 1797,   -- 1796
      .jmp 1808,   -- 1797
      .choose "m" (.lit 3),   -- 1798
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1799
      .br (.ne (.var "x") (.sym "NULL" 0)) 1803,   -- 1800
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1801
      .jmp 1803,   -- 1802
      .assign "root" (.var "x"),   -- 1803
      .br (.ne (.var "root") (.sym "NULL" 0)) 1808,   -- 1804
      .assign "start" (.var "root"),   -- 1805
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1806
      .jmp 1808,   -- 1807
      .br (.ne (.var "root") (.sym "NULL" 0)) 1971,   -- 1808
      .assign "cur" (.var "start"),   -- 1809
      .choose "wk" (.lit 2),   -- 1810
      .br (.ne (.var "wk") (.lit 0)) 1824,   -- 1811
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1812
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1813
      .br (.ne (.var "sn") (.var "ov")) 1818,   -- 1814
      .assign "ov" (.var "sn"),   -- 1815
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1816
      .jmp 1814,   -- 1817
      .br (.eq (.var "ov") (.lit 1)) 1821,   -- 1818
      .prim "vnode_release(cur)",   -- 1819
      .jmp 1821,   -- 1820
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1821
      .assign "cur" (.var "root"),   -- 1822
      .jmp 1824,   -- 1823
      .br .tt 1961,   -- 1824
      .choose "wk" (.lit 5),   -- 1825
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1831,   -- 1826
      .assign "w" (.var "cur"),   -- 1827
      .assign "r" (.lit 0),   -- 1828
      .jmp 1961,   -- 1829
      .jmp 1831,   -- 1830
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1844,   -- 1831
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1832
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1833
      .br (.ne (.var "sn") (.var "ov")) 1838,   -- 1834
      .assign "ov" (.var "sn"),   -- 1835
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1836
      .jmp 1834,   -- 1837
      .br (.eq (.var "ov") (.lit 1)) 1841,   -- 1838
      .prim "vnode_release(cur)",   -- 1839
      .jmp 1841,   -- 1840
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1841
      .jmp 1961,   -- 1842
      .jmp 1844,   -- 1843
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1857,   -- 1844
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1845
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1846
      .br (.ne (.var "sn") (.var "ov")) 1851,   -- 1847
      .assign "ov" (.var "sn"),   -- 1848
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1849
      .jmp 1847,   -- 1850
      .br (.eq (.var "ov") (.lit 1)) 1854,   -- 1851
      .prim "vnode_release(cur)",   -- 1852
      .jmp 1854,   -- 1853
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1854
      .jmp 1961,   -- 1855
      .jmp 1857,   -- 1856
      .assign "dir" (.var "cur"),   -- 1857
      .choose "sk" (.lit 4),   -- 1858
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1872,   -- 1859
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1860
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1861
      .br (.ne (.var "sn") (.var "ov")) 1866,   -- 1862
      .assign "ov" (.var "sn"),   -- 1863
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1864
      .jmp 1862,   -- 1865
      .br (.eq (.var "ov") (.lit 1)) 1869,   -- 1866
      .prim "vnode_release(dir)",   -- 1867
      .jmp 1869,   -- 1868
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1869
      .jmp 1939,   -- 1870
      .jmp 1872,   -- 1871
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1877,   -- 1872
      .assign "w" (.var "dir"),   -- 1873
      .assign "r" (.lit 0),   -- 1874
      .jmp 1939,   -- 1875
      .jmp 1877,   -- 1876
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1901,   -- 1877
      .choose "m" (.lit 3),   -- 1878
      .br (.ne (.var "m") (.sym "NULL" 0)) 1900,   -- 1879
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1880
      .br (.ne (.var "x") (.sym "NULL" 0)) 1884,   -- 1881
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1882
      .jmp 1884,   -- 1883
      .assign "c" (.var "x"),   -- 1884
      .br (.ne (.var "c") (.sym "NULL" 0)) 1898,   -- 1885
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1886
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1887
      .br (.ne (.var "sn") (.var "ov")) 1892,   -- 1888
      .assign "ov" (.var "sn"),   -- 1889
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1890
      .jmp 1888,   -- 1891
      .br (.eq (.var "ov") (.lit 1)) 1895,   -- 1892
      .prim "vnode_release(dir)",   -- 1893
      .jmp 1895,   -- 1894
      .assign "dir" (.var "c"),   -- 1895
      .choose "m" (.lit 3),   -- 1896
      .jmp 1899,   -- 1897
      .assign "m" (.sym "NULL" 0),   -- 1898
      .jmp 1879,   -- 1899
      .jmp 1901,   -- 1900
      .choose "w" (.lit 4),   -- 1901
      .br (.ne (.var "w") (.lit 0)) 1906,   -- 1902
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1903
      .assign "r" (.lit 0),   -- 1904
      .jmp 1907,   -- 1905
      .assign "r" (.lit 1),   -- 1906
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1907
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1908
      .br (.ne (.var "sn") (.var "ov")) 1913,   -- 1909
      .assign "ov" (.var "sn"),   -- 1910
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1911
      .jmp 1909,   -- 1912
      .br (.eq (.var "ov") (.lit 1)) 1916,   -- 1913
      .prim "vnode_release(dir)",   -- 1914
      .jmp 1916,   -- 1915
      .br (.ne (.var "r") (.lit 0)) 1919,   -- 1916
      .jmp 1939,   -- 1917
      .jmp 1919,   -- 1918
      .choose "m" (.lit 3),   -- 1919
      .br (.ne (.var "m") (.sym "NULL" 0)) 1939,   -- 1920
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1921
      .br (.ne (.var "x") (.sym "NULL" 0)) 1925,   -- 1922
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1923
      .jmp 1925,   -- 1924
      .assign "c" (.var "x"),   -- 1925
      .br (.ne (.var "c") (.sym "NULL" 0)) 1938,   -- 1926
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1927
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1928
      .br (.ne (.var "sn") (.var "ov")) 1933,   -- 1929
      .assign "ov" (.var "sn"),   -- 1930
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1931
      .jmp 1929,   -- 1932
      .br (.eq (.var "ov") (.lit 1)) 1936,   -- 1933
      .prim "vnode_release(w)",   -- 1934
      .jmp 1936,   -- 1935
      .assign "w" (.var "c"),   -- 1936
      .jmp 1938,   -- 1937
      .jmp 1939,   -- 1938
      .br (.ne (.var "r") (.lit 0)) 1942,   -- 1939
      .jmp 1961,   -- 1940
      .jmp 1942,   -- 1941
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1959,   -- 1942
      .choose "nd" (.lit 2),   -- 1943
      .br (.ne (.var "nd") (.lit 0)) 1957,   -- 1944
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1945
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1946
      .br (.ne (.var "sn") (.var "ov")) 1951,   -- 1947
      .assign "ov" (.var "sn"),   -- 1948
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1949
      .jmp 1947,   -- 1950
      .br (.eq (.var "ov") (.lit 1)) 1954,   -- 1951
      .prim "vnode_release(w)",   -- 1952
      .jmp 1954,   -- 1953
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1954
      .jmp 1961,   -- 1955
      .jmp 1958,   -- 1956
      .jmp 1961,   -- 1957
      .jmp 1959,   -- 1958
      .assign "cur" (.var "w"),   -- 1959
      .jmp 1824,   -- 1960
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1961
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1962
      .br (.ne (.var "sn") (.var "ov")) 1967,   -- 1963
      .assign "ov" (.var "sn"),   -- 1964
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1965
      .jmp 1963,   -- 1966
      .br (.eq (.var "ov") (.lit 1)) 1970,   -- 1967
      .prim "vnode_release(root)",   -- 1968
      .jmp 1970,   -- 1969
      .jmp 1972,   -- 1970
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1971
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1972
      .assign "t_" (.lit 0),   -- 1973
      .br (.eq (.var "r") (.lit 0)) 1977,   -- 1974
      .assign "hv" (.var "w"),   -- 1975
      .jmp 1977,   -- 1976
      .assign "h_" (.lit 0),   -- 1977
      .assign "h_" (.lit 0),   -- 1978
      .assign "h_" (.lit 0),   -- 1979
      .jmp 2058,   -- 1980
      .assign "op" (.lit 7),   -- 1981
      .br (.eq (.var "hf") (.lit 0)) 1993,   -- 1982
      .choose "mf" (.lit 3),   -- 1983
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1984
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1985
      .br (.ne (.var "e") (.lit 0)) 1992,   -- 1986
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1987
      .br (.eq (.var "ok") (.var "e")) 1991,   -- 1988
      .assign "hf" (.var "mf"),   -- 1989
      .jmp 1991,   -- 1990
      .jmp 1992,   -- 1991
      .jmp 1993,   -- 1992
      .assign "h_" (.lit 0),   -- 1993
      .assign "h_" (.lit 0),   -- 1994
      .assign "h_" (.lit 0),   -- 1995
      .assign "op" (.lit 6),   -- 1996
      .br (.ne (.var "hf") (.lit 0)) 2002,   -- 1997
      .assign "f" (.var "hf"),   -- 1998
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1999
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2000
      .jmp 2002,   -- 2001
      .assign "h_" (.lit 0),   -- 2002
      .assign "h_" (.lit 0),   -- 2003
      .assign "h_" (.lit 0),   -- 2004
      .assign "cf" (.var "hf"),   -- 2005
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2009,   -- 2006
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2007
      .jmp 2058,   -- 2008
      .assign "op" (.lit 9),   -- 2009
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2018,   -- 2010
      .assign "f" (.var "hf"),   -- 2011
      .load "x" (Ref.at "fv" (.var "f")),   -- 2012
      .br (.ne (.var "x") (.sym "NULL" 0)) 2016,   -- 2013
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2014
      .jmp 2016,   -- 2015
      .assign "hv" (.var "x"),   -- 2016
      .jmp 2018,   -- 2017
      .assign "h_" (.lit 0),   -- 2018
      .assign "h_" (.lit 0),   -- 2019
      .assign "h_" (.lit 0),   -- 2020
      .assign "cv" (.var "hv"),   -- 2021
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2025,   -- 2022
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2023
      .jmp 2027,   -- 2024
      .assign "cr" (.lit 0),   -- 2025
      .assign "g_" (.lit 0),   -- 2026
      .assign "op" (.lit 8),   -- 2027
      .br (.ne (.var "hf") (.lit 0)) 2055,   -- 2028
      .assign "f" (.var "hf"),   -- 2029
      .assign "hf" (.lit 0),   -- 2030
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2031
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2032
      .br (.ne (.var "sn") (.var "ov")) 2037,   -- 2033
      .assign "ov" (.var "sn"),   -- 2034
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2035
      .jmp 2033,   -- 2036
      .br (.ne (.var "ov") (.lit 1)) 2040,   -- 2037
      .jmp 2054,   -- 2038
      .jmp 2040,   -- 2039
      .prim "file_release(f)",   -- 2040
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2041
      .br (.ne (.var "x") (.sym "NULL" 0)) 2053,   -- 2042
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2043
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2044
      .br (.ne (.var "sn") (.var "ov")) 2049,   -- 2045
      .assign "ov" (.var "sn"),   -- 2046
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2047
      .jmp 2045,   -- 2048
      .br (.eq (.var "ov") (.lit 1)) 2052,   -- 2049
      .prim "vnode_release(x)",   -- 2050
      .jmp 2052,   -- 2051
      .jmp 2053,   -- 2052
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2053
      .jmp 2055,   -- 2054
      .assign "h_" (.lit 0),   -- 2055
      .assign "h_" (.lit 0),   -- 2056
      .assign "h_" (.lit 0),   -- 2057
      .jmp 2578,   -- 2058
      .choose "b" (.lit 2),   -- 2059
      .br (.ne (.var "b") (.lit 0)) 2262,   -- 2060
      .assign "op" (.lit 13),   -- 2061
      .assign "ls" (.var "hv"),   -- 2062
      .assign "lk" (.lit 0),   -- 2063
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2079,   -- 2064
      .choose "root" (.lit 4),   -- 2065
      .br (.ne (.var "root") (.lit 0)) 2069,   -- 2066
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2067
      .jmp 2069,   -- 2068
      .br (.ne (.var "root") (.sym "NULL" 0)) 2078,   -- 2069
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2074,   -- 2070
      .assign "start" (.var "ls"),   -- 2071
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2072
      .jmp 2077,   -- 2073
      .choose "start" (.lit 3),   -- 2074
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2075
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2076
      .jmp 2078,   -- 2077
      .jmp 2089,   -- 2078
      .choose "m" (.lit 3),   -- 2079
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2080
      .br (.ne (.var "x") (.sym "NULL" 0)) 2084,   -- 2081
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2082
      .jmp 2084,   -- 2083
      .assign "root" (.var "x"),   -- 2084
      .br (.ne (.var "root") (.sym "NULL" 0)) 2089,   -- 2085
      .assign "start" (.var "root"),   -- 2086
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2087
      .jmp 2089,   -- 2088
      .br (.ne (.var "root") (.sym "NULL" 0)) 2252,   -- 2089
      .assign "cur" (.var "start"),   -- 2090
      .choose "wk" (.lit 2),   -- 2091
      .br (.ne (.var "wk") (.lit 0)) 2105,   -- 2092
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2093
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2094
      .br (.ne (.var "sn") (.var "ov")) 2099,   -- 2095
      .assign "ov" (.var "sn"),   -- 2096
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2097
      .jmp 2095,   -- 2098
      .br (.eq (.var "ov") (.lit 1)) 2102,   -- 2099
      .prim "vnode_release(cur)",   -- 2100
      .jmp 2102,   -- 2101
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2102
      .assign "cur" (.var "root"),   -- 2103
      .jmp 2105,   -- 2104
      .br .tt 2242,   -- 2105
      .choose "wk" (.lit 5),   -- 2106
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2112,   -- 2107
      .assign "w" (.var "cur"),   -- 2108
      .assign "r" (.lit 0),   -- 2109
      .jmp 2242,   -- 2110
      .jmp 2112,   -- 2111
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2125,   -- 2112
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2113
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2114
      .br (.ne (.var "sn") (.var "ov")) 2119,   -- 2115
      .assign "ov" (.var "sn"),   -- 2116
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2117
      .jmp 2115,   -- 2118
      .br (.eq (.var "ov") (.lit 1)) 2122,   -- 2119
      .prim "vnode_release(cur)",   -- 2120
      .jmp 2122,   -- 2121
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2122
      .jmp 2242,   -- 2123
      .jmp 2125,   -- 2124
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2138,   -- 2125
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2126
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2127
      .br (.ne (.var "sn") (.var "ov")) 2132,   -- 2128
      .assign "ov" (.var "sn"),   -- 2129
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2130
      .jmp 2128,   -- 2131
      .br (.eq (.var "ov") (.lit 1)) 2135,   -- 2132
      .prim "vnode_release(cur)",   -- 2133
      .jmp 2135,   -- 2134
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2135
      .jmp 2242,   -- 2136
      .jmp 2138,   -- 2137
      .assign "dir" (.var "cur"),   -- 2138
      .choose "sk" (.lit 4),   -- 2139
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2153,   -- 2140
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2141
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2142
      .br (.ne (.var "sn") (.var "ov")) 2147,   -- 2143
      .assign "ov" (.var "sn"),   -- 2144
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2145
      .jmp 2143,   -- 2146
      .br (.eq (.var "ov") (.lit 1)) 2150,   -- 2147
      .prim "vnode_release(dir)",   -- 2148
      .jmp 2150,   -- 2149
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2150
      .jmp 2220,   -- 2151
      .jmp 2153,   -- 2152
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2158,   -- 2153
      .assign "w" (.var "dir"),   -- 2154
      .assign "r" (.lit 0),   -- 2155
      .jmp 2220,   -- 2156
      .jmp 2158,   -- 2157
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2182,   -- 2158
      .choose "m" (.lit 3),   -- 2159
      .br (.ne (.var "m") (.sym "NULL" 0)) 2181,   -- 2160
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2161
      .br (.ne (.var "x") (.sym "NULL" 0)) 2165,   -- 2162
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2163
      .jmp 2165,   -- 2164
      .assign "c" (.var "x"),   -- 2165
      .br (.ne (.var "c") (.sym "NULL" 0)) 2179,   -- 2166
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2167
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2168
      .br (.ne (.var "sn") (.var "ov")) 2173,   -- 2169
      .assign "ov" (.var "sn"),   -- 2170
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2171
      .jmp 2169,   -- 2172
      .br (.eq (.var "ov") (.lit 1)) 2176,   -- 2173
      .prim "vnode_release(dir)",   -- 2174
      .jmp 2176,   -- 2175
      .assign "dir" (.var "c"),   -- 2176
      .choose "m" (.lit 3),   -- 2177
      .jmp 2180,   -- 2178
      .assign "m" (.sym "NULL" 0),   -- 2179
      .jmp 2160,   -- 2180
      .jmp 2182,   -- 2181
      .choose "w" (.lit 4),   -- 2182
      .br (.ne (.var "w") (.lit 0)) 2187,   -- 2183
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2184
      .assign "r" (.lit 0),   -- 2185
      .jmp 2188,   -- 2186
      .assign "r" (.lit 1),   -- 2187
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2188
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2189
      .br (.ne (.var "sn") (.var "ov")) 2194,   -- 2190
      .assign "ov" (.var "sn"),   -- 2191
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2192
      .jmp 2190,   -- 2193
      .br (.eq (.var "ov") (.lit 1)) 2197,   -- 2194
      .prim "vnode_release(dir)",   -- 2195
      .jmp 2197,   -- 2196
      .br (.ne (.var "r") (.lit 0)) 2200,   -- 2197
      .jmp 2220,   -- 2198
      .jmp 2200,   -- 2199
      .choose "m" (.lit 3),   -- 2200
      .br (.ne (.var "m") (.sym "NULL" 0)) 2220,   -- 2201
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2202
      .br (.ne (.var "x") (.sym "NULL" 0)) 2206,   -- 2203
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2204
      .jmp 2206,   -- 2205
      .assign "c" (.var "x"),   -- 2206
      .br (.ne (.var "c") (.sym "NULL" 0)) 2219,   -- 2207
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2208
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2209
      .br (.ne (.var "sn") (.var "ov")) 2214,   -- 2210
      .assign "ov" (.var "sn"),   -- 2211
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2212
      .jmp 2210,   -- 2213
      .br (.eq (.var "ov") (.lit 1)) 2217,   -- 2214
      .prim "vnode_release(w)",   -- 2215
      .jmp 2217,   -- 2216
      .assign "w" (.var "c"),   -- 2217
      .jmp 2219,   -- 2218
      .jmp 2220,   -- 2219
      .br (.ne (.var "r") (.lit 0)) 2223,   -- 2220
      .jmp 2242,   -- 2221
      .jmp 2223,   -- 2222
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 2240,   -- 2223
      .choose "nd" (.lit 2),   -- 2224
      .br (.ne (.var "nd") (.lit 0)) 2238,   -- 2225
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2226
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2227
      .br (.ne (.var "sn") (.var "ov")) 2232,   -- 2228
      .assign "ov" (.var "sn"),   -- 2229
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2230
      .jmp 2228,   -- 2231
      .br (.eq (.var "ov") (.lit 1)) 2235,   -- 2232
      .prim "vnode_release(w)",   -- 2233
      .jmp 2235,   -- 2234
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2235
      .jmp 2242,   -- 2236
      .jmp 2239,   -- 2237
      .jmp 2242,   -- 2238
      .jmp 2240,   -- 2239
      .assign "cur" (.var "w"),   -- 2240
      .jmp 2105,   -- 2241
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2242
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2243
      .br (.ne (.var "sn") (.var "ov")) 2248,   -- 2244
      .assign "ov" (.var "sn"),   -- 2245
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2246
      .jmp 2244,   -- 2247
      .br (.eq (.var "ov") (.lit 1)) 2251,   -- 2248
      .prim "vnode_release(root)",   -- 2249
      .jmp 2251,   -- 2250
      .jmp 2253,   -- 2251
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2252
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2253
      .assign "t_" (.lit 0),   -- 2254
      .br (.eq (.var "r") (.lit 0)) 2258,   -- 2255
      .assign "hv" (.var "w"),   -- 2256
      .jmp 2258,   -- 2257
      .assign "h_" (.lit 0),   -- 2258
      .assign "h_" (.lit 0),   -- 2259
      .assign "h_" (.lit 0),   -- 2260
      .jmp 2578,   -- 2261
      .assign "g_" (.lit 0),   -- 2262
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 2266,   -- 2263
      .assign "cr" (.lit 0),   -- 2264
      .jmp 2364,   -- 2265
      .assign "op" (.lit 7),   -- 2266
      .br (.eq (.var "hf") (.lit 0)) 2278,   -- 2267
      .choose "mf" (.lit 3),   -- 2268
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 2269
      .load "e" (Ref.at "fext" (.var "mf")),   -- 2270
      .br (.ne (.var "e") (.lit 0)) 2277,   -- 2271
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2272
      .br (.eq (.var "ok") (.var "e")) 2276,   -- 2273
      .assign "hf" (.var "mf"),   -- 2274
      .jmp 2276,   -- 2275
      .jmp 2277,   -- 2276
      .jmp 2278,   -- 2277
      .assign "h_" (.lit 0),   -- 2278
      .assign "h_" (.lit 0),   -- 2279
      .assign "h_" (.lit 0),   -- 2280
      .assign "op" (.lit 6),   -- 2281
      .br (.ne (.var "hf") (.lit 0)) 2287,   -- 2282
      .assign "f" (.var "hf"),   -- 2283
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 2284
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2285
      .jmp 2287,   -- 2286
      .assign "h_" (.lit 0),   -- 2287
      .assign "h_" (.lit 0),   -- 2288
      .assign "h_" (.lit 0),   -- 2289
      .assign "cf" (.var "hf"),   -- 2290
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2294,   -- 2291
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2292
      .jmp 2364,   -- 2293
      .assign "cr" (.lit 0),   -- 2294
      .assign "op" (.lit 9),   -- 2295
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2304,   -- 2296
      .assign "f" (.var "hf"),   -- 2297
      .load "x" (Ref.at "fv" (.var "f")),   -- 2298
      .br (.ne (.var "x") (.sym "NULL" 0)) 2302,   -- 2299
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2300
      .jmp 2302,   -- 2301
      .assign "hv" (.var "x"),   -- 2302
      .jmp 2304,   -- 2303
      .assign "h_" (.lit 0),   -- 2304
      .assign "h_" (.lit 0),   -- 2305
      .assign "h_" (.lit 0),   -- 2306
      .assign "cv" (.var "hv"),   -- 2307
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2311,   -- 2308
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2309
      .jmp 2333,   -- 2310
      .choose "d" (.lit 2),   -- 2311
      .br (.eq (.var "d") (.lit 0)) 2332,   -- 2312
      .assign "op" (.lit 3),   -- 2313
      .br (.ne (.var "hv") (.lit 0)) 2327,   -- 2314
      .assign "v" (.var "hv"),   -- 2315
      .assign "hv" (.lit 0),   -- 2316
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2317
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2318
      .br (.ne (.var "sn") (.var "ov")) 2323,   -- 2319
      .assign "ov" (.var "sn"),   -- 2320
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2321
      .jmp 2319,   -- 2322
      .br (.eq (.var "ov") (.lit 1)) 2326,   -- 2323
      .prim "vnode_release(v)",   -- 2324
      .jmp 2326,   -- 2325
      .jmp 2327,   -- 2326
      .assign "h_" (.lit 0),   -- 2327
      .assign "h_" (.lit 0),   -- 2328
      .assign "h_" (.lit 0),   -- 2329
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2330
      .jmp 2333,   -- 2331
      .assign "g_" (.lit 0),   -- 2332
      .assign "op" (.lit 8),   -- 2333
      .br (.ne (.var "hf") (.lit 0)) 2361,   -- 2334
      .assign "f" (.var "hf"),   -- 2335
      .assign "hf" (.lit 0),   -- 2336
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2337
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2338
      .br (.ne (.var "sn") (.var "ov")) 2343,   -- 2339
      .assign "ov" (.var "sn"),   -- 2340
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2341
      .jmp 2339,   -- 2342
      .br (.ne (.var "ov") (.lit 1)) 2346,   -- 2343
      .jmp 2360,   -- 2344
      .jmp 2346,   -- 2345
      .prim "file_release(f)",   -- 2346
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2347
      .br (.ne (.var "x") (.sym "NULL" 0)) 2359,   -- 2348
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2349
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2350
      .br (.ne (.var "sn") (.var "ov")) 2355,   -- 2351
      .assign "ov" (.var "sn"),   -- 2352
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2353
      .jmp 2351,   -- 2354
      .br (.eq (.var "ov") (.lit 1)) 2358,   -- 2355
      .prim "vnode_release(x)",   -- 2356
      .jmp 2358,   -- 2357
      .jmp 2359,   -- 2358
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2359
      .jmp 2361,   -- 2360
      .assign "h_" (.lit 0),   -- 2361
      .assign "h_" (.lit 0),   -- 2362
      .assign "h_" (.lit 0),   -- 2363
      .br (.eq (.var "cr") (.lit 0)) 2578,   -- 2364
      .assign "op" (.lit 13),   -- 2365
      .assign "ls" (.var "hv"),   -- 2366
      .assign "lk" (.lit 0),   -- 2367
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2383,   -- 2368
      .choose "root" (.lit 4),   -- 2369
      .br (.ne (.var "root") (.lit 0)) 2373,   -- 2370
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2371
      .jmp 2373,   -- 2372
      .br (.ne (.var "root") (.sym "NULL" 0)) 2382,   -- 2373
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2378,   -- 2374
      .assign "start" (.var "ls"),   -- 2375
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2376
      .jmp 2381,   -- 2377
      .choose "start" (.lit 3),   -- 2378
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2379
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2380
      .jmp 2382,   -- 2381
      .jmp 2393,   -- 2382
      .choose "m" (.lit 3),   -- 2383
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2384
      .br (.ne (.var "x") (.sym "NULL" 0)) 2388,   -- 2385
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2386
      .jmp 2388,   -- 2387
      .assign "root" (.var "x"),   -- 2388
      .br (.ne (.var "root") (.sym "NULL" 0)) 2393,   -- 2389
      .assign "start" (.var "root"),   -- 2390
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2391
      .jmp 2393,   -- 2392
      .br (.ne (.var "root") (.sym "NULL" 0)) 2556,   -- 2393
      .assign "cur" (.var "start"),   -- 2394
      .choose "wk" (.lit 2),   -- 2395
      .br (.ne (.var "wk") (.lit 0)) 2409,   -- 2396
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2397
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2398
      .br (.ne (.var "sn") (.var "ov")) 2403,   -- 2399
      .assign "ov" (.var "sn"),   -- 2400
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2401
      .jmp 2399,   -- 2402
      .br (.eq (.var "ov") (.lit 1)) 2406,   -- 2403
      .prim "vnode_release(cur)",   -- 2404
      .jmp 2406,   -- 2405
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2406
      .assign "cur" (.var "root"),   -- 2407
      .jmp 2409,   -- 2408
      .br .tt 2546,   -- 2409
      .choose "wk" (.lit 5),   -- 2410
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2416,   -- 2411
      .assign "w" (.var "cur"),   -- 2412
      .assign "r" (.lit 0),   -- 2413
      .jmp 2546,   -- 2414
      .jmp 2416,   -- 2415
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2429,   -- 2416
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2417
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2418
      .br (.ne (.var "sn") (.var "ov")) 2423,   -- 2419
      .assign "ov" (.var "sn"),   -- 2420
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2421
      .jmp 2419,   -- 2422
      .br (.eq (.var "ov") (.lit 1)) 2426,   -- 2423
      .prim "vnode_release(cur)",   -- 2424
      .jmp 2426,   -- 2425
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2426
      .jmp 2546,   -- 2427
      .jmp 2429,   -- 2428
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2442,   -- 2429
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2430
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2431
      .br (.ne (.var "sn") (.var "ov")) 2436,   -- 2432
      .assign "ov" (.var "sn"),   -- 2433
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2434
      .jmp 2432,   -- 2435
      .br (.eq (.var "ov") (.lit 1)) 2439,   -- 2436
      .prim "vnode_release(cur)",   -- 2437
      .jmp 2439,   -- 2438
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2439
      .jmp 2546,   -- 2440
      .jmp 2442,   -- 2441
      .assign "dir" (.var "cur"),   -- 2442
      .choose "sk" (.lit 4),   -- 2443
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2457,   -- 2444
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2445
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2446
      .br (.ne (.var "sn") (.var "ov")) 2451,   -- 2447
      .assign "ov" (.var "sn"),   -- 2448
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2449
      .jmp 2447,   -- 2450
      .br (.eq (.var "ov") (.lit 1)) 2454,   -- 2451
      .prim "vnode_release(dir)",   -- 2452
      .jmp 2454,   -- 2453
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2454
      .jmp 2524,   -- 2455
      .jmp 2457,   -- 2456
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2462,   -- 2457
      .assign "w" (.var "dir"),   -- 2458
      .assign "r" (.lit 0),   -- 2459
      .jmp 2524,   -- 2460
      .jmp 2462,   -- 2461
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2486,   -- 2462
      .choose "m" (.lit 3),   -- 2463
      .br (.ne (.var "m") (.sym "NULL" 0)) 2485,   -- 2464
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2465
      .br (.ne (.var "x") (.sym "NULL" 0)) 2469,   -- 2466
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2467
      .jmp 2469,   -- 2468
      .assign "c" (.var "x"),   -- 2469
      .br (.ne (.var "c") (.sym "NULL" 0)) 2483,   -- 2470
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2471
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2472
      .br (.ne (.var "sn") (.var "ov")) 2477,   -- 2473
      .assign "ov" (.var "sn"),   -- 2474
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2475
      .jmp 2473,   -- 2476
      .br (.eq (.var "ov") (.lit 1)) 2480,   -- 2477
      .prim "vnode_release(dir)",   -- 2478
      .jmp 2480,   -- 2479
      .assign "dir" (.var "c"),   -- 2480
      .choose "m" (.lit 3),   -- 2481
      .jmp 2484,   -- 2482
      .assign "m" (.sym "NULL" 0),   -- 2483
      .jmp 2464,   -- 2484
      .jmp 2486,   -- 2485
      .choose "w" (.lit 4),   -- 2486
      .br (.ne (.var "w") (.lit 0)) 2491,   -- 2487
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2488
      .assign "r" (.lit 0),   -- 2489
      .jmp 2492,   -- 2490
      .assign "r" (.lit 1),   -- 2491
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2492
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2493
      .br (.ne (.var "sn") (.var "ov")) 2498,   -- 2494
      .assign "ov" (.var "sn"),   -- 2495
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2496
      .jmp 2494,   -- 2497
      .br (.eq (.var "ov") (.lit 1)) 2501,   -- 2498
      .prim "vnode_release(dir)",   -- 2499
      .jmp 2501,   -- 2500
      .br (.ne (.var "r") (.lit 0)) 2504,   -- 2501
      .jmp 2524,   -- 2502
      .jmp 2504,   -- 2503
      .choose "m" (.lit 3),   -- 2504
      .br (.ne (.var "m") (.sym "NULL" 0)) 2524,   -- 2505
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2506
      .br (.ne (.var "x") (.sym "NULL" 0)) 2510,   -- 2507
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2508
      .jmp 2510,   -- 2509
      .assign "c" (.var "x"),   -- 2510
      .br (.ne (.var "c") (.sym "NULL" 0)) 2523,   -- 2511
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2512
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2513
      .br (.ne (.var "sn") (.var "ov")) 2518,   -- 2514
      .assign "ov" (.var "sn"),   -- 2515
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2516
      .jmp 2514,   -- 2517
      .br (.eq (.var "ov") (.lit 1)) 2521,   -- 2518
      .prim "vnode_release(w)",   -- 2519
      .jmp 2521,   -- 2520
      .assign "w" (.var "c"),   -- 2521
      .jmp 2523,   -- 2522
      .jmp 2524,   -- 2523
      .br (.ne (.var "r") (.lit 0)) 2527,   -- 2524
      .jmp 2546,   -- 2525
      .jmp 2527,   -- 2526
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 2544,   -- 2527
      .choose "nd" (.lit 2),   -- 2528
      .br (.ne (.var "nd") (.lit 0)) 2542,   -- 2529
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2530
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2531
      .br (.ne (.var "sn") (.var "ov")) 2536,   -- 2532
      .assign "ov" (.var "sn"),   -- 2533
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2534
      .jmp 2532,   -- 2535
      .br (.eq (.var "ov") (.lit 1)) 2539,   -- 2536
      .prim "vnode_release(w)",   -- 2537
      .jmp 2539,   -- 2538
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2539
      .jmp 2546,   -- 2540
      .jmp 2543,   -- 2541
      .jmp 2546,   -- 2542
      .jmp 2544,   -- 2543
      .assign "cur" (.var "w"),   -- 2544
      .jmp 2409,   -- 2545
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2546
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2547
      .br (.ne (.var "sn") (.var "ov")) 2552,   -- 2548
      .assign "ov" (.var "sn"),   -- 2549
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2550
      .jmp 2548,   -- 2551
      .br (.eq (.var "ov") (.lit 1)) 2555,   -- 2552
      .prim "vnode_release(root)",   -- 2553
      .jmp 2555,   -- 2554
      .jmp 2557,   -- 2555
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2556
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2557
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2571,   -- 2558
      .assign "v" (.var "hv"),   -- 2559
      .assign "hv" (.lit 0),   -- 2560
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2561
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2562
      .br (.ne (.var "sn") (.var "ov")) 2567,   -- 2563
      .assign "ov" (.var "sn"),   -- 2564
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2565
      .jmp 2563,   -- 2566
      .br (.eq (.var "ov") (.lit 1)) 2570,   -- 2567
      .prim "vnode_release(v)",   -- 2568
      .jmp 2570,   -- 2569
      .jmp 2571,   -- 2570
      .br (.eq (.var "r") (.lit 0)) 2574,   -- 2571
      .assign "hv" (.var "w"),   -- 2572
      .jmp 2574,   -- 2573
      .assign "h_" (.lit 0),   -- 2574
      .assign "h_" (.lit 0),   -- 2575
      .assign "h_" (.lit 0),   -- 2576
      .jmp 2578,   -- 2577
      .assign "cv" (.var "hv"),   -- 2578
      .br (.ne (.var "cv") (.sym "NULL" 0)) 2599,   -- 2579
      .choose "cr" (.lit 18446744073709551616),   -- 2580
      .assign "op" (.lit 3),   -- 2581
      .br (.ne (.var "hv") (.lit 0)) 2595,   -- 2582
      .assign "v" (.var "hv"),   -- 2583
      .assign "hv" (.lit 0),   -- 2584
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2585
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2586
      .br (.ne (.var "sn") (.var "ov")) 2591,   -- 2587
      .assign "ov" (.var "sn"),   -- 2588
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2589
      .jmp 2587,   -- 2590
      .br (.eq (.var "ov") (.lit 1)) 2594,   -- 2591
      .prim "vnode_release(v)",   -- 2592
      .jmp 2594,   -- 2593
      .jmp 2595,   -- 2594
      .assign "h_" (.lit 0),   -- 2595
      .assign "h_" (.lit 0),   -- 2596
      .assign "h_" (.lit 0),   -- 2597
      .jmp 2599,   -- 2598
      .jmp 4161,   -- 2599
      .br (.eq (.var "kind") (.lit 3)) 2889,   -- 2600
      .choose "fs" (.lit 2),   -- 2601
      .br (.eq (.var "fs") (.sym "NULL" 0)) 2605,   -- 2602
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 2603
      .jmp 2888,   -- 2604
      .assign "op" (.lit 13),   -- 2605
      .assign "ls" (.var "hv"),   -- 2606
      .assign "lk" (.lit 0),   -- 2607
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2623,   -- 2608
      .choose "root" (.lit 4),   -- 2609
      .br (.ne (.var "root") (.lit 0)) 2613,   -- 2610
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2611
      .jmp 2613,   -- 2612
      .br (.ne (.var "root") (.sym "NULL" 0)) 2622,   -- 2613
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2618,   -- 2614
      .assign "start" (.var "ls"),   -- 2615
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2616
      .jmp 2621,   -- 2617
      .choose "start" (.lit 3),   -- 2618
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2619
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2620
      .jmp 2622,   -- 2621
      .jmp 2633,   -- 2622
      .choose "m" (.lit 3),   -- 2623
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2624
      .br (.ne (.var "x") (.sym "NULL" 0)) 2628,   -- 2625
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2626
      .jmp 2628,   -- 2627
      .assign "root" (.var "x"),   -- 2628
      .br (.ne (.var "root") (.sym "NULL" 0)) 2633,   -- 2629
      .assign "start" (.var "root"),   -- 2630
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2631
      .jmp 2633,   -- 2632
      .br (.ne (.var "root") (.sym "NULL" 0)) 2796,   -- 2633
      .assign "cur" (.var "start"),   -- 2634
      .choose "wk" (.lit 2),   -- 2635
      .br (.ne (.var "wk") (.lit 0)) 2649,   -- 2636
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2637
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2638
      .br (.ne (.var "sn") (.var "ov")) 2643,   -- 2639
      .assign "ov" (.var "sn"),   -- 2640
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2641
      .jmp 2639,   -- 2642
      .br (.eq (.var "ov") (.lit 1)) 2646,   -- 2643
      .prim "vnode_release(cur)",   -- 2644
      .jmp 2646,   -- 2645
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2646
      .assign "cur" (.var "root"),   -- 2647
      .jmp 2649,   -- 2648
      .br .tt 2786,   -- 2649
      .choose "wk" (.lit 5),   -- 2650
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2656,   -- 2651
      .assign "w" (.var "cur"),   -- 2652
      .assign "r" (.lit 0),   -- 2653
      .jmp 2786,   -- 2654
      .jmp 2656,   -- 2655
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2669,   -- 2656
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2657
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2658
      .br (.ne (.var "sn") (.var "ov")) 2663,   -- 2659
      .assign "ov" (.var "sn"),   -- 2660
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2661
      .jmp 2659,   -- 2662
      .br (.eq (.var "ov") (.lit 1)) 2666,   -- 2663
      .prim "vnode_release(cur)",   -- 2664
      .jmp 2666,   -- 2665
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2666
      .jmp 2786,   -- 2667
      .jmp 2669,   -- 2668
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2682,   -- 2669
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2670
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2671
      .br (.ne (.var "sn") (.var "ov")) 2676,   -- 2672
      .assign "ov" (.var "sn"),   -- 2673
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2674
      .jmp 2672,   -- 2675
      .br (.eq (.var "ov") (.lit 1)) 2679,   -- 2676
      .prim "vnode_release(cur)",   -- 2677
      .jmp 2679,   -- 2678
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2679
      .jmp 2786,   -- 2680
      .jmp 2682,   -- 2681
      .assign "dir" (.var "cur"),   -- 2682
      .choose "sk" (.lit 4),   -- 2683
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2697,   -- 2684
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2685
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2686
      .br (.ne (.var "sn") (.var "ov")) 2691,   -- 2687
      .assign "ov" (.var "sn"),   -- 2688
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2689
      .jmp 2687,   -- 2690
      .br (.eq (.var "ov") (.lit 1)) 2694,   -- 2691
      .prim "vnode_release(dir)",   -- 2692
      .jmp 2694,   -- 2693
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2694
      .jmp 2764,   -- 2695
      .jmp 2697,   -- 2696
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2702,   -- 2697
      .assign "w" (.var "dir"),   -- 2698
      .assign "r" (.lit 0),   -- 2699
      .jmp 2764,   -- 2700
      .jmp 2702,   -- 2701
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2726,   -- 2702
      .choose "m" (.lit 3),   -- 2703
      .br (.ne (.var "m") (.sym "NULL" 0)) 2725,   -- 2704
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2705
      .br (.ne (.var "x") (.sym "NULL" 0)) 2709,   -- 2706
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2707
      .jmp 2709,   -- 2708
      .assign "c" (.var "x"),   -- 2709
      .br (.ne (.var "c") (.sym "NULL" 0)) 2723,   -- 2710
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2711
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2712
      .br (.ne (.var "sn") (.var "ov")) 2717,   -- 2713
      .assign "ov" (.var "sn"),   -- 2714
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2715
      .jmp 2713,   -- 2716
      .br (.eq (.var "ov") (.lit 1)) 2720,   -- 2717
      .prim "vnode_release(dir)",   -- 2718
      .jmp 2720,   -- 2719
      .assign "dir" (.var "c"),   -- 2720
      .choose "m" (.lit 3),   -- 2721
      .jmp 2724,   -- 2722
      .assign "m" (.sym "NULL" 0),   -- 2723
      .jmp 2704,   -- 2724
      .jmp 2726,   -- 2725
      .choose "w" (.lit 4),   -- 2726
      .br (.ne (.var "w") (.lit 0)) 2731,   -- 2727
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2728
      .assign "r" (.lit 0),   -- 2729
      .jmp 2732,   -- 2730
      .assign "r" (.lit 1),   -- 2731
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2732
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2733
      .br (.ne (.var "sn") (.var "ov")) 2738,   -- 2734
      .assign "ov" (.var "sn"),   -- 2735
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2736
      .jmp 2734,   -- 2737
      .br (.eq (.var "ov") (.lit 1)) 2741,   -- 2738
      .prim "vnode_release(dir)",   -- 2739
      .jmp 2741,   -- 2740
      .br (.ne (.var "r") (.lit 0)) 2744,   -- 2741
      .jmp 2764,   -- 2742
      .jmp 2744,   -- 2743
      .choose "m" (.lit 3),   -- 2744
      .br (.ne (.var "m") (.sym "NULL" 0)) 2764,   -- 2745
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2746
      .br (.ne (.var "x") (.sym "NULL" 0)) 2750,   -- 2747
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2748
      .jmp 2750,   -- 2749
      .assign "c" (.var "x"),   -- 2750
      .br (.ne (.var "c") (.sym "NULL" 0)) 2763,   -- 2751
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2752
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2753
      .br (.ne (.var "sn") (.var "ov")) 2758,   -- 2754
      .assign "ov" (.var "sn"),   -- 2755
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2756
      .jmp 2754,   -- 2757
      .br (.eq (.var "ov") (.lit 1)) 2761,   -- 2758
      .prim "vnode_release(w)",   -- 2759
      .jmp 2761,   -- 2760
      .assign "w" (.var "c"),   -- 2761
      .jmp 2763,   -- 2762
      .jmp 2764,   -- 2763
      .br (.ne (.var "r") (.lit 0)) 2767,   -- 2764
      .jmp 2786,   -- 2765
      .jmp 2767,   -- 2766
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 2784,   -- 2767
      .choose "nd" (.lit 2),   -- 2768
      .br (.ne (.var "nd") (.lit 0)) 2782,   -- 2769
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2770
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2771
      .br (.ne (.var "sn") (.var "ov")) 2776,   -- 2772
      .assign "ov" (.var "sn"),   -- 2773
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2774
      .jmp 2772,   -- 2775
      .br (.eq (.var "ov") (.lit 1)) 2779,   -- 2776
      .prim "vnode_release(w)",   -- 2777
      .jmp 2779,   -- 2778
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2779
      .jmp 2786,   -- 2780
      .jmp 2783,   -- 2781
      .jmp 2786,   -- 2782
      .jmp 2784,   -- 2783
      .assign "cur" (.var "w"),   -- 2784
      .jmp 2649,   -- 2785
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2786
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2787
      .br (.ne (.var "sn") (.var "ov")) 2792,   -- 2788
      .assign "ov" (.var "sn"),   -- 2789
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2790
      .jmp 2788,   -- 2791
      .br (.eq (.var "ov") (.lit 1)) 2795,   -- 2792
      .prim "vnode_release(root)",   -- 2793
      .jmp 2795,   -- 2794
      .jmp 2797,   -- 2795
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2796
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2797
      .assign "t_" (.lit 0),   -- 2798
      .br (.eq (.var "r") (.lit 0)) 2802,   -- 2799
      .assign "hv" (.var "w"),   -- 2800
      .jmp 2802,   -- 2801
      .assign "h_" (.lit 0),   -- 2802
      .assign "h_" (.lit 0),   -- 2803
      .assign "h_" (.lit 0),   -- 2804
      .assign "cv" (.var "hv"),   -- 2805
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 2888,   -- 2806
      .choose "cok" (.lit 2),   -- 2807
      .br (.eq (.var "cok") (.lit 0)) 2828,   -- 2808
      .assign "op" (.lit 3),   -- 2809
      .br (.ne (.var "hv") (.lit 0)) 2823,   -- 2810
      .assign "v" (.var "hv"),   -- 2811
      .assign "hv" (.lit 0),   -- 2812
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2813
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2814
      .br (.ne (.var "sn") (.var "ov")) 2819,   -- 2815
      .assign "ov" (.var "sn"),   -- 2816
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2817
      .jmp 2815,   -- 2818
      .br (.eq (.var "ov") (.lit 1)) 2822,   -- 2819
      .prim "vnode_release(v)",   -- 2820
      .jmp 2822,   -- 2821
      .jmp 2823,   -- 2822
      .assign "h_" (.lit 0),   -- 2823
      .assign "h_" (.lit 0),   -- 2824
      .assign "h_" (.lit 0),   -- 2825
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2826
      .jmp 2887,   -- 2827
      .assign "op" (.lit 1),   -- 2828
      .br (.ne (.var "hv") (.lit 0)) 2834,   -- 2829
      .assign "v" (.var "hv"),   -- 2830
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 2831
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 2832
      .jmp 2834,   -- 2833
      .assign "h_" (.lit 0),   -- 2834
      .assign "h_" (.lit 0),   -- 2835
      .assign "h_" (.lit 0),   -- 2836
      .assign "op" (.lit 3),   -- 2837
      .br (.ne (.var "hv") (.lit 0)) 2851,   -- 2838
      .assign "v" (.var "hv"),   -- 2839
      .assign "hv" (.lit 0),   -- 2840
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2841
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2842
      .br (.ne (.var "sn") (.var "ov")) 2847,   -- 2843
      .assign "ov" (.var "sn"),   -- 2844
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2845
      .jmp 2843,   -- 2846
      .br (.eq (.var "ov") (.lit 1)) 2850,   -- 2847
      .prim "vnode_release(v)",   -- 2848
      .jmp 2850,   -- 2849
      .jmp 2851,   -- 2850
      .assign "h_" (.lit 0),   -- 2851
      .assign "h_" (.lit 0),   -- 2852
      .assign "h_" (.lit 0),   -- 2853
      .assign "op" (.lit 2),   -- 2854
      .br (.eq (.var "hv") (.lit 0)) 2866,   -- 2855
      .choose "mv" (.lit 3),   -- 2856
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 2857
      .load "e" (Ref.at "ext" (.var "mv")),   -- 2858
      .br (.ne (.var "e") (.lit 0)) 2865,   -- 2859
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2860
      .br (.eq (.var "ok") (.var "e")) 2864,   -- 2861
      .assign "hv" (.var "mv"),   -- 2862
      .jmp 2864,   -- 2863
      .jmp 2865,   -- 2864
      .jmp 2866,   -- 2865
      .assign "h_" (.lit 0),   -- 2866
      .assign "h_" (.lit 0),   -- 2867
      .assign "h_" (.lit 0),   -- 2868
      .assign "op" (.lit 3),   -- 2869
      .br (.ne (.var "hv") (.lit 0)) 2883,   -- 2870
      .assign "v" (.var "hv"),   -- 2871
      .assign "hv" (.lit 0),   -- 2872
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2873
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2874
      .br (.ne (.var "sn") (.var "ov")) 2879,   -- 2875
      .assign "ov" (.var "sn"),   -- 2876
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2877
      .jmp 2875,   -- 2878
      .br (.eq (.var "ov") (.lit 1)) 2882,   -- 2879
      .prim "vnode_release(v)",   -- 2880
      .jmp 2882,   -- 2881
      .jmp 2883,   -- 2882
      .assign "h_" (.lit 0),   -- 2883
      .assign "h_" (.lit 0),   -- 2884
      .assign "h_" (.lit 0),   -- 2885
      .assign "cr" (.lit 0),   -- 2886
      .jmp 2888,   -- 2887
      .jmp 4161,   -- 2888
      .br (.eq (.var "kind") (.lit 4)) 3943,   -- 2889
      .prim "(void)mode",   -- 2890
      .choose "t" (.lit 2),   -- 2891
      .br (.eq (.var "t") (.sym "NULL" 0)) 2895,   -- 2892
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 2893
      .jmp 3942,   -- 2894
      .choose "ce" (.lit 2),   -- 2895
      .br (.ne (.var "ce") (.lit 0)) 3181,   -- 2896
      .choose "a" (.lit 2),   -- 2897
      .br (.eq (.var "a") (.lit 0)) 2901,   -- 2898
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2899
      .jmp 3180,   -- 2900
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 3103,   -- 2901
      .assign "op" (.lit 13),   -- 2902
      .assign "ls" (.var "hv"),   -- 2903
      .assign "lk" (.lit 0),   -- 2904
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2920,   -- 2905
      .choose "root" (.lit 4),   -- 2906
      .br (.ne (.var "root") (.lit 0)) 2910,   -- 2907
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2908
      .jmp 2910,   -- 2909
      .br (.ne (.var "root") (.sym "NULL" 0)) 2919,   -- 2910
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2915,   -- 2911
      .assign "start" (.var "ls"),   -- 2912
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2913
      .jmp 2918,   -- 2914
      .choose "start" (.lit 3),   -- 2915
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2916
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2917
      .jmp 2919,   -- 2918
      .jmp 2930,   -- 2919
      .choose "m" (.lit 3),   -- 2920
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2921
      .br (.ne (.var "x") (.sym "NULL" 0)) 2925,   -- 2922
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2923
      .jmp 2925,   -- 2924
      .assign "root" (.var "x"),   -- 2925
      .br (.ne (.var "root") (.sym "NULL" 0)) 2930,   -- 2926
      .assign "start" (.var "root"),   -- 2927
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2928
      .jmp 2930,   -- 2929
      .br (.ne (.var "root") (.sym "NULL" 0)) 3093,   -- 2930
      .assign "cur" (.var "start"),   -- 2931
      .choose "wk" (.lit 2),   -- 2932
      .br (.ne (.var "wk") (.lit 0)) 2946,   -- 2933
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2934
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2935
      .br (.ne (.var "sn") (.var "ov")) 2940,   -- 2936
      .assign "ov" (.var "sn"),   -- 2937
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2938
      .jmp 2936,   -- 2939
      .br (.eq (.var "ov") (.lit 1)) 2943,   -- 2940
      .prim "vnode_release(cur)",   -- 2941
      .jmp 2943,   -- 2942
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2943
      .assign "cur" (.var "root"),   -- 2944
      .jmp 2946,   -- 2945
      .br .tt 3083,   -- 2946
      .choose "wk" (.lit 5),   -- 2947
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2953,   -- 2948
      .assign "w" (.var "cur"),   -- 2949
      .assign "r" (.lit 0),   -- 2950
      .jmp 3083,   -- 2951
      .jmp 2953,   -- 2952
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2966,   -- 2953
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2954
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2955
      .br (.ne (.var "sn") (.var "ov")) 2960,   -- 2956
      .assign "ov" (.var "sn"),   -- 2957
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2958
      .jmp 2956,   -- 2959
      .br (.eq (.var "ov") (.lit 1)) 2963,   -- 2960
      .prim "vnode_release(cur)",   -- 2961
      .jmp 2963,   -- 2962
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2963
      .jmp 3083,   -- 2964
      .jmp 2966,   -- 2965
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2979,   -- 2966
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2967
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2968
      .br (.ne (.var "sn") (.var "ov")) 2973,   -- 2969
      .assign "ov" (.var "sn"),   -- 2970
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2971
      .jmp 2969,   -- 2972
      .br (.eq (.var "ov") (.lit 1)) 2976,   -- 2973
      .prim "vnode_release(cur)",   -- 2974
      .jmp 2976,   -- 2975
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2976
      .jmp 3083,   -- 2977
      .jmp 2979,   -- 2978
      .assign "dir" (.var "cur"),   -- 2979
      .choose "sk" (.lit 4),   -- 2980
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2994,   -- 2981
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2982
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2983
      .br (.ne (.var "sn") (.var "ov")) 2988,   -- 2984
      .assign "ov" (.var "sn"),   -- 2985
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2986
      .jmp 2984,   -- 2987
      .br (.eq (.var "ov") (.lit 1)) 2991,   -- 2988
      .prim "vnode_release(dir)",   -- 2989
      .jmp 2991,   -- 2990
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2991
      .jmp 3061,   -- 2992
      .jmp 2994,   -- 2993
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2999,   -- 2994
      .assign "w" (.var "dir"),   -- 2995
      .assign "r" (.lit 0),   -- 2996
      .jmp 3061,   -- 2997
      .jmp 2999,   -- 2998
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3023,   -- 2999
      .choose "m" (.lit 3),   -- 3000
      .br (.ne (.var "m") (.sym "NULL" 0)) 3022,   -- 3001
      .load "x" (Ref.at "mcov" (.var "m")),   -- 3002
      .br (.ne (.var "x") (.sym "NULL" 0)) 3006,   -- 3003
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3004
      .jmp 3006,   -- 3005
      .assign "c" (.var "x"),   -- 3006
      .br (.ne (.var "c") (.sym "NULL" 0)) 3020,   -- 3007
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3008
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3009
      .br (.ne (.var "sn") (.var "ov")) 3014,   -- 3010
      .assign "ov" (.var "sn"),   -- 3011
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3012
      .jmp 3010,   -- 3013
      .br (.eq (.var "ov") (.lit 1)) 3017,   -- 3014
      .prim "vnode_release(dir)",   -- 3015
      .jmp 3017,   -- 3016
      .assign "dir" (.var "c"),   -- 3017
      .choose "m" (.lit 3),   -- 3018
      .jmp 3021,   -- 3019
      .assign "m" (.sym "NULL" 0),   -- 3020
      .jmp 3001,   -- 3021
      .jmp 3023,   -- 3022
      .choose "w" (.lit 4),   -- 3023
      .br (.ne (.var "w") (.lit 0)) 3028,   -- 3024
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3025
      .assign "r" (.lit 0),   -- 3026
      .jmp 3029,   -- 3027
      .assign "r" (.lit 1),   -- 3028
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3029
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3030
      .br (.ne (.var "sn") (.var "ov")) 3035,   -- 3031
      .assign "ov" (.var "sn"),   -- 3032
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3033
      .jmp 3031,   -- 3034
      .br (.eq (.var "ov") (.lit 1)) 3038,   -- 3035
      .prim "vnode_release(dir)",   -- 3036
      .jmp 3038,   -- 3037
      .br (.ne (.var "r") (.lit 0)) 3041,   -- 3038
      .jmp 3061,   -- 3039
      .jmp 3041,   -- 3040
      .choose "m" (.lit 3),   -- 3041
      .br (.ne (.var "m") (.sym "NULL" 0)) 3061,   -- 3042
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3043
      .br (.ne (.var "x") (.sym "NULL" 0)) 3047,   -- 3044
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3045
      .jmp 3047,   -- 3046
      .assign "c" (.var "x"),   -- 3047
      .br (.ne (.var "c") (.sym "NULL" 0)) 3060,   -- 3048
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3049
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3050
      .br (.ne (.var "sn") (.var "ov")) 3055,   -- 3051
      .assign "ov" (.var "sn"),   -- 3052
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3053
      .jmp 3051,   -- 3054
      .br (.eq (.var "ov") (.lit 1)) 3058,   -- 3055
      .prim "vnode_release(w)",   -- 3056
      .jmp 3058,   -- 3057
      .assign "w" (.var "c"),   -- 3058
      .jmp 3060,   -- 3059
      .jmp 3061,   -- 3060
      .br (.ne (.var "r") (.lit 0)) 3064,   -- 3061
      .jmp 3083,   -- 3062
      .jmp 3064,   -- 3063
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 3081,   -- 3064
      .choose "nd" (.lit 2),   -- 3065
      .br (.ne (.var "nd") (.lit 0)) 3079,   -- 3066
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3067
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3068
      .br (.ne (.var "sn") (.var "ov")) 3073,   -- 3069
      .assign "ov" (.var "sn"),   -- 3070
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3071
      .jmp 3069,   -- 3072
      .br (.eq (.var "ov") (.lit 1)) 3076,   -- 3073
      .prim "vnode_release(w)",   -- 3074
      .jmp 3076,   -- 3075
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3076
      .jmp 3083,   -- 3077
      .jmp 3080,   -- 3078
      .jmp 3083,   -- 3079
      .jmp 3081,   -- 3080
      .assign "cur" (.var "w"),   -- 3081
      .jmp 2946,   -- 3082
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3083
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3084
      .br (.ne (.var "sn") (.var "ov")) 3089,   -- 3085
      .assign "ov" (.var "sn"),   -- 3086
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3087
      .jmp 3085,   -- 3088
      .br (.eq (.var "ov") (.lit 1)) 3092,   -- 3089
      .prim "vnode_release(root)",   -- 3090
      .jmp 3092,   -- 3091
      .jmp 3094,   -- 3092
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3093
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3094
      .assign "t_" (.lit 0),   -- 3095
      .br (.eq (.var "r") (.lit 0)) 3099,   -- 3096
      .assign "hv" (.var "w"),   -- 3097
      .jmp 3099,   -- 3098
      .assign "h_" (.lit 0),   -- 3099
      .assign "h_" (.lit 0),   -- 3100
      .assign "h_" (.lit 0),   -- 3101
      .jmp 3180,   -- 3102
      .assign "op" (.lit 7),   -- 3103
      .br (.eq (.var "hf") (.lit 0)) 3115,   -- 3104
      .choose "mf" (.lit 3),   -- 3105
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 3106
      .load "e" (Ref.at "fext" (.var "mf")),   -- 3107
      .br (.ne (.var "e") (.lit 0)) 3114,   -- 3108
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3109
      .br (.eq (.var "ok") (.var "e")) 3113,   -- 3110
      .assign "hf" (.var "mf"),   -- 3111
      .jmp 3113,   -- 3112
      .jmp 3114,   -- 3113
      .jmp 3115,   -- 3114
      .assign "h_" (.lit 0),   -- 3115
      .assign "h_" (.lit 0),   -- 3116
      .assign "h_" (.lit 0),   -- 3117
      .assign "op" (.lit 6),   -- 3118
      .br (.ne (.var "hf") (.lit 0)) 3124,   -- 3119
      .assign "f" (.var "hf"),   -- 3120
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 3121
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 3122
      .jmp 3124,   -- 3123
      .assign "h_" (.lit 0),   -- 3124
      .assign "h_" (.lit 0),   -- 3125
      .assign "h_" (.lit 0),   -- 3126
      .assign "cf" (.var "hf"),   -- 3127
      .br (.eq (.var "cf") (.sym "NULL" 0)) 3131,   -- 3128
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3129
      .jmp 3180,   -- 3130
      .assign "op" (.lit 9),   -- 3131
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 3140,   -- 3132
      .assign "f" (.var "hf"),   -- 3133
      .load "x" (Ref.at "fv" (.var "f")),   -- 3134
      .br (.ne (.var "x") (.sym "NULL" 0)) 3138,   -- 3135
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3136
      .jmp 3138,   -- 3137
      .assign "hv" (.var "x"),   -- 3138
      .jmp 3140,   -- 3139
      .assign "h_" (.lit 0),   -- 3140
      .assign "h_" (.lit 0),   -- 3141
      .assign "h_" (.lit 0),   -- 3142
      .assign "cv" (.var "hv"),   -- 3143
      .br (.eq (.var "cv") (.sym "NULL" 0)) 3147,   -- 3144
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3145
      .jmp 3149,   -- 3146
      .assign "cr" (.lit 0),   -- 3147
      .assign "g_" (.lit 0),   -- 3148
      .assign "op" (.lit 8),   -- 3149
      .br (.ne (.var "hf") (.lit 0)) 3177,   -- 3150
      .assign "f" (.var "hf"),   -- 3151
      .assign "hf" (.lit 0),   -- 3152
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3153
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3154
      .br (.ne (.var "sn") (.var "ov")) 3159,   -- 3155
      .assign "ov" (.var "sn"),   -- 3156
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3157
      .jmp 3155,   -- 3158
      .br (.ne (.var "ov") (.lit 1)) 3162,   -- 3159
      .jmp 3176,   -- 3160
      .jmp 3162,   -- 3161
      .prim "file_release(f)",   -- 3162
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3163
      .br (.ne (.var "x") (.sym "NULL" 0)) 3175,   -- 3164
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3165
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3166
      .br (.ne (.var "sn") (.var "ov")) 3171,   -- 3167
      .assign "ov" (.var "sn"),   -- 3168
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3169
      .jmp 3167,   -- 3170
      .br (.eq (.var "ov") (.lit 1)) 3174,   -- 3171
      .prim "vnode_release(x)",   -- 3172
      .jmp 3174,   -- 3173
      .jmp 3175,   -- 3174
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3175
      .jmp 3177,   -- 3176
      .assign "h_" (.lit 0),   -- 3177
      .assign "h_" (.lit 0),   -- 3178
      .assign "h_" (.lit 0),   -- 3179
      .jmp 3700,   -- 3180
      .choose "b" (.lit 2),   -- 3181
      .br (.ne (.var "b") (.lit 0)) 3384,   -- 3182
      .assign "op" (.lit 13),   -- 3183
      .assign "ls" (.var "hv"),   -- 3184
      .assign "lk" (.lit 0),   -- 3185
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3201,   -- 3186
      .choose "root" (.lit 4),   -- 3187
      .br (.ne (.var "root") (.lit 0)) 3191,   -- 3188
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3189
      .jmp 3191,   -- 3190
      .br (.ne (.var "root") (.sym "NULL" 0)) 3200,   -- 3191
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3196,   -- 3192
      .assign "start" (.var "ls"),   -- 3193
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3194
      .jmp 3199,   -- 3195
      .choose "start" (.lit 3),   -- 3196
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3197
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3198
      .jmp 3200,   -- 3199
      .jmp 3211,   -- 3200
      .choose "m" (.lit 3),   -- 3201
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3202
      .br (.ne (.var "x") (.sym "NULL" 0)) 3206,   -- 3203
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3204
      .jmp 3206,   -- 3205
      .assign "root" (.var "x"),   -- 3206
      .br (.ne (.var "root") (.sym "NULL" 0)) 3211,   -- 3207
      .assign "start" (.var "root"),   -- 3208
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3209
      .jmp 3211,   -- 3210
      .br (.ne (.var "root") (.sym "NULL" 0)) 3374,   -- 3211
      .assign "cur" (.var "start"),   -- 3212
      .choose "wk" (.lit 2),   -- 3213
      .br (.ne (.var "wk") (.lit 0)) 3227,   -- 3214
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3215
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3216
      .br (.ne (.var "sn") (.var "ov")) 3221,   -- 3217
      .assign "ov" (.var "sn"),   -- 3218
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3219
      .jmp 3217,   -- 3220
      .br (.eq (.var "ov") (.lit 1)) 3224,   -- 3221
      .prim "vnode_release(cur)",   -- 3222
      .jmp 3224,   -- 3223
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3224
      .assign "cur" (.var "root"),   -- 3225
      .jmp 3227,   -- 3226
      .br .tt 3364,   -- 3227
      .choose "wk" (.lit 5),   -- 3228
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3234,   -- 3229
      .assign "w" (.var "cur"),   -- 3230
      .assign "r" (.lit 0),   -- 3231
      .jmp 3364,   -- 3232
      .jmp 3234,   -- 3233
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 3247,   -- 3234
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3235
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3236
      .br (.ne (.var "sn") (.var "ov")) 3241,   -- 3237
      .assign "ov" (.var "sn"),   -- 3238
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3239
      .jmp 3237,   -- 3240
      .br (.eq (.var "ov") (.lit 1)) 3244,   -- 3241
      .prim "vnode_release(cur)",   -- 3242
      .jmp 3244,   -- 3243
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3244
      .jmp 3364,   -- 3245
      .jmp 3247,   -- 3246
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3260,   -- 3247
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3248
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3249
      .br (.ne (.var "sn") (.var "ov")) 3254,   -- 3250
      .assign "ov" (.var "sn"),   -- 3251
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3252
      .jmp 3250,   -- 3253
      .br (.eq (.var "ov") (.lit 1)) 3257,   -- 3254
      .prim "vnode_release(cur)",   -- 3255
      .jmp 3257,   -- 3256
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3257
      .jmp 3364,   -- 3258
      .jmp 3260,   -- 3259
      .assign "dir" (.var "cur"),   -- 3260
      .choose "sk" (.lit 4),   -- 3261
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3275,   -- 3262
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3263
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3264
      .br (.ne (.var "sn") (.var "ov")) 3269,   -- 3265
      .assign "ov" (.var "sn"),   -- 3266
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3267
      .jmp 3265,   -- 3268
      .br (.eq (.var "ov") (.lit 1)) 3272,   -- 3269
      .prim "vnode_release(dir)",   -- 3270
      .jmp 3272,   -- 3271
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3272
      .jmp 3342,   -- 3273
      .jmp 3275,   -- 3274
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3280,   -- 3275
      .assign "w" (.var "dir"),   -- 3276
      .assign "r" (.lit 0),   -- 3277
      .jmp 3342,   -- 3278
      .jmp 3280,   -- 3279
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3304,   -- 3280
      .choose "m" (.lit 3),   -- 3281
      .br (.ne (.var "m") (.sym "NULL" 0)) 3303,   -- 3282
      .load "x" (Ref.at "mcov" (.var "m")),   -- 3283
      .br (.ne (.var "x") (.sym "NULL" 0)) 3287,   -- 3284
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3285
      .jmp 3287,   -- 3286
      .assign "c" (.var "x"),   -- 3287
      .br (.ne (.var "c") (.sym "NULL" 0)) 3301,   -- 3288
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3289
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3290
      .br (.ne (.var "sn") (.var "ov")) 3295,   -- 3291
      .assign "ov" (.var "sn"),   -- 3292
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3293
      .jmp 3291,   -- 3294
      .br (.eq (.var "ov") (.lit 1)) 3298,   -- 3295
      .prim "vnode_release(dir)",   -- 3296
      .jmp 3298,   -- 3297
      .assign "dir" (.var "c"),   -- 3298
      .choose "m" (.lit 3),   -- 3299
      .jmp 3302,   -- 3300
      .assign "m" (.sym "NULL" 0),   -- 3301
      .jmp 3282,   -- 3302
      .jmp 3304,   -- 3303
      .choose "w" (.lit 4),   -- 3304
      .br (.ne (.var "w") (.lit 0)) 3309,   -- 3305
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3306
      .assign "r" (.lit 0),   -- 3307
      .jmp 3310,   -- 3308
      .assign "r" (.lit 1),   -- 3309
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3310
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3311
      .br (.ne (.var "sn") (.var "ov")) 3316,   -- 3312
      .assign "ov" (.var "sn"),   -- 3313
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3314
      .jmp 3312,   -- 3315
      .br (.eq (.var "ov") (.lit 1)) 3319,   -- 3316
      .prim "vnode_release(dir)",   -- 3317
      .jmp 3319,   -- 3318
      .br (.ne (.var "r") (.lit 0)) 3322,   -- 3319
      .jmp 3342,   -- 3320
      .jmp 3322,   -- 3321
      .choose "m" (.lit 3),   -- 3322
      .br (.ne (.var "m") (.sym "NULL" 0)) 3342,   -- 3323
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3324
      .br (.ne (.var "x") (.sym "NULL" 0)) 3328,   -- 3325
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3326
      .jmp 3328,   -- 3327
      .assign "c" (.var "x"),   -- 3328
      .br (.ne (.var "c") (.sym "NULL" 0)) 3341,   -- 3329
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3330
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3331
      .br (.ne (.var "sn") (.var "ov")) 3336,   -- 3332
      .assign "ov" (.var "sn"),   -- 3333
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3334
      .jmp 3332,   -- 3335
      .br (.eq (.var "ov") (.lit 1)) 3339,   -- 3336
      .prim "vnode_release(w)",   -- 3337
      .jmp 3339,   -- 3338
      .assign "w" (.var "c"),   -- 3339
      .jmp 3341,   -- 3340
      .jmp 3342,   -- 3341
      .br (.ne (.var "r") (.lit 0)) 3345,   -- 3342
      .jmp 3364,   -- 3343
      .jmp 3345,   -- 3344
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 3362,   -- 3345
      .choose "nd" (.lit 2),   -- 3346
      .br (.ne (.var "nd") (.lit 0)) 3360,   -- 3347
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3348
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3349
      .br (.ne (.var "sn") (.var "ov")) 3354,   -- 3350
      .assign "ov" (.var "sn"),   -- 3351
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3352
      .jmp 3350,   -- 3353
      .br (.eq (.var "ov") (.lit 1)) 3357,   -- 3354
      .prim "vnode_release(w)",   -- 3355
      .jmp 3357,   -- 3356
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3357
      .jmp 3364,   -- 3358
      .jmp 3361,   -- 3359
      .jmp 3364,   -- 3360
      .jmp 3362,   -- 3361
      .assign "cur" (.var "w"),   -- 3362
      .jmp 3227,   -- 3363
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3364
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3365
      .br (.ne (.var "sn") (.var "ov")) 3370,   -- 3366
      .assign "ov" (.var "sn"),   -- 3367
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3368
      .jmp 3366,   -- 3369
      .br (.eq (.var "ov") (.lit 1)) 3373,   -- 3370
      .prim "vnode_release(root)",   -- 3371
      .jmp 3373,   -- 3372
      .jmp 3375,   -- 3373
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3374
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3375
      .assign "t_" (.lit 0),   -- 3376
      .br (.eq (.var "r") (.lit 0)) 3380,   -- 3377
      .assign "hv" (.var "w"),   -- 3378
      .jmp 3380,   -- 3379
      .assign "h_" (.lit 0),   -- 3380
      .assign "h_" (.lit 0),   -- 3381
      .assign "h_" (.lit 0),   -- 3382
      .jmp 3700,   -- 3383
      .assign "g_" (.lit 0),   -- 3384
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 3388,   -- 3385
      .assign "cr" (.lit 0),   -- 3386
      .jmp 3486,   -- 3387
      .assign "op" (.lit 7),   -- 3388
      .br (.eq (.var "hf") (.lit 0)) 3400,   -- 3389
      .choose "mf" (.lit 3),   -- 3390
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 3391
      .load "e" (Ref.at "fext" (.var "mf")),   -- 3392
      .br (.ne (.var "e") (.lit 0)) 3399,   -- 3393
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3394
      .br (.eq (.var "ok") (.var "e")) 3398,   -- 3395
      .assign "hf" (.var "mf"),   -- 3396
      .jmp 3398,   -- 3397
      .jmp 3399,   -- 3398
      .jmp 3400,   -- 3399
      .assign "h_" (.lit 0),   -- 3400
      .assign "h_" (.lit 0),   -- 3401
      .assign "h_" (.lit 0),   -- 3402
      .assign "op" (.lit 6),   -- 3403
      .br (.ne (.var "hf") (.lit 0)) 3409,   -- 3404
      .assign "f" (.var "hf"),   -- 3405
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 3406
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 3407
      .jmp 3409,   -- 3408
      .assign "h_" (.lit 0),   -- 3409
      .assign "h_" (.lit 0),   -- 3410
      .assign "h_" (.lit 0),   -- 3411
      .assign "cf" (.var "hf"),   -- 3412
      .br (.eq (.var "cf") (.sym "NULL" 0)) 3416,   -- 3413
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3414
      .jmp 3486,   -- 3415
      .assign "cr" (.lit 0),   -- 3416
      .assign "op" (.lit 9),   -- 3417
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 3426,   -- 3418
      .assign "f" (.var "hf"),   -- 3419
      .load "x" (Ref.at "fv" (.var "f")),   -- 3420
      .br (.ne (.var "x") (.sym "NULL" 0)) 3424,   -- 3421
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3422
      .jmp 3424,   -- 3423
      .assign "hv" (.var "x"),   -- 3424
      .jmp 3426,   -- 3425
      .assign "h_" (.lit 0),   -- 3426
      .assign "h_" (.lit 0),   -- 3427
      .assign "h_" (.lit 0),   -- 3428
      .assign "cv" (.var "hv"),   -- 3429
      .br (.eq (.var "cv") (.sym "NULL" 0)) 3433,   -- 3430
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3431
      .jmp 3455,   -- 3432
      .choose "d" (.lit 2),   -- 3433
      .br (.eq (.var "d") (.lit 0)) 3454,   -- 3434
      .assign "op" (.lit 3),   -- 3435
      .br (.ne (.var "hv") (.lit 0)) 3449,   -- 3436
      .assign "v" (.var "hv"),   -- 3437
      .assign "hv" (.lit 0),   -- 3438
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3439
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3440
      .br (.ne (.var "sn") (.var "ov")) 3445,   -- 3441
      .assign "ov" (.var "sn"),   -- 3442
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3443
      .jmp 3441,   -- 3444
      .br (.eq (.var "ov") (.lit 1)) 3448,   -- 3445
      .prim "vnode_release(v)",   -- 3446
      .jmp 3448,   -- 3447
      .jmp 3449,   -- 3448
      .assign "h_" (.lit 0),   -- 3449
      .assign "h_" (.lit 0),   -- 3450
      .assign "h_" (.lit 0),   -- 3451
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3452
      .jmp 3455,   -- 3453
      .assign "g_" (.lit 0),   -- 3454
      .assign "op" (.lit 8),   -- 3455
      .br (.ne (.var "hf") (.lit 0)) 3483,   -- 3456
      .assign "f" (.var "hf"),   -- 3457
      .assign "hf" (.lit 0),   -- 3458
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3459
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3460
      .br (.ne (.var "sn") (.var "ov")) 3465,   -- 3461
      .assign "ov" (.var "sn"),   -- 3462
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3463
      .jmp 3461,   -- 3464
      .br (.ne (.var "ov") (.lit 1)) 3468,   -- 3465
      .jmp 3482,   -- 3466
      .jmp 3468,   -- 3467
      .prim "file_release(f)",   -- 3468
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3469
      .br (.ne (.var "x") (.sym "NULL" 0)) 3481,   -- 3470
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3471
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3472
      .br (.ne (.var "sn") (.var "ov")) 3477,   -- 3473
      .assign "ov" (.var "sn"),   -- 3474
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3475
      .jmp 3473,   -- 3476
      .br (.eq (.var "ov") (.lit 1)) 3480,   -- 3477
      .prim "vnode_release(x)",   -- 3478
      .jmp 3480,   -- 3479
      .jmp 3481,   -- 3480
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3481
      .jmp 3483,   -- 3482
      .assign "h_" (.lit 0),   -- 3483
      .assign "h_" (.lit 0),   -- 3484
      .assign "h_" (.lit 0),   -- 3485
      .br (.eq (.var "cr") (.lit 0)) 3700,   -- 3486
      .assign "op" (.lit 13),   -- 3487
      .assign "ls" (.var "hv"),   -- 3488
      .assign "lk" (.lit 0),   -- 3489
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3505,   -- 3490
      .choose "root" (.lit 4),   -- 3491
      .br (.ne (.var "root") (.lit 0)) 3495,   -- 3492
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3493
      .jmp 3495,   -- 3494
      .br (.ne (.var "root") (.sym "NULL" 0)) 3504,   -- 3495
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3500,   -- 3496
      .assign "start" (.var "ls"),   -- 3497
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3498
      .jmp 3503,   -- 3499
      .choose "start" (.lit 3),   -- 3500
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3501
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3502
      .jmp 3504,   -- 3503
      .jmp 3515,   -- 3504
      .choose "m" (.lit 3),   -- 3505
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3506
      .br (.ne (.var "x") (.sym "NULL" 0)) 3510,   -- 3507
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3508
      .jmp 3510,   -- 3509
      .assign "root" (.var "x"),   -- 3510
      .br (.ne (.var "root") (.sym "NULL" 0)) 3515,   -- 3511
      .assign "start" (.var "root"),   -- 3512
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3513
      .jmp 3515,   -- 3514
      .br (.ne (.var "root") (.sym "NULL" 0)) 3678,   -- 3515
      .assign "cur" (.var "start"),   -- 3516
      .choose "wk" (.lit 2),   -- 3517
      .br (.ne (.var "wk") (.lit 0)) 3531,   -- 3518
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3519
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3520
      .br (.ne (.var "sn") (.var "ov")) 3525,   -- 3521
      .assign "ov" (.var "sn"),   -- 3522
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3523
      .jmp 3521,   -- 3524
      .br (.eq (.var "ov") (.lit 1)) 3528,   -- 3525
      .prim "vnode_release(cur)",   -- 3526
      .jmp 3528,   -- 3527
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3528
      .assign "cur" (.var "root"),   -- 3529
      .jmp 3531,   -- 3530
      .br .tt 3668,   -- 3531
      .choose "wk" (.lit 5),   -- 3532
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3538,   -- 3533
      .assign "w" (.var "cur"),   -- 3534
      .assign "r" (.lit 0),   -- 3535
      .jmp 3668,   -- 3536
      .jmp 3538,   -- 3537
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 3551,   -- 3538
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3539
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3540
      .br (.ne (.var "sn") (.var "ov")) 3545,   -- 3541
      .assign "ov" (.var "sn"),   -- 3542
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3543
      .jmp 3541,   -- 3544
      .br (.eq (.var "ov") (.lit 1)) 3548,   -- 3545
      .prim "vnode_release(cur)",   -- 3546
      .jmp 3548,   -- 3547
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3548
      .jmp 3668,   -- 3549
      .jmp 3551,   -- 3550
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3564,   -- 3551
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3552
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3553
      .br (.ne (.var "sn") (.var "ov")) 3558,   -- 3554
      .assign "ov" (.var "sn"),   -- 3555
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3556
      .jmp 3554,   -- 3557
      .br (.eq (.var "ov") (.lit 1)) 3561,   -- 3558
      .prim "vnode_release(cur)",   -- 3559
      .jmp 3561,   -- 3560
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3561
      .jmp 3668,   -- 3562
      .jmp 3564,   -- 3563
      .assign "dir" (.var "cur"),   -- 3564
      .choose "sk" (.lit 4),   -- 3565
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3579,   -- 3566
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3567
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3568
      .br (.ne (.var "sn") (.var "ov")) 3573,   -- 3569
      .assign "ov" (.var "sn"),   -- 3570
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3571
      .jmp 3569,   -- 3572
      .br (.eq (.var "ov") (.lit 1)) 3576,   -- 3573
      .prim "vnode_release(dir)",   -- 3574
      .jmp 3576,   -- 3575
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3576
      .jmp 3646,   -- 3577
      .jmp 3579,   -- 3578
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3584,   -- 3579
      .assign "w" (.var "dir"),   -- 3580
      .assign "r" (.lit 0),   -- 3581
      .jmp 3646,   -- 3582
      .jmp 3584,   -- 3583
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3608,   -- 3584
      .choose "m" (.lit 3),   -- 3585
      .br (.ne (.var "m") (.sym "NULL" 0)) 3607,   -- 3586
      .load "x" (Ref.at "mcov" (.var "m")),   -- 3587
      .br (.ne (.var "x") (.sym "NULL" 0)) 3591,   -- 3588
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3589
      .jmp 3591,   -- 3590
      .assign "c" (.var "x"),   -- 3591
      .br (.ne (.var "c") (.sym "NULL" 0)) 3605,   -- 3592
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3593
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3594
      .br (.ne (.var "sn") (.var "ov")) 3599,   -- 3595
      .assign "ov" (.var "sn"),   -- 3596
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3597
      .jmp 3595,   -- 3598
      .br (.eq (.var "ov") (.lit 1)) 3602,   -- 3599
      .prim "vnode_release(dir)",   -- 3600
      .jmp 3602,   -- 3601
      .assign "dir" (.var "c"),   -- 3602
      .choose "m" (.lit 3),   -- 3603
      .jmp 3606,   -- 3604
      .assign "m" (.sym "NULL" 0),   -- 3605
      .jmp 3586,   -- 3606
      .jmp 3608,   -- 3607
      .choose "w" (.lit 4),   -- 3608
      .br (.ne (.var "w") (.lit 0)) 3613,   -- 3609
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3610
      .assign "r" (.lit 0),   -- 3611
      .jmp 3614,   -- 3612
      .assign "r" (.lit 1),   -- 3613
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3614
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3615
      .br (.ne (.var "sn") (.var "ov")) 3620,   -- 3616
      .assign "ov" (.var "sn"),   -- 3617
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3618
      .jmp 3616,   -- 3619
      .br (.eq (.var "ov") (.lit 1)) 3623,   -- 3620
      .prim "vnode_release(dir)",   -- 3621
      .jmp 3623,   -- 3622
      .br (.ne (.var "r") (.lit 0)) 3626,   -- 3623
      .jmp 3646,   -- 3624
      .jmp 3626,   -- 3625
      .choose "m" (.lit 3),   -- 3626
      .br (.ne (.var "m") (.sym "NULL" 0)) 3646,   -- 3627
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3628
      .br (.ne (.var "x") (.sym "NULL" 0)) 3632,   -- 3629
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3630
      .jmp 3632,   -- 3631
      .assign "c" (.var "x"),   -- 3632
      .br (.ne (.var "c") (.sym "NULL" 0)) 3645,   -- 3633
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3634
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3635
      .br (.ne (.var "sn") (.var "ov")) 3640,   -- 3636
      .assign "ov" (.var "sn"),   -- 3637
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3638
      .jmp 3636,   -- 3639
      .br (.eq (.var "ov") (.lit 1)) 3643,   -- 3640
      .prim "vnode_release(w)",   -- 3641
      .jmp 3643,   -- 3642
      .assign "w" (.var "c"),   -- 3643
      .jmp 3645,   -- 3644
      .jmp 3646,   -- 3645
      .br (.ne (.var "r") (.lit 0)) 3649,   -- 3646
      .jmp 3668,   -- 3647
      .jmp 3649,   -- 3648
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 3666,   -- 3649
      .choose "nd" (.lit 2),   -- 3650
      .br (.ne (.var "nd") (.lit 0)) 3664,   -- 3651
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3652
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3653
      .br (.ne (.var "sn") (.var "ov")) 3658,   -- 3654
      .assign "ov" (.var "sn"),   -- 3655
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3656
      .jmp 3654,   -- 3657
      .br (.eq (.var "ov") (.lit 1)) 3661,   -- 3658
      .prim "vnode_release(w)",   -- 3659
      .jmp 3661,   -- 3660
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3661
      .jmp 3668,   -- 3662
      .jmp 3665,   -- 3663
      .jmp 3668,   -- 3664
      .jmp 3666,   -- 3665
      .assign "cur" (.var "w"),   -- 3666
      .jmp 3531,   -- 3667
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3668
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3669
      .br (.ne (.var "sn") (.var "ov")) 3674,   -- 3670
      .assign "ov" (.var "sn"),   -- 3671
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3672
      .jmp 3670,   -- 3673
      .br (.eq (.var "ov") (.lit 1)) 3677,   -- 3674
      .prim "vnode_release(root)",   -- 3675
      .jmp 3677,   -- 3676
      .jmp 3679,   -- 3677
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3678
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3679
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3693,   -- 3680
      .assign "v" (.var "hv"),   -- 3681
      .assign "hv" (.lit 0),   -- 3682
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3683
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3684
      .br (.ne (.var "sn") (.var "ov")) 3689,   -- 3685
      .assign "ov" (.var "sn"),   -- 3686
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3687
      .jmp 3685,   -- 3688
      .br (.eq (.var "ov") (.lit 1)) 3692,   -- 3689
      .prim "vnode_release(v)",   -- 3690
      .jmp 3692,   -- 3691
      .jmp 3693,   -- 3692
      .br (.eq (.var "r") (.lit 0)) 3696,   -- 3693
      .assign "hv" (.var "w"),   -- 3694
      .jmp 3696,   -- 3695
      .assign "h_" (.lit 0),   -- 3696
      .assign "h_" (.lit 0),   -- 3697
      .assign "h_" (.lit 0),   -- 3698
      .jmp 3700,   -- 3699
      .assign "cv" (.var "hv"),   -- 3700
      .br (.ne (.var "cv") (.sym "NULL" 0)) 3936,   -- 3701
      .choose "cok" (.lit 2),   -- 3702
      .br (.ne (.var "cok") (.lit 0)) 3723,   -- 3703
      .assign "op" (.lit 3),   -- 3704
      .br (.ne (.var "hv") (.lit 0)) 3718,   -- 3705
      .assign "v" (.var "hv"),   -- 3706
      .assign "hv" (.lit 0),   -- 3707
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3708
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3709
      .br (.ne (.var "sn") (.var "ov")) 3714,   -- 3710
      .assign "ov" (.var "sn"),   -- 3711
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3712
      .jmp 3710,   -- 3713
      .br (.eq (.var "ov") (.lit 1)) 3717,   -- 3714
      .prim "vnode_release(v)",   -- 3715
      .jmp 3717,   -- 3716
      .jmp 3718,   -- 3717
      .assign "h_" (.lit 0),   -- 3718
      .assign "h_" (.lit 0),   -- 3719
      .assign "h_" (.lit 0),   -- 3720
      .assign "cr" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 3721
      .jmp 3935,   -- 3722
      .choose "cok" (.lit 2),   -- 3723
      .br (.ne (.var "cok") (.lit 0)) 3744,   -- 3724
      .assign "op" (.lit 3),   -- 3725
      .br (.ne (.var "hv") (.lit 0)) 3739,   -- 3726
      .assign "v" (.var "hv"),   -- 3727
      .assign "hv" (.lit 0),   -- 3728
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3729
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3730
      .br (.ne (.var "sn") (.var "ov")) 3735,   -- 3731
      .assign "ov" (.var "sn"),   -- 3732
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3733
      .jmp 3731,   -- 3734
      .br (.eq (.var "ov") (.lit 1)) 3738,   -- 3735
      .prim "vnode_release(v)",   -- 3736
      .jmp 3738,   -- 3737
      .jmp 3739,   -- 3738
      .assign "h_" (.lit 0),   -- 3739
      .assign "h_" (.lit 0),   -- 3740
      .assign "h_" (.lit 0),   -- 3741
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3742
      .jmp 3935,   -- 3743
      .choose "cok" (.lit 2),   -- 3744
      .br (.ne (.var "cok") (.lit 0)) 3765,   -- 3745
      .assign "op" (.lit 3),   -- 3746
      .br (.ne (.var "hv") (.lit 0)) 3760,   -- 3747
      .assign "v" (.var "hv"),   -- 3748
      .assign "hv" (.lit 0),   -- 3749
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3750
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3751
      .br (.ne (.var "sn") (.var "ov")) 3756,   -- 3752
      .assign "ov" (.var "sn"),   -- 3753
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3754
      .jmp 3752,   -- 3755
      .br (.eq (.var "ov") (.lit 1)) 3759,   -- 3756
      .prim "vnode_release(v)",   -- 3757
      .jmp 3759,   -- 3758
      .jmp 3760,   -- 3759
      .assign "h_" (.lit 0),   -- 3760
      .assign "h_" (.lit 0),   -- 3761
      .assign "h_" (.lit 0),   -- 3762
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 3763
      .jmp 3935,   -- 3764
      .choose "cok" (.lit 2),   -- 3765
      .br (.ne (.var "cok") (.lit 0)) 3786,   -- 3766
      .assign "op" (.lit 3),   -- 3767
      .br (.ne (.var "hv") (.lit 0)) 3781,   -- 3768
      .assign "v" (.var "hv"),   -- 3769
      .assign "hv" (.lit 0),   -- 3770
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3771
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3772
      .br (.ne (.var "sn") (.var "ov")) 3777,   -- 3773
      .assign "ov" (.var "sn"),   -- 3774
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3775
      .jmp 3773,   -- 3776
      .br (.eq (.var "ov") (.lit 1)) 3780,   -- 3777
      .prim "vnode_release(v)",   -- 3778
      .jmp 3780,   -- 3779
      .jmp 3781,   -- 3780
      .assign "h_" (.lit 0),   -- 3781
      .assign "h_" (.lit 0),   -- 3782
      .assign "h_" (.lit 0),   -- 3783
      .assign "cr" (.sym "ERR(EISDIR)" 18446744073709551595),   -- 3784
      .jmp 3935,   -- 3785
      .assign "cf" (.sym "NULL" 0),   -- 3786
      .assign "op" (.lit 4),   -- 3787
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 3834,   -- 3788
      .assign "v" (.var "hv"),   -- 3789
      .choose "nf" (.lit 4),   -- 3790
      .br (.ne (.var "nf") (.lit 0)) 3798,   -- 3791
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 3792
      .br (.eq (.var "ok") (.lit 0)) 3796,   -- 3793
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 3794
      .jmp 3797,   -- 3795
      .assign "nf" (.lit 0),   -- 3796
      .jmp 3798,   -- 3797
      .br (.eq (.var "nf") (.sym "NULL" 0)) 3801,   -- 3798
      .jmp 3830,   -- 3799
      .jmp 3801,   -- 3800
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 3801
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 3802
      .choose "r" (.lit 2),   -- 3803
      .br (.ne (.var "r") (.lit 0)) 3830,   -- 3804
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 3805
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3806
      .br (.ne (.var "sn") (.var "ov")) 3811,   -- 3807
      .assign "ov" (.var "sn"),   -- 3808
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3809
      .jmp 3807,   -- 3810
      .br (.ne (.var "ov") (.lit 1)) 3814,   -- 3811
      .jmp 3828,   -- 3812
      .jmp 3814,   -- 3813
      .prim "file_release(nf)",   -- 3814
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 3815
      .br (.ne (.var "x") (.sym "NULL" 0)) 3827,   -- 3816
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3817
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3818
      .br (.ne (.var "sn") (.var "ov")) 3823,   -- 3819
      .assign "ov" (.var "sn"),   -- 3820
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3821
      .jmp 3819,   -- 3822
      .br (.eq (.var "ov") (.lit 1)) 3826,   -- 3823
      .prim "vnode_release(x)",   -- 3824
      .jmp 3826,   -- 3825
      .jmp 3827,   -- 3826
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 3827
      .jmp 3830,   -- 3828
      .jmp 3830,   -- 3829
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 3833,   -- 3830
      .assign "hf" (.var "nf"),   -- 3831
      .jmp 3833,   -- 3832
      .jmp 3834,   -- 3833
      .assign "h_" (.lit 0),   -- 3834
      .assign "h_" (.lit 0),   -- 3835
      .assign "h_" (.lit 0),   -- 3836
      .assign "cf" (.var "hf"),   -- 3837
      .assign "cr" (.mul (.sym "ERR(ENFILE)" 18446744073709551593) (.sub (.lit 1) (.var "hf"))),   -- 3838
      .assign "op" (.lit 3),   -- 3839
      .br (.ne (.var "hv") (.lit 0)) 3853,   -- 3840
      .assign "v" (.var "hv"),   -- 3841
      .assign "hv" (.lit 0),   -- 3842
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3843
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3844
      .br (.ne (.var "sn") (.var "ov")) 3849,   -- 3845
      .assign "ov" (.var "sn"),   -- 3846
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3847
      .jmp 3845,   -- 3848
      .br (.eq (.var "ov") (.lit 1)) 3852,   -- 3849
      .prim "vnode_release(v)",   -- 3850
      .jmp 3852,   -- 3851
      .jmp 3853,   -- 3852
      .assign "h_" (.lit 0),   -- 3853
      .assign "h_" (.lit 0),   -- 3854
      .assign "h_" (.lit 0),   -- 3855
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 3935,   -- 3856
      .choose "ci" (.lit 2),   -- 3857
      .br (.eq (.var "ci") (.lit 0)) 3900,   -- 3858
      .assign "op" (.lit 6),   -- 3859
      .br (.ne (.var "hf") (.lit 0)) 3865,   -- 3860
      .assign "f" (.var "hf"),   -- 3861
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 3862
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 3863
      .jmp 3865,   -- 3864
      .assign "h_" (.lit 0),   -- 3865
      .assign "h_" (.lit 0),   -- 3866
      .assign "h_" (.lit 0),   -- 3867
      .assign "op" (.lit 8),   -- 3868
      .br (.ne (.var "hf") (.lit 0)) 3896,   -- 3869
      .assign "f" (.var "hf"),   -- 3870
      .assign "hf" (.lit 0),   -- 3871
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3872
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3873
      .br (.ne (.var "sn") (.var "ov")) 3878,   -- 3874
      .assign "ov" (.var "sn"),   -- 3875
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3876
      .jmp 3874,   -- 3877
      .br (.ne (.var "ov") (.lit 1)) 3881,   -- 3878
      .jmp 3895,   -- 3879
      .jmp 3881,   -- 3880
      .prim "file_release(f)",   -- 3881
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3882
      .br (.ne (.var "x") (.sym "NULL" 0)) 3894,   -- 3883
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3884
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3885
      .br (.ne (.var "sn") (.var "ov")) 3890,   -- 3886
      .assign "ov" (.var "sn"),   -- 3887
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3888
      .jmp 3886,   -- 3889
      .br (.eq (.var "ov") (.lit 1)) 3893,   -- 3890
      .prim "vnode_release(x)",   -- 3891
      .jmp 3893,   -- 3892
      .jmp 3894,   -- 3893
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3894
      .jmp 3896,   -- 3895
      .assign "h_" (.lit 0),   -- 3896
      .assign "h_" (.lit 0),   -- 3897
      .assign "h_" (.lit 0),   -- 3898
      .jmp 3900,   -- 3899
      .assign "cr" (.mul (.var "ci") (.sym "ERR(EMFILE)" 18446744073709551592)),   -- 3900
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 3934,   -- 3901
      .assign "op" (.lit 8),   -- 3902
      .br (.ne (.var "hf") (.lit 0)) 3930,   -- 3903
      .assign "f" (.var "hf"),   -- 3904
      .assign "hf" (.lit 0),   -- 3905
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3906
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3907
      .br (.ne (.var "sn") (.var "ov")) 3912,   -- 3908
      .assign "ov" (.var "sn"),   -- 3909
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3910
      .jmp 3908,   -- 3911
      .br (.ne (.var "ov") (.lit 1)) 3915,   -- 3912
      .jmp 3929,   -- 3913
      .jmp 3915,   -- 3914
      .prim "file_release(f)",   -- 3915
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3916
      .br (.ne (.var "x") (.sym "NULL" 0)) 3928,   -- 3917
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3918
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3919
      .br (.ne (.var "sn") (.var "ov")) 3924,   -- 3920
      .assign "ov" (.var "sn"),   -- 3921
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3922
      .jmp 3920,   -- 3923
      .br (.eq (.var "ov") (.lit 1)) 3927,   -- 3924
      .prim "vnode_release(x)",   -- 3925
      .jmp 3927,   -- 3926
      .jmp 3928,   -- 3927
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3928
      .jmp 3930,   -- 3929
      .assign "h_" (.lit 0),   -- 3930
      .assign "h_" (.lit 0),   -- 3931
      .assign "h_" (.lit 0),   -- 3932
      .jmp 3934,   -- 3933
      .jmp 3935,   -- 3934
      .jmp 3942,   -- 3935
      .br (.eq (.var "cr") (.sym "ERR(ENOENT)" 18446744073709551614)) 3942,   -- 3936
      .choose "cok" (.lit 2),   -- 3937
      .br (.ne (.var "cok") (.lit 0)) 3941,   -- 3938
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 3939
      .jmp 3941,   -- 3940
      .jmp 3942,   -- 3941
      .jmp 4161,   -- 3942
      .store (Ref.scalar "len") (.lit 0),   -- 3943
      .choose "fs" (.lit 2),   -- 3944
      .br (.eq (.var "fs") (.sym "NULL" 0)) 3948,   -- 3945
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 3946
      .jmp 4161,   -- 3947
      .assign "lim" (.sym "SCRATCH_LEN" 512),   -- 3948
      .br (.lt (.var "lim") (.var "n")) 3952,   -- 3949
      .assign "k" (.var "lim"),   -- 3950
      .jmp 3953,   -- 3951
      .assign "k" (.var "n"),   -- 3952
      .assign "n" (.var "k"),   -- 3953
      .assign "op" (.lit 2),   -- 3954
      .br (.eq (.var "hv") (.lit 0)) 3966,   -- 3955
      .choose "mv" (.lit 3),   -- 3956
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 3957
      .load "e" (Ref.at "ext" (.var "mv")),   -- 3958
      .br (.ne (.var "e") (.lit 0)) 3965,   -- 3959
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3960
      .br (.eq (.var "ok") (.var "e")) 3964,   -- 3961
      .assign "hv" (.var "mv"),   -- 3962
      .jmp 3964,   -- 3963
      .jmp 3965,   -- 3964
      .jmp 3966,   -- 3965
      .assign "h_" (.lit 0),   -- 3966
      .assign "h_" (.lit 0),   -- 3967
      .assign "h_" (.lit 0),   -- 3968
      .assign "op" (.lit 1),   -- 3969
      .br (.ne (.var "hv") (.lit 0)) 3975,   -- 3970
      .assign "v" (.var "hv"),   -- 3971
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 3972
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 3973
      .jmp 3975,   -- 3974
      .assign "h_" (.lit 0),   -- 3975
      .assign "h_" (.lit 0),   -- 3976
      .assign "h_" (.lit 0),   -- 3977
      .assign "cwd" (.var "hv"),   -- 3978
      .assign "op" (.lit 14),   -- 3979
      .br (.ne (.var "hv") (.lit 0)) 4136,   -- 3980
      .assign "v" (.var "hv"),   -- 3981
      .choose "root" (.lit 4),   -- 3982
      .br (.ne (.var "root") (.lit 0)) 3986,   -- 3983
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3984
      .jmp 3986,   -- 3985
      .br (.ne (.var "root") (.sym "NULL" 0)) 4134,   -- 3986
      .assign "cur" (.var "v"),   -- 3987
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 3988
      .assign "r" (.lit 0),   -- 3989
      .br (.ne (.var "cur") (.var "root")) 4115,   -- 3990
      .assign "dir" (.var "cur"),   -- 3991
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 3992
      .choose "sk" (.lit 4),   -- 3993
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4007,   -- 3994
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3995
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3996
      .br (.ne (.var "sn") (.var "ov")) 4001,   -- 3997
      .assign "ov" (.var "sn"),   -- 3998
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3999
      .jmp 3997,   -- 4000
      .br (.eq (.var "ov") (.lit 1)) 4004,   -- 4001
      .prim "vnode_release(dir)",   -- 4002
      .jmp 4004,   -- 4003
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4004
      .jmp 4074,   -- 4005
      .jmp 4007,   -- 4006
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4012,   -- 4007
      .assign "w" (.var "dir"),   -- 4008
      .assign "r" (.lit 0),   -- 4009
      .jmp 4074,   -- 4010
      .jmp 4012,   -- 4011
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4036,   -- 4012
      .choose "m" (.lit 3),   -- 4013
      .br (.ne (.var "m") (.sym "NULL" 0)) 4035,   -- 4014
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4015
      .br (.ne (.var "x") (.sym "NULL" 0)) 4019,   -- 4016
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4017
      .jmp 4019,   -- 4018
      .assign "c" (.var "x"),   -- 4019
      .br (.ne (.var "c") (.sym "NULL" 0)) 4033,   -- 4020
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4021
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4022
      .br (.ne (.var "sn") (.var "ov")) 4027,   -- 4023
      .assign "ov" (.var "sn"),   -- 4024
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4025
      .jmp 4023,   -- 4026
      .br (.eq (.var "ov") (.lit 1)) 4030,   -- 4027
      .prim "vnode_release(dir)",   -- 4028
      .jmp 4030,   -- 4029
      .assign "dir" (.var "c"),   -- 4030
      .choose "m" (.lit 3),   -- 4031
      .jmp 4034,   -- 4032
      .assign "m" (.sym "NULL" 0),   -- 4033
      .jmp 4014,   -- 4034
      .jmp 4036,   -- 4035
      .choose "w" (.lit 4),   -- 4036
      .br (.ne (.var "w") (.lit 0)) 4041,   -- 4037
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4038
      .assign "r" (.lit 0),   -- 4039
      .jmp 4042,   -- 4040
      .assign "r" (.lit 1),   -- 4041
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4042
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4043
      .br (.ne (.var "sn") (.var "ov")) 4048,   -- 4044
      .assign "ov" (.var "sn"),   -- 4045
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4046
      .jmp 4044,   -- 4047
      .br (.eq (.var "ov") (.lit 1)) 4051,   -- 4048
      .prim "vnode_release(dir)",   -- 4049
      .jmp 4051,   -- 4050
      .br (.ne (.var "r") (.lit 0)) 4054,   -- 4051
      .jmp 4074,   -- 4052
      .jmp 4054,   -- 4053
      .choose "m" (.lit 3),   -- 4054
      .br (.ne (.var "m") (.sym "NULL" 0)) 4074,   -- 4055
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4056
      .br (.ne (.var "x") (.sym "NULL" 0)) 4060,   -- 4057
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4058
      .jmp 4060,   -- 4059
      .assign "c" (.var "x"),   -- 4060
      .br (.ne (.var "c") (.sym "NULL" 0)) 4073,   -- 4061
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4062
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4063
      .br (.ne (.var "sn") (.var "ov")) 4068,   -- 4064
      .assign "ov" (.var "sn"),   -- 4065
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4066
      .jmp 4064,   -- 4067
      .br (.eq (.var "ov") (.lit 1)) 4071,   -- 4068
      .prim "vnode_release(w)",   -- 4069
      .jmp 4071,   -- 4070
      .assign "w" (.var "c"),   -- 4071
      .jmp 4073,   -- 4072
      .jmp 4074,   -- 4073
      .br (.ne (.var "r") (.lit 0)) 4077,   -- 4074
      .jmp 4115,   -- 4075
      .jmp 4077,   -- 4076
      .choose "r" (.lit 2),   -- 4077
      .br (.ne (.var "r") (.lit 0)) 4090,   -- 4078
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4079
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4080
      .br (.ne (.var "sn") (.var "ov")) 4085,   -- 4081
      .assign "ov" (.var "sn"),   -- 4082
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4083
      .jmp 4081,   -- 4084
      .br (.eq (.var "ov") (.lit 1)) 4088,   -- 4085
      .prim "vnode_release(w)",   -- 4086
      .jmp 4088,   -- 4087
      .jmp 4115,   -- 4088
      .jmp 4090,   -- 4089
      .choose "nd" (.lit 2),   -- 4090
      .br (.ne (.var "nd") (.lit 0)) 4104,   -- 4091
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4092
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4093
      .br (.ne (.var "sn") (.var "ov")) 4098,   -- 4094
      .assign "ov" (.var "sn"),   -- 4095
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4096
      .jmp 4094,   -- 4097
      .br (.eq (.var "ov") (.lit 1)) 4101,   -- 4098
      .prim "vnode_release(w)",   -- 4099
      .jmp 4101,   -- 4100
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 4101
      .jmp 4115,   -- 4102
      .jmp 4104,   -- 4103
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4104
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4105
      .br (.ne (.var "sn") (.var "ov")) 4110,   -- 4106
      .assign "ov" (.var "sn"),   -- 4107
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4108
      .jmp 4106,   -- 4109
      .br (.eq (.var "ov") (.lit 1)) 4113,   -- 4110
      .prim "vnode_release(cur)",   -- 4111
      .jmp 4113,   -- 4112
      .assign "cur" (.var "w"),   -- 4113
      .jmp 3990,   -- 4114
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4115
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4116
      .br (.ne (.var "sn") (.var "ov")) 4121,   -- 4117
      .assign "ov" (.var "sn"),   -- 4118
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4119
      .jmp 4117,   -- 4120
      .br (.eq (.var "ov") (.lit 1)) 4124,   -- 4121
      .prim "vnode_release(cur)",   -- 4122
      .jmp 4124,   -- 4123
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4124
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4125
      .br (.ne (.var "sn") (.var "ov")) 4130,   -- 4126
      .assign "ov" (.var "sn"),   -- 4127
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4128
      .jmp 4126,   -- 4129
      .br (.eq (.var "ov") (.lit 1)) 4133,   -- 4130
      .prim "vnode_release(root)",   -- 4131
      .jmp 4133,   -- 4132
      .jmp 4135,   -- 4133
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4134
      .jmp 4136,   -- 4135
      .assign "h_" (.lit 0),   -- 4136
      .assign "h_" (.lit 0),   -- 4137
      .choose "cp" (.lit 18446744073709551616),   -- 4138
      .assign "cr" (.var "cp"),   -- 4139
      .assign "op" (.lit 3),   -- 4140
      .br (.ne (.var "hv") (.lit 0)) 4154,   -- 4141
      .assign "v" (.var "hv"),   -- 4142
      .assign "hv" (.lit 0),   -- 4143
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4144
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4145
      .br (.ne (.var "sn") (.var "ov")) 4150,   -- 4146
      .assign "ov" (.var "sn"),   -- 4147
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4148
      .jmp 4146,   -- 4149
      .br (.eq (.var "ov") (.lit 1)) 4153,   -- 4150
      .prim "vnode_release(v)",   -- 4151
      .jmp 4153,   -- 4152
      .jmp 4154,   -- 4153
      .assign "h_" (.lit 0),   -- 4154
      .assign "h_" (.lit 0),   -- 4155
      .assign "h_" (.lit 0),   -- 4156
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 4161,   -- 4157
      .store (Ref.scalar "len") (.var "cr"),   -- 4158
      .assign "cr" (.lit 0),   -- 4159
      .jmp 4161,   -- 4160
      .jmp 4162,   -- 4161
      .choose "again" (.lit 2),   -- 4162
      .jmp 2,   -- 4163
      .choose "op" (.lit 15),   -- 4164
      .br (.eq (.var "op") (.lit 0)) 4175,   -- 4165
      .br (.eq (.var "hv") (.lit 0)) 4174,   -- 4166
      .choose "mv" (.lit 3),   -- 4167
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 4168
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 4169
      .br (.eq (.var "ok") (.lit 0)) 4173,   -- 4170
      .assign "hv" (.var "mv"),   -- 4171
      .jmp 4173,   -- 4172
      .jmp 4174,   -- 4173
      .jmp 4760,   -- 4174
      .br (.eq (.var "op") (.lit 1)) 4182,   -- 4175
      .br (.ne (.var "hv") (.lit 0)) 4181,   -- 4176
      .assign "v" (.var "hv"),   -- 4177
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 4178
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 4179
      .jmp 4181,   -- 4180
      .jmp 4760,   -- 4181
      .br (.eq (.var "op") (.lit 2)) 4195,   -- 4182
      .br (.eq (.var "hv") (.lit 0)) 4194,   -- 4183
      .choose "mv" (.lit 3),   -- 4184
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 4185
      .load "e" (Ref.at "ext" (.var "mv")),   -- 4186
      .br (.ne (.var "e") (.lit 0)) 4193,   -- 4187
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 4188
      .br (.eq (.var "ok") (.var "e")) 4192,   -- 4189
      .assign "hv" (.var "mv"),   -- 4190
      .jmp 4192,   -- 4191
      .jmp 4193,   -- 4192
      .jmp 4194,   -- 4193
      .jmp 4760,   -- 4194
      .br (.eq (.var "op") (.lit 3)) 4210,   -- 4195
      .br (.ne (.var "hv") (.lit 0)) 4209,   -- 4196
      .assign "v" (.var "hv"),   -- 4197
      .assign "hv" (.lit 0),   -- 4198
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4199
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4200
      .br (.ne (.var "sn") (.var "ov")) 4205,   -- 4201
      .assign "ov" (.var "sn"),   -- 4202
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4203
      .jmp 4201,   -- 4204
      .br (.eq (.var "ov") (.lit 1)) 4208,   -- 4205
      .prim "vnode_release(v)",   -- 4206
      .jmp 4208,   -- 4207
      .jmp 4209,   -- 4208
      .jmp 4760,   -- 4209
      .br (.eq (.var "op") (.lit 4)) 4258,   -- 4210
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 4257,   -- 4211
      .assign "v" (.var "hv"),   -- 4212
      .choose "nf" (.lit 4),   -- 4213
      .br (.ne (.var "nf") (.lit 0)) 4221,   -- 4214
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 4215
      .br (.eq (.var "ok") (.lit 0)) 4219,   -- 4216
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 4217
      .jmp 4220,   -- 4218
      .assign "nf" (.lit 0),   -- 4219
      .jmp 4221,   -- 4220
      .br (.eq (.var "nf") (.sym "NULL" 0)) 4224,   -- 4221
      .jmp 4253,   -- 4222
      .jmp 4224,   -- 4223
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 4224
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 4225
      .choose "r" (.lit 2),   -- 4226
      .br (.ne (.var "r") (.lit 0)) 4253,   -- 4227
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 4228
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4229
      .br (.ne (.var "sn") (.var "ov")) 4234,   -- 4230
      .assign "ov" (.var "sn"),   -- 4231
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4232
      .jmp 4230,   -- 4233
      .br (.ne (.var "ov") (.lit 1)) 4237,   -- 4234
      .jmp 4251,   -- 4235
      .jmp 4237,   -- 4236
      .prim "file_release(nf)",   -- 4237
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 4238
      .br (.ne (.var "x") (.sym "NULL" 0)) 4250,   -- 4239
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 4240
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4241
      .br (.ne (.var "sn") (.var "ov")) 4246,   -- 4242
      .assign "ov" (.var "sn"),   -- 4243
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4244
      .jmp 4242,   -- 4245
      .br (.eq (.var "ov") (.lit 1)) 4249,   -- 4246
      .prim "vnode_release(x)",   -- 4247
      .jmp 4249,   -- 4248
      .jmp 4250,   -- 4249
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 4250
      .jmp 4253,   -- 4251
      .jmp 4253,   -- 4252
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 4256,   -- 4253
      .assign "hf" (.var "nf"),   -- 4254
      .jmp 4256,   -- 4255
      .jmp 4257,   -- 4256
      .jmp 4760,   -- 4257
      .br (.eq (.var "op") (.lit 5)) 4271,   -- 4258
      .br (.eq (.var "hf") (.lit 0)) 4270,   -- 4259
      .choose "nf" (.lit 4),   -- 4260
      .br (.ne (.var "nf") (.lit 0)) 4268,   -- 4261
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 4262
      .br (.eq (.var "ok") (.lit 0)) 4266,   -- 4263
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 4264
      .jmp 4267,   -- 4265
      .assign "nf" (.lit 0),   -- 4266
      .jmp 4268,   -- 4267
      .assign "hf" (.var "nf"),   -- 4268
      .jmp 4270,   -- 4269
      .jmp 4760,   -- 4270
      .br (.eq (.var "op") (.lit 6)) 4278,   -- 4271
      .br (.ne (.var "hf") (.lit 0)) 4277,   -- 4272
      .assign "f" (.var "hf"),   -- 4273
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 4274
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 4275
      .jmp 4277,   -- 4276
      .jmp 4760,   -- 4277
      .br (.eq (.var "op") (.lit 7)) 4291,   -- 4278
      .br (.eq (.var "hf") (.lit 0)) 4290,   -- 4279
      .choose "mf" (.lit 3),   -- 4280
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 4281
      .load "e" (Ref.at "fext" (.var "mf")),   -- 4282
      .br (.ne (.var "e") (.lit 0)) 4289,   -- 4283
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 4284
      .br (.eq (.var "ok") (.var "e")) 4288,   -- 4285
      .assign "hf" (.var "mf"),   -- 4286
      .jmp 4288,   -- 4287
      .jmp 4289,   -- 4288
      .jmp 4290,   -- 4289
      .jmp 4760,   -- 4290
      .br (.eq (.var "op") (.lit 8)) 4320,   -- 4291
      .br (.ne (.var "hf") (.lit 0)) 4319,   -- 4292
      .assign "f" (.var "hf"),   -- 4293
      .assign "hf" (.lit 0),   -- 4294
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 4295
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4296
      .br (.ne (.var "sn") (.var "ov")) 4301,   -- 4297
      .assign "ov" (.var "sn"),   -- 4298
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4299
      .jmp 4297,   -- 4300
      .br (.ne (.var "ov") (.lit 1)) 4304,   -- 4301
      .jmp 4318,   -- 4302
      .jmp 4304,   -- 4303
      .prim "file_release(f)",   -- 4304
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 4305
      .br (.ne (.var "x") (.sym "NULL" 0)) 4317,   -- 4306
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 4307
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4308
      .br (.ne (.var "sn") (.var "ov")) 4313,   -- 4309
      .assign "ov" (.var "sn"),   -- 4310
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4311
      .jmp 4309,   -- 4312
      .br (.eq (.var "ov") (.lit 1)) 4316,   -- 4313
      .prim "vnode_release(x)",   -- 4314
      .jmp 4316,   -- 4315
      .jmp 4317,   -- 4316
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 4317
      .jmp 4319,   -- 4318
      .jmp 4760,   -- 4319
      .br (.eq (.var "op") (.lit 9)) 4330,   -- 4320
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 4329,   -- 4321
      .assign "f" (.var "hf"),   -- 4322
      .load "x" (Ref.at "fv" (.var "f")),   -- 4323
      .br (.ne (.var "x") (.sym "NULL" 0)) 4327,   -- 4324
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4325
      .jmp 4327,   -- 4326
      .assign "hv" (.var "x"),   -- 4327
      .jmp 4329,   -- 4328
      .jmp 4760,   -- 4329
      .br (.eq (.var "op") (.lit 10)) 4375,   -- 4330
      .assign "at" (.var "hv"),   -- 4331
      .choose "nm" (.lit 3),   -- 4332
      .br (.ne (.var "nm") (.lit 0)) 4339,   -- 4333
      .cas "ok" (Ref.at "mlive" (.var "nm")) (.lit 0) (.lit 1),   -- 4334
      .br (.ne (.var "ok") (.lit 0)) 4338,   -- 4335
      .assign "nm" (.lit 0),   -- 4336
      .jmp 4338,   -- 4337
      .jmp 4339,   -- 4338
      .br (.eq (.var "nm") (.sym "NULL" 0)) 4342,   -- 4339
      .jmp 4374,   -- 4340
      .jmp 4342,   -- 4341
      .br (.ne (.var "at") (.sym "NULL" 0)) 4345,   -- 4342
      .fetchAdd "_" (Ref.at "vcnt" (.var "at")) (.lit 1),   -- 4343
      .jmp 4345,   -- 4344
      .choose "root" (.lit 4),   -- 4345
      .br (.ne (.var "root") (.lit 0)) 4352,   -- 4346
      .cas "ok" (Ref.at "vcnt" (.var "root")) (.lit 0) (.lit 1),   -- 4347
      .br (.ne (.var "ok") (.lit 0)) 4351,   -- 4348
      .assign "root" (.lit 0),   -- 4349
      .jmp 4351,   -- 4350
      .jmp 4352,   -- 4351
      .br (.eq (.var "root") (.lit 0)) 4355,   -- 4352
      .assign "r" (.lit 1),   -- 4353
      .jmp 4356,   -- 4354
      .assign "r" (.lit 0),   -- 4355
      .br (.ne (.var "r") (.lit 0)) 4372,   -- 4356
      .br (.ne (.var "at") (.sym "NULL" 0)) 4368,   -- 4357
      .load "ov" (Ref.at "vcnt" (.var "at")),   -- 4358
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4359
      .br (.ne (.var "sn") (.var "ov")) 4364,   -- 4360
      .assign "ov" (.var "sn"),   -- 4361
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4362
      .jmp 4360,   -- 4363
      .br (.eq (.var "ov") (.lit 1)) 4367,   -- 4364
      .prim "vnode_release(at)",   -- 4365
      .jmp 4367,   -- 4366
      .jmp 4368,   -- 4367
      .xchg "_" (Ref.at "mlive" (.var "nm")) (.lit 0),   -- 4368
      .assign "nm" (.sym "NULL" 0),   -- 4369
      .jmp 4374,   -- 4370
      .jmp 4372,   -- 4371
      .xchg "_" (Ref.at "mcov" (.var "nm")) (.var "at"),   -- 4372
      .xchg "_" (Ref.at "mroot" (.var "nm")) (.var "root"),   -- 4373
      .jmp 4760,   -- 4374
      .br (.eq (.var "op") (.lit 11)) 4385,   -- 4375
      .br (.eq (.var "hv") (.lit 0)) 4384,   -- 4376
      .choose "m" (.lit 3),   -- 4377
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4378
      .br (.ne (.var "x") (.sym "NULL" 0)) 4382,   -- 4379
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4380
      .jmp 4382,   -- 4381
      .assign "hv" (.var "x"),   -- 4382
      .jmp 4384,   -- 4383
      .jmp 4760,   -- 4384
      .br (.eq (.var "op") (.lit 12)) 4395,   -- 4385
      .br (.eq (.var "hv") (.lit 0)) 4394,   -- 4386
      .choose "m" (.lit 3),   -- 4387
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4388
      .br (.ne (.var "x") (.sym "NULL" 0)) 4392,   -- 4389
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4390
      .jmp 4392,   -- 4391
      .assign "hv" (.var "x"),   -- 4392
      .jmp 4394,   -- 4393
      .jmp 4760,   -- 4394
      .br (.eq (.var "op") (.lit 13)) 4604,   -- 4395
      .assign "ls" (.var "hv"),   -- 4396
      .choose "lk" (.lit 2),   -- 4397
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 4413,   -- 4398
      .choose "root" (.lit 4),   -- 4399
      .br (.ne (.var "root") (.lit 0)) 4403,   -- 4400
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4401
      .jmp 4403,   -- 4402
      .br (.ne (.var "root") (.sym "NULL" 0)) 4412,   -- 4403
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4408,   -- 4404
      .assign "start" (.var "ls"),   -- 4405
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4406
      .jmp 4411,   -- 4407
      .choose "start" (.lit 3),   -- 4408
      .assign "start" (.add (.var "start") (.lit 1)),   -- 4409
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4410
      .jmp 4412,   -- 4411
      .jmp 4423,   -- 4412
      .choose "m" (.lit 3),   -- 4413
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4414
      .br (.ne (.var "x") (.sym "NULL" 0)) 4418,   -- 4415
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4416
      .jmp 4418,   -- 4417
      .assign "root" (.var "x"),   -- 4418
      .br (.ne (.var "root") (.sym "NULL" 0)) 4423,   -- 4419
      .assign "start" (.var "root"),   -- 4420
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4421
      .jmp 4423,   -- 4422
      .br (.ne (.var "root") (.sym "NULL" 0)) 4586,   -- 4423
      .assign "cur" (.var "start"),   -- 4424
      .choose "wk" (.lit 2),   -- 4425
      .br (.ne (.var "wk") (.lit 0)) 4439,   -- 4426
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4427
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4428
      .br (.ne (.var "sn") (.var "ov")) 4433,   -- 4429
      .assign "ov" (.var "sn"),   -- 4430
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4431
      .jmp 4429,   -- 4432
      .br (.eq (.var "ov") (.lit 1)) 4436,   -- 4433
      .prim "vnode_release(cur)",   -- 4434
      .jmp 4436,   -- 4435
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4436
      .assign "cur" (.var "root"),   -- 4437
      .jmp 4439,   -- 4438
      .br .tt 4576,   -- 4439
      .choose "wk" (.lit 5),   -- 4440
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 4446,   -- 4441
      .assign "w" (.var "cur"),   -- 4442
      .assign "r" (.lit 0),   -- 4443
      .jmp 4576,   -- 4444
      .jmp 4446,   -- 4445
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 4459,   -- 4446
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4447
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4448
      .br (.ne (.var "sn") (.var "ov")) 4453,   -- 4449
      .assign "ov" (.var "sn"),   -- 4450
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4451
      .jmp 4449,   -- 4452
      .br (.eq (.var "ov") (.lit 1)) 4456,   -- 4453
      .prim "vnode_release(cur)",   -- 4454
      .jmp 4456,   -- 4455
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 4456
      .jmp 4576,   -- 4457
      .jmp 4459,   -- 4458
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 4472,   -- 4459
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4460
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4461
      .br (.ne (.var "sn") (.var "ov")) 4466,   -- 4462
      .assign "ov" (.var "sn"),   -- 4463
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4464
      .jmp 4462,   -- 4465
      .br (.eq (.var "ov") (.lit 1)) 4469,   -- 4466
      .prim "vnode_release(cur)",   -- 4467
      .jmp 4469,   -- 4468
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4469
      .jmp 4576,   -- 4470
      .jmp 4472,   -- 4471
      .assign "dir" (.var "cur"),   -- 4472
      .choose "sk" (.lit 4),   -- 4473
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4487,   -- 4474
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4475
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4476
      .br (.ne (.var "sn") (.var "ov")) 4481,   -- 4477
      .assign "ov" (.var "sn"),   -- 4478
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4479
      .jmp 4477,   -- 4480
      .br (.eq (.var "ov") (.lit 1)) 4484,   -- 4481
      .prim "vnode_release(dir)",   -- 4482
      .jmp 4484,   -- 4483
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4484
      .jmp 4554,   -- 4485
      .jmp 4487,   -- 4486
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4492,   -- 4487
      .assign "w" (.var "dir"),   -- 4488
      .assign "r" (.lit 0),   -- 4489
      .jmp 4554,   -- 4490
      .jmp 4492,   -- 4491
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4516,   -- 4492
      .choose "m" (.lit 3),   -- 4493
      .br (.ne (.var "m") (.sym "NULL" 0)) 4515,   -- 4494
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4495
      .br (.ne (.var "x") (.sym "NULL" 0)) 4499,   -- 4496
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4497
      .jmp 4499,   -- 4498
      .assign "c" (.var "x"),   -- 4499
      .br (.ne (.var "c") (.sym "NULL" 0)) 4513,   -- 4500
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4501
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4502
      .br (.ne (.var "sn") (.var "ov")) 4507,   -- 4503
      .assign "ov" (.var "sn"),   -- 4504
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4505
      .jmp 4503,   -- 4506
      .br (.eq (.var "ov") (.lit 1)) 4510,   -- 4507
      .prim "vnode_release(dir)",   -- 4508
      .jmp 4510,   -- 4509
      .assign "dir" (.var "c"),   -- 4510
      .choose "m" (.lit 3),   -- 4511
      .jmp 4514,   -- 4512
      .assign "m" (.sym "NULL" 0),   -- 4513
      .jmp 4494,   -- 4514
      .jmp 4516,   -- 4515
      .choose "w" (.lit 4),   -- 4516
      .br (.ne (.var "w") (.lit 0)) 4521,   -- 4517
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4518
      .assign "r" (.lit 0),   -- 4519
      .jmp 4522,   -- 4520
      .assign "r" (.lit 1),   -- 4521
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4522
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4523
      .br (.ne (.var "sn") (.var "ov")) 4528,   -- 4524
      .assign "ov" (.var "sn"),   -- 4525
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4526
      .jmp 4524,   -- 4527
      .br (.eq (.var "ov") (.lit 1)) 4531,   -- 4528
      .prim "vnode_release(dir)",   -- 4529
      .jmp 4531,   -- 4530
      .br (.ne (.var "r") (.lit 0)) 4534,   -- 4531
      .jmp 4554,   -- 4532
      .jmp 4534,   -- 4533
      .choose "m" (.lit 3),   -- 4534
      .br (.ne (.var "m") (.sym "NULL" 0)) 4554,   -- 4535
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4536
      .br (.ne (.var "x") (.sym "NULL" 0)) 4540,   -- 4537
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4538
      .jmp 4540,   -- 4539
      .assign "c" (.var "x"),   -- 4540
      .br (.ne (.var "c") (.sym "NULL" 0)) 4553,   -- 4541
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4542
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4543
      .br (.ne (.var "sn") (.var "ov")) 4548,   -- 4544
      .assign "ov" (.var "sn"),   -- 4545
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4546
      .jmp 4544,   -- 4547
      .br (.eq (.var "ov") (.lit 1)) 4551,   -- 4548
      .prim "vnode_release(w)",   -- 4549
      .jmp 4551,   -- 4550
      .assign "w" (.var "c"),   -- 4551
      .jmp 4553,   -- 4552
      .jmp 4554,   -- 4553
      .br (.ne (.var "r") (.lit 0)) 4557,   -- 4554
      .jmp 4576,   -- 4555
      .jmp 4557,   -- 4556
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 4574,   -- 4557
      .choose "nd" (.lit 2),   -- 4558
      .br (.ne (.var "nd") (.lit 0)) 4572,   -- 4559
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4560
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4561
      .br (.ne (.var "sn") (.var "ov")) 4566,   -- 4562
      .assign "ov" (.var "sn"),   -- 4563
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4564
      .jmp 4562,   -- 4565
      .br (.eq (.var "ov") (.lit 1)) 4569,   -- 4566
      .prim "vnode_release(w)",   -- 4567
      .jmp 4569,   -- 4568
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4569
      .jmp 4576,   -- 4570
      .jmp 4573,   -- 4571
      .jmp 4576,   -- 4572
      .jmp 4574,   -- 4573
      .assign "cur" (.var "w"),   -- 4574
      .jmp 4439,   -- 4575
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4576
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4577
      .br (.ne (.var "sn") (.var "ov")) 4582,   -- 4578
      .assign "ov" (.var "sn"),   -- 4579
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4580
      .jmp 4578,   -- 4581
      .br (.eq (.var "ov") (.lit 1)) 4585,   -- 4582
      .prim "vnode_release(root)",   -- 4583
      .jmp 4585,   -- 4584
      .jmp 4587,   -- 4585
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4586
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4600,   -- 4587
      .assign "v" (.var "hv"),   -- 4588
      .assign "hv" (.lit 0),   -- 4589
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4590
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4591
      .br (.ne (.var "sn") (.var "ov")) 4596,   -- 4592
      .assign "ov" (.var "sn"),   -- 4593
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4594
      .jmp 4592,   -- 4595
      .br (.eq (.var "ov") (.lit 1)) 4599,   -- 4596
      .prim "vnode_release(v)",   -- 4597
      .jmp 4599,   -- 4598
      .jmp 4600,   -- 4599
      .br (.eq (.var "r") (.lit 0)) 4603,   -- 4600
      .assign "hv" (.var "w"),   -- 4601
      .jmp 4603,   -- 4602
      .jmp 4760,   -- 4603
      .br (.ne (.var "hv") (.lit 0)) 4760,   -- 4604
      .assign "v" (.var "hv"),   -- 4605
      .choose "root" (.lit 4),   -- 4606
      .br (.ne (.var "root") (.lit 0)) 4610,   -- 4607
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4608
      .jmp 4610,   -- 4609
      .br (.ne (.var "root") (.sym "NULL" 0)) 4758,   -- 4610
      .assign "cur" (.var "v"),   -- 4611
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 4612
      .assign "r" (.lit 0),   -- 4613
      .br (.ne (.var "cur") (.var "root")) 4739,   -- 4614
      .assign "dir" (.var "cur"),   -- 4615
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 4616
      .choose "sk" (.lit 4),   -- 4617
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4631,   -- 4618
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4619
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4620
      .br (.ne (.var "sn") (.var "ov")) 4625,   -- 4621
      .assign "ov" (.var "sn"),   -- 4622
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4623
      .jmp 4621,   -- 4624
      .br (.eq (.var "ov") (.lit 1)) 4628,   -- 4625
      .prim "vnode_release(dir)",   -- 4626
      .jmp 4628,   -- 4627
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4628
      .jmp 4698,   -- 4629
      .jmp 4631,   -- 4630
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4636,   -- 4631
      .assign "w" (.var "dir"),   -- 4632
      .assign "r" (.lit 0),   -- 4633
      .jmp 4698,   -- 4634
      .jmp 4636,   -- 4635
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4660,   -- 4636
      .choose "m" (.lit 3),   -- 4637
      .br (.ne (.var "m") (.sym "NULL" 0)) 4659,   -- 4638
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4639
      .br (.ne (.var "x") (.sym "NULL" 0)) 4643,   -- 4640
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4641
      .jmp 4643,   -- 4642
      .assign "c" (.var "x"),   -- 4643
      .br (.ne (.var "c") (.sym "NULL" 0)) 4657,   -- 4644
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4645
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4646
      .br (.ne (.var "sn") (.var "ov")) 4651,   -- 4647
      .assign "ov" (.var "sn"),   -- 4648
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4649
      .jmp 4647,   -- 4650
      .br (.eq (.var "ov") (.lit 1)) 4654,   -- 4651
      .prim "vnode_release(dir)",   -- 4652
      .jmp 4654,   -- 4653
      .assign "dir" (.var "c"),   -- 4654
      .choose "m" (.lit 3),   -- 4655
      .jmp 4658,   -- 4656
      .assign "m" (.sym "NULL" 0),   -- 4657
      .jmp 4638,   -- 4658
      .jmp 4660,   -- 4659
      .choose "w" (.lit 4),   -- 4660
      .br (.ne (.var "w") (.lit 0)) 4665,   -- 4661
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4662
      .assign "r" (.lit 0),   -- 4663
      .jmp 4666,   -- 4664
      .assign "r" (.lit 1),   -- 4665
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4666
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4667
      .br (.ne (.var "sn") (.var "ov")) 4672,   -- 4668
      .assign "ov" (.var "sn"),   -- 4669
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4670
      .jmp 4668,   -- 4671
      .br (.eq (.var "ov") (.lit 1)) 4675,   -- 4672
      .prim "vnode_release(dir)",   -- 4673
      .jmp 4675,   -- 4674
      .br (.ne (.var "r") (.lit 0)) 4678,   -- 4675
      .jmp 4698,   -- 4676
      .jmp 4678,   -- 4677
      .choose "m" (.lit 3),   -- 4678
      .br (.ne (.var "m") (.sym "NULL" 0)) 4698,   -- 4679
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4680
      .br (.ne (.var "x") (.sym "NULL" 0)) 4684,   -- 4681
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4682
      .jmp 4684,   -- 4683
      .assign "c" (.var "x"),   -- 4684
      .br (.ne (.var "c") (.sym "NULL" 0)) 4697,   -- 4685
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4686
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4687
      .br (.ne (.var "sn") (.var "ov")) 4692,   -- 4688
      .assign "ov" (.var "sn"),   -- 4689
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4690
      .jmp 4688,   -- 4691
      .br (.eq (.var "ov") (.lit 1)) 4695,   -- 4692
      .prim "vnode_release(w)",   -- 4693
      .jmp 4695,   -- 4694
      .assign "w" (.var "c"),   -- 4695
      .jmp 4697,   -- 4696
      .jmp 4698,   -- 4697
      .br (.ne (.var "r") (.lit 0)) 4701,   -- 4698
      .jmp 4739,   -- 4699
      .jmp 4701,   -- 4700
      .choose "r" (.lit 2),   -- 4701
      .br (.ne (.var "r") (.lit 0)) 4714,   -- 4702
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4703
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4704
      .br (.ne (.var "sn") (.var "ov")) 4709,   -- 4705
      .assign "ov" (.var "sn"),   -- 4706
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4707
      .jmp 4705,   -- 4708
      .br (.eq (.var "ov") (.lit 1)) 4712,   -- 4709
      .prim "vnode_release(w)",   -- 4710
      .jmp 4712,   -- 4711
      .jmp 4739,   -- 4712
      .jmp 4714,   -- 4713
      .choose "nd" (.lit 2),   -- 4714
      .br (.ne (.var "nd") (.lit 0)) 4728,   -- 4715
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4716
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4717
      .br (.ne (.var "sn") (.var "ov")) 4722,   -- 4718
      .assign "ov" (.var "sn"),   -- 4719
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4720
      .jmp 4718,   -- 4721
      .br (.eq (.var "ov") (.lit 1)) 4725,   -- 4722
      .prim "vnode_release(w)",   -- 4723
      .jmp 4725,   -- 4724
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 4725
      .jmp 4739,   -- 4726
      .jmp 4728,   -- 4727
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4728
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4729
      .br (.ne (.var "sn") (.var "ov")) 4734,   -- 4730
      .assign "ov" (.var "sn"),   -- 4731
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4732
      .jmp 4730,   -- 4733
      .br (.eq (.var "ov") (.lit 1)) 4737,   -- 4734
      .prim "vnode_release(cur)",   -- 4735
      .jmp 4737,   -- 4736
      .assign "cur" (.var "w"),   -- 4737
      .jmp 4614,   -- 4738
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4739
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4740
      .br (.ne (.var "sn") (.var "ov")) 4745,   -- 4741
      .assign "ov" (.var "sn"),   -- 4742
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4743
      .jmp 4741,   -- 4744
      .br (.eq (.var "ov") (.lit 1)) 4748,   -- 4745
      .prim "vnode_release(cur)",   -- 4746
      .jmp 4748,   -- 4747
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4748
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4749
      .br (.ne (.var "sn") (.var "ov")) 4754,   -- 4750
      .assign "ov" (.var "sn"),   -- 4751
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4752
      .jmp 4750,   -- 4753
      .br (.eq (.var "ov") (.lit 1)) 4757,   -- 4754
      .prim "vnode_release(root)",   -- 4755
      .jmp 4757,   -- 4756
      .jmp 4759,   -- 4757
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4758
      .jmp 4760,   -- 4759
      .jmp 0   -- 4760
    ]
-- END prog

def progN : Nat := 4761

set_option maxRecDepth 400000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = progN := by decide +kernel

/-- Where vnode.lean's program stands while the joined one is at each
of its instructions. -/
-- BEGIN phi
def phiT : List Nat :=
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239,
   240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257,
   258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275,
   276, 277, 278, 279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293,
   294, 296, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311,
   312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329,
   330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347,
   348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365,
   366, 367, 368, 369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
   384, 385, 386, 387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401,
   402, 403, 404, 405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419,
   420, 421, 422, 423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 125, 126, 127, 597, 0, 1, 109, 110, 111, 112, 113, 114, 597, 0, 1, 1, 1, 1, 1,
   158, 159, 160, 161, 162, 163, 164, 165, 166, 597, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132,
   133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150,
   151, 152, 153, 154, 155, 156, 597, 0, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258,
   259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276,
   277, 278, 279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294,
   296, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312,
   313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330,
   331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348,
   349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366,
   367, 368, 369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384,
   385, 386, 387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402,
   403, 404, 405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420,
   421, 422, 423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119,
   120, 121, 122, 123, 124, 125, 126, 127, 597, 0, 1, 109, 110, 111, 112, 113, 114, 597, 0, 1,
   1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 597, 0, 1, 1, 1, 1, 1, 1, 1, 33,
   34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 129, 130, 131, 132,
   133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150,
   151, 152, 153, 154, 155, 156, 597, 0, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242,
   243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260,
   261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
   279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 296, 296,
   297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312, 313, 314,
   315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330, 331, 332,
   333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350,
   351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368,
   369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386,
   387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404,
   405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
   423, 424, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439,
   440, 597, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241,
   242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259,
   260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277,
   278, 279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 296,
   296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312, 313,
   314, 315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330, 331,
   332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349,
   350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367,
   368, 369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385,
   386, 387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403,
   404, 405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421,
   422, 423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123,
   124, 125, 126, 127, 597, 0, 1, 109, 110, 111, 112, 113, 114, 597, 0, 1, 1, 1, 1, 1, 158, 159,
   160, 161, 162, 163, 164, 165, 166, 597, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 597, 0, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242,
   243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260,
   261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
   279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 296, 296,
   297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312, 313, 314,
   315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330, 331, 332,
   333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350,
   351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368,
   369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386,
   387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404,
   405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
   423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 125, 126, 127, 597, 0, 1, 109, 110, 111, 112, 113, 114, 597, 0, 1, 1, 1, 1, 1,
   1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 597, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36,
   37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 597, 0, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244,
   245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262,
   263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280,
   281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 296, 296, 297, 298,
   299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312, 313, 314, 315, 316,
   317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330, 331, 332, 333, 334,
   335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352,
   353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 371,
   371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388,
   389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406,
   407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424,
   424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 597, 0,
   1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 597, 0, 1, 109, 110,
   111, 112, 113, 114, 597, 0, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 597,
   0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0,
   1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146,
   147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 597, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233,
   234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251,
   252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269,
   270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 283, 283, 284, 285, 286, 287,
   288, 289, 290, 291, 292, 293, 294, 296, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305,
   306, 307, 309, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 324,
   324, 325, 326, 327, 329, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341,
   342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359,
   360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 371, 371, 372, 373, 374, 375, 376, 377,
   378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 394, 394, 395,
   396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 411, 409, 411, 411, 412, 413,
   414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1,
   116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 597, 0, 1, 109, 110, 111, 112,
   113, 114, 597, 0, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 597, 0, 1, 1,
   1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143,
   144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 597, 0, 1, 1, 1, 1, 233,
   234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251,
   252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269,
   270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 283, 283, 284, 285, 286, 287,
   288, 289, 290, 291, 292, 293, 294, 296, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305,
   306, 307, 309, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 324,
   324, 325, 326, 327, 329, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341,
   342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359,
   360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 371, 371, 372, 373, 374, 375, 376, 377,
   378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 394, 394, 395,
   396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 411, 409, 411, 411, 412, 413,
   414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1,
   1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 597, 0, 1, 109, 110,
   111, 112, 113, 114, 597, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166,
   597, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0,
   1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144,
   145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 597, 0, 1, 1, 233, 234, 235, 236,
   237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254,
   255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
   273, 274, 275, 276, 277, 278, 279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290,
   291, 292, 293, 294, 296, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309,
   309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326,
   327, 329, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344,
   345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362,
   363, 364, 365, 366, 367, 368, 369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380,
   381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398,
   399, 400, 401, 402, 403, 404, 405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416,
   417, 418, 419, 420, 421, 422, 423, 424, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433,
   434, 435, 436, 437, 438, 439, 440, 597, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41,
   42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258,
   259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276,
   277, 278, 279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294,
   296, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312,
   313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330,
   331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348,
   349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366,
   367, 368, 369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384,
   385, 386, 387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402,
   403, 404, 405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420,
   421, 422, 423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38,
   39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 13, 14, 15, 16, 17, 18, 597, 0, 1, 33, 34,
   35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 20, 21, 22, 23, 24, 25, 26, 27,
   28, 29, 30, 31, 597, 0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241,
   242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259,
   260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277,
   278, 279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 296,
   296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312, 313,
   314, 315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330, 331,
   332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349,
   350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367,
   368, 369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385,
   386, 387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403,
   404, 405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421,
   422, 423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123,
   124, 125, 126, 127, 597, 0, 1, 109, 110, 111, 112, 113, 114, 597, 0, 1, 1, 1, 1, 1, 158, 159,
   160, 161, 162, 163, 164, 165, 166, 597, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 597, 0, 1, 1, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242,
   243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260,
   261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
   279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 296, 296,
   297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312, 313, 314,
   315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330, 331, 332,
   333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350,
   351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368,
   369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386,
   387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404,
   405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
   423, 424, 424, 437, 438, 439, 440, 597, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 125, 126, 127, 597, 0, 1, 109, 110, 111, 112, 113, 114, 597, 0, 1, 1, 1, 1, 1,
   1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 597, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36,
   37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 597, 0, 1, 1, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244,
   245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262,
   263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280,
   281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 296, 296, 297, 298,
   299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312, 313, 314, 315, 316,
   317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330, 331, 332, 333, 334,
   335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352,
   353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 371,
   371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388,
   389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406,
   407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424,
   424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 597, 0,
   1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1,
   1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 1, 33, 34, 35,
   36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38,
   39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
   58, 59, 61, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 74, 75, 76, 77, 78, 79, 80,
   81, 82, 83, 84, 85, 86, 87, 88, 90, 90, 91, 92, 93, 94, 597, 0, 1, 1, 1, 33, 34, 35, 36, 37,
   38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 109, 110, 111, 112, 113, 114, 597, 0,
   1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146,
   147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 597, 0, 1, 1, 1, 1, 129, 130, 131, 132,
   133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150,
   151, 152, 153, 154, 155, 156, 597, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 597, 0, 1, 13, 14, 15, 16, 17,
   18, 597, 0, 1, 1, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455,
   456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 468, 468, 469, 470, 471, 473, 473,
   474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491,
   492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509,
   510, 511, 512, 513, 515, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527,
   528, 529, 530, 531, 532, 533, 534, 535, 536, 538, 538, 539, 540, 541, 542, 543, 544, 545,
   546, 547, 548, 549, 551, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563,
   565, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581,
   582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 0, 1, 1, 1,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 597, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3,
   4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
   29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
   52, 53, 54, 55, 56, 57, 58, 59, 61, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 74,
   75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 90, 91, 92, 93, 94, 95, 96, 97,
   98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116,
   117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170,
   171, 172, 173, 174, 175, 176, 177, 179, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188,
   189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206,
   207, 209, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
   225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242,
   243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260,
   261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
   279, 280, 281, 283, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 296, 296,
   297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 309, 309, 310, 311, 312, 313, 314,
   315, 316, 317, 318, 319, 320, 321, 322, 324, 324, 325, 326, 327, 329, 329, 330, 331, 332,
   333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350,
   351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368,
   369, 371, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386,
   387, 388, 389, 390, 391, 392, 394, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404,
   405, 406, 407, 411, 409, 411, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
   423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440,
   441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458,
   459, 460, 461, 462, 463, 464, 465, 466, 468, 468, 469, 470, 471, 473, 473, 474, 475, 476,
   477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494,
   495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512,
   513, 515, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530,
   531, 532, 533, 534, 535, 536, 538, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548,
   549, 551, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 565, 565, 566,
   567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584,
   585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597]
-- END phi

/-- The words and the locals vnode.lean's program has. -/
def keptW (w : String) : Bool :=
  w == "vcnt" || w == "frefs" || w == "fv" || w == "flive" || w == "mroot" || w == "mcov" ||
  w == "mlive" || w == "ext" || w == "fext"
def keptL (x : String) : Bool :=
  x == "op" || x == "hv" || x == "hf" || x == "mv" || x == "ok" || x == "v" || x == "e" ||
  x == "nf" || x == "r" || x == "ov" || x == "sn" || x == "x" || x == "f" || x == "mf" ||
  x == "at" || x == "nm" || x == "root" || x == "m" || x == "c" || x == "w" || x == "dir" ||
  x == "sk" || x == "cur" || x == "start" || x == "wk" || x == "nd" || x == "ls" || x == "lk" ||
  x == "_"

/-- The map: vnode.lean's words and locals kept, a place by the
table. -/
def m : RMap := { keepW := keptW, keepL := keptL, φ := fun p => phiT.getD p 598 }

/-- `phiT` as a trie (model/Trie.lean), for the kernel's evaluation.
Printed by `#eval IO.println (Tr.ofList phiT.toArray).src`. -/
-- BEGIN trie
def phiTr : Tr Nat :=
  (.node (some 0) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  245) (.node (some 277) (.node (some 341) (.node (some 165) (.node (some 122) (.node (some 405)
  (.node (some 148) (.node (some 556) .nil .nil) .nil) (.node (some 401) .nil .nil)) (.node
  (some 332) (.node (some 425) (.node (some 444) .nil .nil) .nil) (.node (some 329) .nil .nil)))
  (.node (some 396) (.node (some 380) (.node (some 165) (.node (some 188) .nil .nil) .nil)
  (.node (some 376) .nil .nil)) (.node (some 243) (.node (some 38) .nil .nil) (.node (some 1)
  .nil .nil)))) (.node (some 316) (.node (some 268) (.node (some 252) (.node (some 346) (.node
  (some 61) .nil .nil) .nil) (.node (some 248) .nil .nil)) (.node (some 44) (.node (some 314)
  (.node (some 572) .nil .nil) .nil) (.node (some 39) .nil .nil))) (.node (some 277) (.node
  (some 132) (.node (some 298) (.node (some 316) .nil .nil) .nil) (.node (some 1) .nil .nil))
  (.node (some 371) (.node (some 273) .nil .nil) (.node (some 597) .nil .nil))))) (.node (some
  405) (.node (some 252) (.node (some 132) (.node (some 165) (.node (some 283) (.node (some 1)
  .nil .nil) .nil) (.node (some 161) .nil .nil)) (.node (some 396) (.node (some 250) (.node
  (some 508) .nil .nil) .nil) (.node (some 392) .nil .nil))) (.node (some 44) (.node (some 122)
  (.node (some 234) (.node (some 252) .nil .nil) .nil) (.node (some 118) .nil .nil)) (.node
  (some 307) (.node (some 42) .nil .nil) (.node (some 129) .nil .nil)))) (.node (some 380)
  (.node (some 332) (.node (some 316) (.node (some 411) (.node (some 124) .nil .nil) .nil)
  (.node (some 312) .nil .nil)) (.node (some 35) (.node (some 378) .nil .nil) (.node (some 40)
  .nil .nil))) (.node (some 341) (.node (some 268) (.node (some 362) (.node (some 380) .nil
  .nil) .nil) (.node (some 264) .nil .nil)) (.node (some 117) (.node (some 337) .nil .nil)
  (.node (some 492) .nil .nil)))))) (.node (some 309) (.node (some 373) (.node (some 150) (.node
  (some 597) (.node (some 119) (.node (some 250) (.node (some 588) .nil .nil) .nil) (.node (some
  1) .nil .nil)) (.node (some 364) (.node (some 42) (.node (some 476) .nil .nil) .nil) (.node
  (some 360) .nil .nil))) (.node (some 427) (.node (some 412) (.node (some 130) (.node (some
  220) .nil .nil) .nil) (.node (some 411) .nil .nil)) (.node (some 275) (.node (some 42) .nil
  .nil) (.node (some 131) .nil .nil)))) (.node (some 348) (.node (some 300) (.node (some 284)
  (.node (some 378) (.node (some 92) .nil .nil) .nil) (.node (some 280) .nil .nil)) (.node (some
  112) (.node (some 346) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 309) (.node (some
  236) (.node (some 330) (.node (some 348) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node
  (some 403) (.node (some 305) .nil .nil) (.node (some 460) .nil .nil))))) (.node (some 119)
  (.node (some 284) (.node (some 236) (.node (some 150) (.node (some 314) (.node (some 28) .nil
  .nil) .nil) (.node (some 146) .nil .nil)) (.node (some 427) (.node (some 283) (.node (some
  540) .nil .nil) .nil) (.node (some 424) .nil .nil))) (.node (some 245) (.node (some 597)
  (.node (some 266) (.node (some 284) .nil .nil) .nil) (.node (some 163) .nil .nil)) (.node
  (some 339) (.node (some 241) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 412) (.node
  (some 364) (.node (some 348) (.node (some 120) (.node (some 156) .nil .nil) .nil) (.node (some
  344) .nil .nil)) (.node (some 146) (.node (some 411) .nil .nil) (.node (some 67) .nil .nil)))
  (.node (some 373) (.node (some 300) (.node (some 394) (.node (some 412) .nil .nil) .nil)
  (.node (some 296) .nil .nil)) (.node (some 163) (.node (some 369) .nil .nil) (.node (some 524)
  .nil .nil))))))) (.node (some 261) (.node (some 293) (.node (some 357) (.node (some 134)
  (.node (some 0) (.node (some 421) (.node (some 234) (.node (some 572) .nil .nil) .nil) (.node
  (some 417) .nil .nil)) (.node (some 348) (.node (some 597) (.node (some 460) .nil .nil) .nil)
  (.node (some 344) .nil .nil))) (.node (some 412) (.node (some 396) (.node (some 38) (.node
  (some 204) .nil .nil) .nil) (.node (some 392) .nil .nil)) (.node (some 259) (.node (some 15)
  .nil .nil) (.node (some 0) .nil .nil)))) (.node (some 332) (.node (some 284) (.node (some 268)
  (.node (some 362) (.node (some 76) .nil .nil) .nil) (.node (some 264) .nil .nil)) (.node (some
  118) (.node (some 330) (.node (some 588) .nil .nil) .nil) (.node (some 34) .nil .nil))) (.node
  (some 293) (.node (some 148) (.node (some 314) (.node (some 332) .nil .nil) .nil) (.node (some
  144) .nil .nil)) (.node (some 387) (.node (some 289) .nil .nil) (.node (some 444) .nil
  .nil))))) (.node (some 421) (.node (some 268) (.node (some 148) (.node (some 134) (.node (some
  298) (.node (some 12) .nil .nil) .nil) (.node (some 130) .nil .nil)) (.node (some 412) (.node
  (some 266) (.node (some 524) .nil .nil) .nil) (.node (some 411) .nil .nil))) (.node (some 1)
  (.node (some 0) (.node (some 250) (.node (some 268) .nil .nil) .nil) (.node (some 112) .nil
  .nil)) (.node (some 324) (.node (some 1) .nil .nil) (.node (some 145) .nil .nil)))) (.node
  (some 396) (.node (some 348) (.node (some 332) (.node (some 437) (.node (some 141) .nil .nil)
  .nil) (.node (some 329) .nil .nil)) (.node (some 130) (.node (some 394) .nil .nil) (.node
  (some 51) .nil .nil))) (.node (some 357) (.node (some 284) (.node (some 378) (.node (some 396)
  .nil .nil) .nil) (.node (some 280) .nil .nil)) (.node (some 111) (.node (some 353) .nil .nil)
  (.node (some 508) .nil .nil)))))) (.node (some 325) (.node (some 389) (.node (some 236) (.node
  (some 40) (.node (some 113) (.node (some 266) (.node (some 35) .nil .nil) .nil) (.node (some
  109) .nil .nil)) (.node (some 380) (.node (some 234) (.node (some 492) .nil .nil) .nil) (.node
  (some 376) .nil .nil))) (.node (some 1) (.node (some 439) (.node (some 146) (.node (some 236)
  .nil .nil) .nil) (.node (some 424) .nil .nil)) (.node (some 291) (.node (some 28) .nil .nil)
  (.node (some 147) .nil .nil)))) (.node (some 364) (.node (some 316) (.node (some 300) (.node
  (some 394) (.node (some 108) .nil .nil) .nil) (.node (some 296) .nil .nil)) (.node (some 164)
  (.node (some 362) .nil .nil) (.node (some 45) .nil .nil))) (.node (some 325) (.node (some 252)
  (.node (some 346) (.node (some 364) .nil .nil) .nil) (.node (some 248) .nil .nil)) (.node
  (some 419) (.node (some 321) .nil .nil) (.node (some 476) .nil .nil))))) (.node (some 113)
  (.node (some 300) (.node (some 252) (.node (some 236) (.node (some 330) (.node (some 44) .nil
  .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 1) (.node (some 298) (.node (some 556)
  .nil .nil) .nil) (.node (some 439) .nil .nil))) (.node (some 261) (.node (some 40) (.node
  (some 283) (.node (some 300) .nil .nil) .nil) (.node (some 36) .nil .nil)) (.node (some 355)
  (.node (some 257) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 439) (.node (some 380)
  (.node (some 364) (.node (some 114) (.node (some 172) .nil .nil) .nil) (.node (some 360) .nil
  .nil)) (.node (some 1) (.node (some 437) .nil .nil) (.node (some 83) .nil .nil))) (.node (some
  389) (.node (some 316) (.node (some 411) (.node (some 428) .nil .nil) .nil) (.node (some 312)
  .nil .nil)) (.node (some 132) (.node (some 385) .nil .nil) (.node (some 540) .nil .nil))))))))
  (.node (some 237) (.node (some 253) (.node (some 285) (.node (some 349) (.node (some 1) (.node
  (some 1) (.node (some 413) (.node (some 156) (.node (some 565) .nil .nil) .nil) (.node (some
  409) .nil .nil)) (.node (some 340) (.node (some 433) (.node (some 452) .nil .nil) .nil) (.node
  (some 336) .nil .nil))) (.node (some 404) (.node (some 388) (.node (some 1) (.node (some 196)
  .nil .nil) .nil) (.node (some 384) .nil .nil)) (.node (some 251) (.node (some 46) .nil .nil)
  (.node (some 40) .nil .nil)))) (.node (some 324) (.node (some 276) (.node (some 260) (.node
  (some 354) (.node (some 68) .nil .nil) .nil) (.node (some 256) .nil .nil)) (.node (some 1)
  (.node (some 322) (.node (some 580) .nil .nil) .nil) (.node (some 597) .nil .nil))) (.node
  (some 285) (.node (some 141) (.node (some 306) (.node (some 324) .nil .nil) .nil) (.node (some
  136) .nil .nil)) (.node (some 379) (.node (some 281) .nil .nil) (.node (some 18) .nil
  .nil))))) (.node (some 413) (.node (some 260) (.node (some 141) (.node (some 1) (.node (some
  290) (.node (some 4) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 404) (.node
  (some 258) (.node (some 516) .nil .nil) .nil) (.node (some 400) .nil .nil))) (.node (some 1)
  (.node (some 1) (.node (some 242) (.node (some 260) .nil .nil) .nil) (.node (some 126) .nil
  .nil)) (.node (some 315) (.node (some 1) .nil .nil) (.node (some 137) .nil .nil)))) (.node
  (some 388) (.node (some 340) (.node (some 324) (.node (some 418) (.node (some 132) .nil .nil)
  .nil) (.node (some 320) .nil .nil)) (.node (some 43) (.node (some 386) .nil .nil) (.node (some
  0) .nil .nil))) (.node (some 349) (.node (some 276) (.node (some 371) (.node (some 388) .nil
  .nil) .nil) (.node (some 272) .nil .nil)) (.node (some 125) (.node (some 345) .nil .nil)
  (.node (some 500) .nil .nil)))))) (.node (some 317) (.node (some 381) (.node (some 0) (.node
  (some 1) (.node (some 127) (.node (some 258) (.node (some 596) .nil .nil) .nil) (.node (some
  123) .nil .nil)) (.node (some 372) (.node (some 1) (.node (some 484) .nil .nil) .nil) (.node
  (some 368) .nil .nil))) (.node (some 435) (.node (some 420) (.node (some 138) (.node (some
  228) .nil .nil) .nil) (.node (some 416) .nil .nil)) (.node (some 283) (.node (some 20) .nil
  .nil) (.node (some 139) .nil .nil)))) (.node (some 356) (.node (some 309) (.node (some 292)
  (.node (some 386) (.node (some 100) .nil .nil) .nil) (.node (some 288) .nil .nil)) (.node
  (some 1) (.node (some 354) .nil .nil) (.node (some 37) .nil .nil))) (.node (some 317) (.node
  (some 244) (.node (some 338) (.node (some 356) .nil .nil) .nil) (.node (some 240) .nil .nil))
  (.node (some 411) (.node (some 313) .nil .nil) (.node (some 468) .nil .nil))))) (.node (some
  127) (.node (some 292) (.node (some 244) (.node (some 0) (.node (some 322) (.node (some 36)
  .nil .nil) .nil) (.node (some 154) .nil .nil)) (.node (some 435) (.node (some 290) (.node
  (some 548) .nil .nil) .nil) (.node (some 431) .nil .nil))) (.node (some 253) (.node (some 1)
  (.node (some 274) (.node (some 292) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some
  347) (.node (some 249) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 420) (.node (some
  372) (.node (some 356) (.node (some 597) (.node (some 164) .nil .nil) .nil) (.node (some 352)
  .nil .nil)) (.node (some 154) (.node (some 418) .nil .nil) (.node (some 75) .nil .nil)))
  (.node (some 381) (.node (some 309) (.node (some 402) (.node (some 420) .nil .nil) .nil)
  (.node (some 304) .nil .nil)) (.node (some 1) (.node (some 377) .nil .nil) (.node (some 532)
  .nil .nil))))))) (.node (some 269) (.node (some 301) (.node (some 365) (.node (some 142)
  (.node (some 159) (.node (some 440) (.node (some 242) (.node (some 580) .nil .nil) .nil)
  (.node (some 424) .nil .nil)) (.node (some 356) (.node (some 34) (.node (some 468) .nil .nil)
  .nil) (.node (some 352) .nil .nil))) (.node (some 420) (.node (some 404) (.node (some 46)
  (.node (some 212) .nil .nil) .nil) (.node (some 400) .nil .nil)) (.node (some 267) (.node
  (some 34) .nil .nil) (.node (some 112) .nil .nil)))) (.node (some 340) (.node (some 292)
  (.node (some 276) (.node (some 371) (.node (some 84) .nil .nil) .nil) (.node (some 272) .nil
  .nil)) (.node (some 126) (.node (some 338) (.node (some 596) .nil .nil) .nil) (.node (some 42)
  .nil .nil))) (.node (some 301) (.node (some 156) (.node (some 322) (.node (some 340) .nil
  .nil) .nil) (.node (some 152) .nil .nil)) (.node (some 395) (.node (some 297) .nil .nil)
  (.node (some 452) .nil .nil))))) (.node (some 440) (.node (some 276) (.node (some 156) (.node
  (some 142) (.node (some 306) (.node (some 20) .nil .nil) .nil) (.node (some 138) .nil .nil))
  (.node (some 420) (.node (some 274) (.node (some 532) .nil .nil) .nil) (.node (some 416) .nil
  .nil))) (.node (some 237) (.node (some 159) (.node (some 258) (.node (some 276) .nil .nil)
  .nil) (.node (some 1) .nil .nil)) (.node (some 331) (.node (some 233) .nil .nil) (.node (some
  153) .nil .nil)))) (.node (some 404) (.node (some 356) (.node (some 340) (.node (some 1)
  (.node (some 148) .nil .nil) .nil) (.node (some 336) .nil .nil)) (.node (some 138) (.node
  (some 402) .nil .nil) (.node (some 59) .nil .nil))) (.node (some 365) (.node (some 292) (.node
  (some 386) (.node (some 404) .nil .nil) .nil) (.node (some 288) .nil .nil)) (.node (some 1)
  (.node (some 361) .nil .nil) (.node (some 516) .nil .nil)))))) (.node (some 333) (.node (some
  397) (.node (some 244) (.node (some 0) (.node (some 1) (.node (some 274) (.node (some 43) .nil
  .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 388) (.node (some 242) (.node (some 500)
  .nil .nil) .nil) (.node (some 384) .nil .nil))) (.node (some 36) (.node (some 1) (.node (some
  154) (.node (some 244) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 299) (.node
  (some 34) .nil .nil) (.node (some 155) .nil .nil)))) (.node (some 372) (.node (some 324)
  (.node (some 309) (.node (some 402) (.node (some 116) .nil .nil) .nil) (.node (some 304) .nil
  .nil)) (.node (some 1) (.node (some 371) .nil .nil) (.node (some 1) .nil .nil))) (.node (some
  333) (.node (some 260) (.node (some 354) (.node (some 372) .nil .nil) .nil) (.node (some 256)
  .nil .nil)) (.node (some 438) (.node (some 329) .nil .nil) (.node (some 484) .nil .nil)))))
  (.node (some 1) (.node (some 309) (.node (some 260) (.node (some 244) (.node (some 338) (.node
  (some 52) .nil .nil) .nil) (.node (some 240) .nil .nil)) (.node (some 36) (.node (some 306)
  (.node (some 565) .nil .nil) .nil) (.node (some 1) .nil .nil))) (.node (some 269) (.node (some
  0) (.node (some 290) (.node (some 309) .nil .nil) .nil) (.node (some 44) .nil .nil)) (.node
  (some 363) (.node (some 265) .nil .nil) (.node (some 24) .nil .nil)))) (.node (some 1) (.node
  (some 388) (.node (some 372) (.node (some 1) (.node (some 180) .nil .nil) .nil) (.node (some
  368) .nil .nil)) (.node (some 235) (.node (some 1) .nil .nil) (.node (some 91) .nil .nil)))
  (.node (some 397) (.node (some 324) (.node (some 418) (.node (some 436) .nil .nil) .nil)
  (.node (some 320) .nil .nil)) (.node (some 141) (.node (some 394) .nil .nil) (.node (some 548)
  .nil .nil))))))))) (.node (some 1) (.node (some 233) (.node (some 249) (.node (some 281)
  (.node (some 345) (.node (some 1) (.node (some 126) (.node (some 409) (.node (some 152) (.node
  (some 560) .nil .nil) .nil) (.node (some 405) .nil .nil)) (.node (some 336) (.node (some 429)
  (.node (some 448) .nil .nil) .nil) (.node (some 332) .nil .nil))) (.node (some 400) (.node
  (some 384) (.node (some 1) (.node (some 192) .nil .nil) .nil) (.node (some 380) .nil .nil))
  (.node (some 247) (.node (some 42) .nil .nil) (.node (some 36) .nil .nil)))) (.node (some 320)
  (.node (some 272) (.node (some 256) (.node (some 350) (.node (some 64) .nil .nil) .nil) (.node
  (some 252) .nil .nil)) (.node (some 0) (.node (some 318) (.node (some 576) .nil .nil) .nil)
  (.node (some 43) .nil .nil))) (.node (some 281) (.node (some 136) (.node (some 302) (.node
  (some 320) .nil .nil) .nil) (.node (some 132) .nil .nil)) (.node (some 375) (.node (some 277)
  .nil .nil) (.node (some 14) .nil .nil))))) (.node (some 409) (.node (some 256) (.node (some
  136) (.node (some 1) (.node (some 286) (.node (some 1) .nil .nil) .nil) (.node (some 165) .nil
  .nil)) (.node (some 400) (.node (some 254) (.node (some 512) .nil .nil) .nil) (.node (some
  396) .nil .nil))) (.node (some 0) (.node (some 126) (.node (some 238) (.node (some 256) .nil
  .nil) .nil) (.node (some 122) .nil .nil)) (.node (some 311) (.node (some 46) .nil .nil) (.node
  (some 133) .nil .nil)))) (.node (some 384) (.node (some 336) (.node (some 320) (.node (some
  414) (.node (some 128) .nil .nil) .nil) (.node (some 316) .nil .nil)) (.node (some 39) (.node
  (some 382) .nil .nil) (.node (some 44) .nil .nil))) (.node (some 345) (.node (some 272) (.node
  (some 366) (.node (some 384) .nil .nil) .nil) (.node (some 268) .nil .nil)) (.node (some 121)
  (.node (some 341) .nil .nil) (.node (some 496) .nil .nil)))))) (.node (some 313) (.node (some
  377) (.node (some 154) (.node (some 1) (.node (some 123) (.node (some 254) (.node (some 592)
  .nil .nil) .nil) (.node (some 119) .nil .nil)) (.node (some 368) (.node (some 46) (.node (some
  480) .nil .nil) .nil) (.node (some 364) .nil .nil))) (.node (some 431) (.node (some 416)
  (.node (some 134) (.node (some 224) .nil .nil) .nil) (.node (some 412) .nil .nil)) (.node
  (some 279) (.node (some 46) .nil .nil) (.node (some 135) .nil .nil)))) (.node (some 352)
  (.node (some 304) (.node (some 288) (.node (some 382) (.node (some 96) .nil .nil) .nil) (.node
  (some 284) .nil .nil)) (.node (some 0) (.node (some 350) .nil .nil) (.node (some 33) .nil
  .nil))) (.node (some 313) (.node (some 240) (.node (some 334) (.node (some 352) .nil .nil)
  .nil) (.node (some 236) .nil .nil)) (.node (some 407) (.node (some 309) .nil .nil) (.node
  (some 464) .nil .nil))))) (.node (some 123) (.node (some 288) (.node (some 240) (.node (some
  154) (.node (some 318) (.node (some 32) .nil .nil) .nil) (.node (some 150) .nil .nil)) (.node
  (some 431) (.node (some 286) (.node (some 544) .nil .nil) .nil) (.node (some 427) .nil .nil)))
  (.node (some 249) (.node (some 1) (.node (some 270) (.node (some 288) .nil .nil) .nil) (.node
  (some 597) .nil .nil)) (.node (some 343) (.node (some 245) .nil .nil) (.node (some 1) .nil
  .nil)))) (.node (some 416) (.node (some 368) (.node (some 352) (.node (some 124) (.node (some
  160) .nil .nil) .nil) (.node (some 348) .nil .nil)) (.node (some 150) (.node (some 414) .nil
  .nil) (.node (some 71) .nil .nil))) (.node (some 377) (.node (some 304) (.node (some 398)
  (.node (some 416) .nil .nil) .nil) (.node (some 300) .nil .nil)) (.node (some 597) (.node
  (some 373) .nil .nil) (.node (some 528) .nil .nil))))))) (.node (some 265) (.node (some 297)
  (.node (some 361) (.node (some 138) (.node (some 1) (.node (some 424) (.node (some 238) (.node
  (some 576) .nil .nil) .nil) (.node (some 421) .nil .nil)) (.node (some 352) (.node (some 1)
  (.node (some 464) .nil .nil) .nil) (.node (some 348) .nil .nil))) (.node (some 416) (.node
  (some 400) (.node (some 42) (.node (some 209) .nil .nil) .nil) (.node (some 396) .nil .nil))
  (.node (some 263) (.node (some 597) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 336)
  (.node (some 288) (.node (some 272) (.node (some 366) (.node (some 80) .nil .nil) .nil) (.node
  (some 268) .nil .nil)) (.node (some 122) (.node (some 334) (.node (some 592) .nil .nil) .nil)
  (.node (some 38) .nil .nil))) (.node (some 297) (.node (some 152) (.node (some 318) (.node
  (some 336) .nil .nil) .nil) (.node (some 148) .nil .nil)) (.node (some 391) (.node (some 293)
  .nil .nil) (.node (some 448) .nil .nil))))) (.node (some 424) (.node (some 272) (.node (some
  152) (.node (some 138) (.node (some 302) (.node (some 16) .nil .nil) .nil) (.node (some 134)
  .nil .nil)) (.node (some 416) (.node (some 270) (.node (some 528) .nil .nil) .nil) (.node
  (some 412) .nil .nil))) (.node (some 233) (.node (some 1) (.node (some 254) (.node (some 272)
  .nil .nil) .nil) (.node (some 0) .nil .nil)) (.node (some 327) (.node (some 1) .nil .nil)
  (.node (some 149) .nil .nil)))) (.node (some 400) (.node (some 352) (.node (some 336) (.node
  (some 597) (.node (some 144) .nil .nil) .nil) (.node (some 332) .nil .nil)) (.node (some 134)
  (.node (some 398) .nil .nil) (.node (some 55) .nil .nil))) (.node (some 361) (.node (some 288)
  (.node (some 382) (.node (some 400) .nil .nil) .nil) (.node (some 284) .nil .nil)) (.node
  (some 597) (.node (some 357) .nil .nil) (.node (some 512) .nil .nil)))))) (.node (some 329)
  (.node (some 394) (.node (some 240) (.node (some 44) (.node (some 1) (.node (some 270) (.node
  (some 39) .nil .nil) .nil) (.node (some 113) .nil .nil)) (.node (some 384) (.node (some 238)
  (.node (some 496) .nil .nil) .nil) (.node (some 380) .nil .nil))) (.node (some 1) (.node (some
  1) (.node (some 150) (.node (some 240) .nil .nil) .nil) (.node (some 439) .nil .nil)) (.node
  (some 296) (.node (some 597) .nil .nil) (.node (some 151) .nil .nil)))) (.node (some 368)
  (.node (some 320) (.node (some 304) (.node (some 398) (.node (some 112) .nil .nil) .nil)
  (.node (some 300) .nil .nil)) (.node (some 0) (.node (some 366) .nil .nil) (.node (some 1)
  .nil .nil))) (.node (some 329) (.node (some 256) (.node (some 350) (.node (some 368) .nil
  .nil) .nil) (.node (some 252) .nil .nil)) (.node (some 423) (.node (some 325) .nil .nil)
  (.node (some 480) .nil .nil))))) (.node (some 1) (.node (some 304) (.node (some 256) (.node
  (some 240) (.node (some 334) (.node (some 48) .nil .nil) .nil) (.node (some 236) .nil .nil))
  (.node (some 1) (.node (some 302) (.node (some 560) .nil .nil) .nil) (.node (some 1) .nil
  .nil))) (.node (some 265) (.node (some 44) (.node (some 286) (.node (some 304) .nil .nil)
  .nil) (.node (some 40) .nil .nil)) (.node (some 359) (.node (some 261) .nil .nil) (.node (some
  20) .nil .nil)))) (.node (some 1) (.node (some 384) (.node (some 368) (.node (some 1) (.node
  (some 176) .nil .nil) .nil) (.node (some 364) .nil .nil)) (.node (some 1) (.node (some 597)
  .nil .nil) (.node (some 87) .nil .nil))) (.node (some 394) (.node (some 320) (.node (some 414)
  (.node (some 432) .nil .nil) .nil) (.node (some 316) .nil .nil)) (.node (some 136) (.node
  (some 389) .nil .nil) (.node (some 544) .nil .nil)))))))) (.node (some 241) (.node (some 257)
  (.node (some 289) (.node (some 353) (.node (some 130) (.node (some 112) (.node (some 417)
  (.node (some 1) (.node (some 568) .nil .nil) .nil) (.node (some 413) .nil .nil)) (.node (some
  344) (.node (some 437) (.node (some 456) .nil .nil) .nil) (.node (some 340) .nil .nil)))
  (.node (some 411) (.node (some 392) (.node (some 34) (.node (some 200) .nil .nil) .nil) (.node
  (some 388) .nil .nil)) (.node (some 255) (.node (some 1) .nil .nil) (.node (some 44) .nil
  .nil)))) (.node (some 329) (.node (some 280) (.node (some 264) (.node (some 358) (.node (some
  72) .nil .nil) .nil) (.node (some 260) .nil .nil)) (.node (some 1) (.node (some 326) (.node
  (some 584) .nil .nil) .nil) (.node (some 1) .nil .nil))) (.node (some 289) (.node (some 144)
  (.node (some 310) (.node (some 329) .nil .nil) .nil) (.node (some 141) .nil .nil)) (.node
  (some 383) (.node (some 285) .nil .nil) (.node (some 1) .nil .nil))))) (.node (some 417)
  (.node (some 264) (.node (some 144) (.node (some 130) (.node (some 294) (.node (some 8) .nil
  .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 411) (.node (some 262) (.node (some 520)
  .nil .nil) .nil) (.node (some 404) .nil .nil))) (.node (some 1) (.node (some 112) (.node (some
  246) (.node (some 264) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 319) (.node
  (some 1) .nil .nil) (.node (some 141) .nil .nil)))) (.node (some 392) (.node (some 344) (.node
  (some 329) (.node (some 422) (.node (some 136) .nil .nil) .nil) (.node (some 324) .nil .nil))
  (.node (some 597) (.node (some 390) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 353)
  (.node (some 280) (.node (some 374) (.node (some 392) .nil .nil) .nil) (.node (some 276) .nil
  .nil)) (.node (some 0) (.node (some 349) .nil .nil) (.node (some 504) .nil .nil)))))) (.node
  (some 321) (.node (some 385) (.node (some 1) (.node (some 36) (.node (some 109) (.node (some
  262) (.node (some 1) .nil .nil) .nil) (.node (some 127) .nil .nil)) (.node (some 376) (.node
  (some 1) (.node (some 488) .nil .nil) .nil) (.node (some 372) .nil .nil))) (.node (some 439)
  (.node (some 424) (.node (some 142) (.node (some 232) .nil .nil) .nil) (.node (some 420) .nil
  .nil)) (.node (some 287) (.node (some 24) .nil .nil) (.node (some 143) .nil .nil)))) (.node
  (some 360) (.node (some 312) (.node (some 296) (.node (some 390) (.node (some 104) .nil .nil)
  .nil) (.node (some 292) .nil .nil)) (.node (some 160) (.node (some 358) .nil .nil) (.node
  (some 41) .nil .nil))) (.node (some 321) (.node (some 248) (.node (some 342) (.node (some 360)
  .nil .nil) .nil) (.node (some 244) .nil .nil)) (.node (some 415) (.node (some 317) .nil .nil)
  (.node (some 473) .nil .nil))))) (.node (some 109) (.node (some 296) (.node (some 248) (.node
  (some 1) (.node (some 326) (.node (some 40) .nil .nil) .nil) (.node (some 0) .nil .nil))
  (.node (some 439) (.node (some 294) (.node (some 552) .nil .nil) .nil) (.node (some 435) .nil
  .nil))) (.node (some 257) (.node (some 36) (.node (some 278) (.node (some 296) .nil .nil)
  .nil) (.node (some 1) .nil .nil)) (.node (some 351) (.node (some 253) .nil .nil) (.node (some
  1) .nil .nil)))) (.node (some 424) (.node (some 376) (.node (some 360) (.node (some 110)
  (.node (some 168) .nil .nil) .nil) (.node (some 356) .nil .nil)) (.node (some 0) (.node (some
  422) .nil .nil) (.node (some 79) .nil .nil))) (.node (some 385) (.node (some 312) (.node (some
  406) (.node (some 424) .nil .nil) .nil) (.node (some 309) .nil .nil)) (.node (some 1) (.node
  (some 381) .nil .nil) (.node (some 536) .nil .nil))))))) (.node (some 273) (.node (some 305)
  (.node (some 369) (.node (some 146) (.node (some 163) (.node (some 1) (.node (some 246) (.node
  (some 584) .nil .nil) .nil) (.node (some 440) .nil .nil)) (.node (some 360) (.node (some 38)
  (.node (some 473) .nil .nil) .nil) (.node (some 356) .nil .nil))) (.node (some 424) (.node
  (some 411) (.node (some 1) (.node (some 216) .nil .nil) .nil) (.node (some 404) .nil .nil))
  (.node (some 271) (.node (some 38) .nil .nil) (.node (some 0) .nil .nil)))) (.node (some 344)
  (.node (some 296) (.node (some 280) (.node (some 374) (.node (some 88) .nil .nil) .nil) (.node
  (some 276) .nil .nil)) (.node (some 1) (.node (some 342) .nil .nil) (.node (some 46) .nil
  .nil))) (.node (some 305) (.node (some 1) (.node (some 326) (.node (some 344) .nil .nil) .nil)
  (.node (some 156) .nil .nil)) (.node (some 399) (.node (some 301) .nil .nil) (.node (some 456)
  .nil .nil))))) (.node (some 1) (.node (some 280) (.node (some 1) (.node (some 146) (.node
  (some 310) (.node (some 24) .nil .nil) .nil) (.node (some 142) .nil .nil)) (.node (some 424)
  (.node (some 278) (.node (some 536) .nil .nil) .nil) (.node (some 420) .nil .nil))) (.node
  (some 241) (.node (some 163) (.node (some 262) (.node (some 280) .nil .nil) .nil) (.node (some
  159) .nil .nil)) (.node (some 335) (.node (some 237) .nil .nil) (.node (some 597) .nil
  .nil)))) (.node (some 411) (.node (some 360) (.node (some 344) (.node (some 116) (.node (some
  152) .nil .nil) .nil) (.node (some 340) .nil .nil)) (.node (some 142) (.node (some 406) .nil
  .nil) (.node (some 63) .nil .nil))) (.node (some 369) (.node (some 296) (.node (some 390)
  (.node (some 411) .nil .nil) .nil) (.node (some 292) .nil .nil)) (.node (some 159) (.node
  (some 365) .nil .nil) (.node (some 520) .nil .nil)))))) (.node (some 337) (.node (some 401)
  (.node (some 248) (.node (some 1) (.node (some 161) (.node (some 278) (.node (some 597) .nil
  .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 392) (.node (some 246) (.node (some 504)
  .nil .nil) .nil) (.node (some 388) .nil .nil))) (.node (some 40) (.node (some 118) (.node
  (some 0) (.node (some 248) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 303)
  (.node (some 38) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 376) (.node (some 329)
  (.node (some 312) (.node (some 406) (.node (some 120) .nil .nil) .nil) (.node (some 309) .nil
  .nil)) (.node (some 1) (.node (some 374) .nil .nil) (.node (some 36) .nil .nil))) (.node (some
  337) (.node (some 264) (.node (some 358) (.node (some 376) .nil .nil) .nil) (.node (some 260)
  .nil .nil)) (.node (some 0) (.node (some 333) .nil .nil) (.node (some 488) .nil .nil)))))
  (.node (some 161) (.node (some 312) (.node (some 264) (.node (some 248) (.node (some 342)
  (.node (some 56) .nil .nil) .nil) (.node (some 244) .nil .nil)) (.node (some 40) (.node (some
  310) (.node (some 568) .nil .nil) .nil) (.node (some 35) .nil .nil))) (.node (some 273) (.node
  (some 1) (.node (some 294) (.node (some 312) .nil .nil) .nil) (.node (some 0) .nil .nil))
  (.node (some 367) (.node (some 269) .nil .nil) (.node (some 28) .nil .nil)))) (.node (some
  118) (.node (some 392) (.node (some 376) (.node (some 161) (.node (some 184) .nil .nil) .nil)
  (.node (some 372) .nil .nil)) (.node (some 239) (.node (some 34) .nil .nil) (.node (some 597)
  .nil .nil))) (.node (some 401) (.node (some 329) (.node (some 422) (.node (some 440) .nil
  .nil) .nil) (.node (some 324) .nil .nil)) (.node (some 144) (.node (some 397) .nil .nil)
  (.node (some 552) .nil .nil)))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node
  (some 247) (.node (some 279) (.node (some 343) (.node (some 597) (.node (some 124) (.node
  (some 407) (.node (some 150) (.node (some 558) .nil .nil) .nil) (.node (some 403) .nil .nil))
  (.node (some 334) (.node (some 427) (.node (some 446) .nil .nil) .nil) (.node (some 330) .nil
  .nil))) (.node (some 398) (.node (some 382) (.node (some 597) (.node (some 190) .nil .nil)
  .nil) (.node (some 378) .nil .nil)) (.node (some 245) (.node (some 40) .nil .nil) (.node (some
  34) .nil .nil)))) (.node (some 318) (.node (some 270) (.node (some 254) (.node (some 348)
  (.node (some 62) .nil .nil) .nil) (.node (some 250) .nil .nil)) (.node (some 46) (.node (some
  316) (.node (some 574) .nil .nil) .nil) (.node (some 41) .nil .nil))) (.node (some 279) (.node
  (some 134) (.node (some 300) (.node (some 318) .nil .nil) .nil) (.node (some 130) .nil .nil))
  (.node (some 373) (.node (some 275) .nil .nil) (.node (some 1) .nil .nil))))) (.node (some
  407) (.node (some 254) (.node (some 134) (.node (some 597) (.node (some 284) (.node (some 1)
  .nil .nil) .nil) (.node (some 163) .nil .nil)) (.node (some 398) (.node (some 252) (.node
  (some 510) .nil .nil) .nil) (.node (some 394) .nil .nil))) (.node (some 46) (.node (some 124)
  (.node (some 236) (.node (some 254) .nil .nil) .nil) (.node (some 120) .nil .nil)) (.node
  (some 309) (.node (some 44) .nil .nil) (.node (some 131) .nil .nil)))) (.node (some 382)
  (.node (some 334) (.node (some 318) (.node (some 412) (.node (some 126) .nil .nil) .nil)
  (.node (some 314) .nil .nil)) (.node (some 37) (.node (some 380) .nil .nil) (.node (some 42)
  .nil .nil))) (.node (some 343) (.node (some 270) (.node (some 364) (.node (some 382) .nil
  .nil) .nil) (.node (some 266) .nil .nil)) (.node (some 119) (.node (some 339) .nil .nil)
  (.node (some 494) .nil .nil)))))) (.node (some 311) (.node (some 375) (.node (some 152) (.node
  (some 1) (.node (some 121) (.node (some 252) (.node (some 590) .nil .nil) .nil) (.node (some
  117) .nil .nil)) (.node (some 366) (.node (some 44) (.node (some 478) .nil .nil) .nil) (.node
  (some 362) .nil .nil))) (.node (some 429) (.node (some 414) (.node (some 132) (.node (some
  222) .nil .nil) .nil) (.node (some 411) .nil .nil)) (.node (some 277) (.node (some 44) .nil
  .nil) (.node (some 133) .nil .nil)))) (.node (some 350) (.node (some 302) (.node (some 286)
  (.node (some 380) (.node (some 94) .nil .nil) .nil) (.node (some 283) .nil .nil)) (.node (some
  114) (.node (some 348) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 311) (.node (some
  238) (.node (some 332) (.node (some 350) .nil .nil) .nil) (.node (some 234) .nil .nil)) (.node
  (some 405) (.node (some 307) .nil .nil) (.node (some 462) .nil .nil))))) (.node (some 121)
  (.node (some 286) (.node (some 238) (.node (some 152) (.node (some 316) (.node (some 30) .nil
  .nil) .nil) (.node (some 148) .nil .nil)) (.node (some 429) (.node (some 284) (.node (some
  542) .nil .nil) .nil) (.node (some 425) .nil .nil))) (.node (some 247) (.node (some 1) (.node
  (some 268) (.node (some 286) .nil .nil) .nil) (.node (some 165) .nil .nil)) (.node (some 341)
  (.node (some 243) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 414) (.node (some 366)
  (.node (some 350) (.node (some 122) (.node (some 158) .nil .nil) .nil) (.node (some 346) .nil
  .nil)) (.node (some 148) (.node (some 412) .nil .nil) (.node (some 69) .nil .nil))) (.node
  (some 375) (.node (some 302) (.node (some 396) (.node (some 414) .nil .nil) .nil) (.node (some
  298) .nil .nil)) (.node (some 165) (.node (some 371) .nil .nil) (.node (some 526) .nil
  .nil))))))) (.node (some 263) (.node (some 296) (.node (some 359) (.node (some 136) (.node
  (some 1) (.node (some 423) (.node (some 236) (.node (some 574) .nil .nil) .nil) (.node (some
  419) .nil .nil)) (.node (some 350) (.node (some 1) (.node (some 462) .nil .nil) .nil) (.node
  (some 346) .nil .nil))) (.node (some 414) (.node (some 398) (.node (some 40) (.node (some 206)
  .nil .nil) .nil) (.node (some 394) .nil .nil)) (.node (some 261) (.node (some 17) .nil .nil)
  (.node (some 1) .nil .nil)))) (.node (some 334) (.node (some 286) (.node (some 270) (.node
  (some 364) (.node (some 78) .nil .nil) .nil) (.node (some 266) .nil .nil)) (.node (some 120)
  (.node (some 332) (.node (some 590) .nil .nil) .nil) (.node (some 36) .nil .nil))) (.node
  (some 296) (.node (some 150) (.node (some 316) (.node (some 334) .nil .nil) .nil) (.node (some
  146) .nil .nil)) (.node (some 389) (.node (some 291) .nil .nil) (.node (some 446) .nil
  .nil))))) (.node (some 423) (.node (some 270) (.node (some 150) (.node (some 136) (.node (some
  300) (.node (some 14) .nil .nil) .nil) (.node (some 132) .nil .nil)) (.node (some 414) (.node
  (some 268) (.node (some 526) .nil .nil) .nil) (.node (some 411) .nil .nil))) (.node (some 1)
  (.node (some 1) (.node (some 252) (.node (some 270) .nil .nil) .nil) (.node (some 114) .nil
  .nil)) (.node (some 325) (.node (some 1) .nil .nil) (.node (some 147) .nil .nil)))) (.node
  (some 398) (.node (some 350) (.node (some 334) (.node (some 439) (.node (some 142) .nil .nil)
  .nil) (.node (some 330) .nil .nil)) (.node (some 132) (.node (some 396) .nil .nil) (.node
  (some 53) .nil .nil))) (.node (some 359) (.node (some 286) (.node (some 380) (.node (some 398)
  .nil .nil) .nil) (.node (some 283) .nil .nil)) (.node (some 113) (.node (some 355) .nil .nil)
  (.node (some 510) .nil .nil)))))) (.node (some 327) (.node (some 391) (.node (some 238) (.node
  (some 42) (.node (some 597) (.node (some 268) (.node (some 37) .nil .nil) .nil) (.node (some
  111) .nil .nil)) (.node (some 382) (.node (some 236) (.node (some 494) .nil .nil) .nil) (.node
  (some 378) .nil .nil))) (.node (some 1) (.node (some 597) (.node (some 148) (.node (some 238)
  .nil .nil) .nil) (.node (some 437) .nil .nil)) (.node (some 293) (.node (some 30) .nil .nil)
  (.node (some 149) .nil .nil)))) (.node (some 366) (.node (some 318) (.node (some 302) (.node
  (some 396) (.node (some 110) .nil .nil) .nil) (.node (some 298) .nil .nil)) (.node (some 166)
  (.node (some 364) .nil .nil) (.node (some 597) .nil .nil))) (.node (some 327) (.node (some
  254) (.node (some 348) (.node (some 366) .nil .nil) .nil) (.node (some 250) .nil .nil)) (.node
  (some 421) (.node (some 324) .nil .nil) (.node (some 478) .nil .nil))))) (.node (some 597)
  (.node (some 302) (.node (some 254) (.node (some 238) (.node (some 332) (.node (some 46) .nil
  .nil) .nil) (.node (some 234) .nil .nil)) (.node (some 1) (.node (some 300) (.node (some 558)
  .nil .nil) .nil) (.node (some 597) .nil .nil))) (.node (some 263) (.node (some 42) (.node
  (some 284) (.node (some 302) .nil .nil) .nil) (.node (some 38) .nil .nil)) (.node (some 357)
  (.node (some 259) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 597) (.node (some 382)
  (.node (some 366) (.node (some 0) (.node (some 174) .nil .nil) .nil) (.node (some 362) .nil
  .nil)) (.node (some 1) (.node (some 439) .nil .nil) (.node (some 85) .nil .nil))) (.node (some
  391) (.node (some 318) (.node (some 412) (.node (some 430) .nil .nil) .nil) (.node (some 314)
  .nil .nil)) (.node (some 134) (.node (some 387) .nil .nil) (.node (some 542) .nil .nil))))))))
  (.node (some 239) (.node (some 255) (.node (some 287) (.node (some 351) (.node (some 1) (.node
  (some 110) (.node (some 415) (.node (some 0) (.node (some 566) .nil .nil) .nil) (.node (some
  411) .nil .nil)) (.node (some 342) (.node (some 435) (.node (some 454) .nil .nil) .nil) (.node
  (some 338) .nil .nil))) (.node (some 406) (.node (some 390) (.node (some 1) (.node (some 198)
  .nil .nil) .nil) (.node (some 386) .nil .nil)) (.node (some 253) (.node (some 0) .nil .nil)
  (.node (some 42) .nil .nil)))) (.node (some 326) (.node (some 278) (.node (some 262) (.node
  (some 356) (.node (some 70) .nil .nil) .nil) (.node (some 258) .nil .nil)) (.node (some 1)
  (.node (some 324) (.node (some 582) .nil .nil) .nil) (.node (some 1) .nil .nil))) (.node (some
  287) (.node (some 142) (.node (some 309) (.node (some 326) .nil .nil) .nil) (.node (some 138)
  .nil .nil)) (.node (some 381) (.node (some 283) .nil .nil) (.node (some 0) .nil .nil)))))
  (.node (some 415) (.node (some 262) (.node (some 142) (.node (some 1) (.node (some 292) (.node
  (some 6) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 406) (.node (some 260)
  (.node (some 518) .nil .nil) .nil) (.node (some 402) .nil .nil))) (.node (some 1) (.node (some
  110) (.node (some 244) (.node (some 262) .nil .nil) .nil) (.node (some 597) .nil .nil)) (.node
  (some 317) (.node (some 1) .nil .nil) (.node (some 139) .nil .nil)))) (.node (some 390) (.node
  (some 342) (.node (some 326) (.node (some 420) (.node (some 134) .nil .nil) .nil) (.node (some
  322) .nil .nil)) (.node (some 45) (.node (some 388) .nil .nil) (.node (some 1) .nil .nil)))
  (.node (some 351) (.node (some 278) (.node (some 372) (.node (some 390) .nil .nil) .nil)
  (.node (some 274) .nil .nil)) (.node (some 127) (.node (some 347) .nil .nil) (.node (some 502)
  .nil .nil)))))) (.node (some 319) (.node (some 383) (.node (some 1) (.node (some 34) (.node
  (some 0) (.node (some 260) (.node (some 0) .nil .nil) .nil) (.node (some 125) .nil .nil))
  (.node (some 374) (.node (some 1) (.node (some 486) .nil .nil) .nil) (.node (some 371) .nil
  .nil))) (.node (some 437) (.node (some 422) (.node (some 141) (.node (some 230) .nil .nil)
  .nil) (.node (some 418) .nil .nil)) (.node (some 285) (.node (some 22) .nil .nil) (.node (some
  141) .nil .nil)))) (.node (some 358) (.node (some 310) (.node (some 294) (.node (some 388)
  (.node (some 102) .nil .nil) .nil) (.node (some 290) .nil .nil)) (.node (some 158) (.node
  (some 356) .nil .nil) (.node (some 39) .nil .nil))) (.node (some 319) (.node (some 246) (.node
  (some 340) (.node (some 358) .nil .nil) .nil) (.node (some 242) .nil .nil)) (.node (some 413)
  (.node (some 315) .nil .nil) (.node (some 470) .nil .nil))))) (.node (some 0) (.node (some
  294) (.node (some 246) (.node (some 1) (.node (some 324) (.node (some 38) .nil .nil) .nil)
  (.node (some 156) .nil .nil)) (.node (some 437) (.node (some 292) (.node (some 551) .nil .nil)
  .nil) (.node (some 433) .nil .nil))) (.node (some 255) (.node (some 34) (.node (some 276)
  (.node (some 294) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 349) (.node (some
  251) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 422) (.node (some 374) (.node (some
  358) (.node (some 1) (.node (some 166) .nil .nil) .nil) (.node (some 354) .nil .nil)) (.node
  (some 156) (.node (some 420) .nil .nil) (.node (some 77) .nil .nil))) (.node (some 383) (.node
  (some 310) (.node (some 404) (.node (some 422) .nil .nil) .nil) (.node (some 306) .nil .nil))
  (.node (some 1) (.node (some 379) .nil .nil) (.node (some 534) .nil .nil))))))) (.node (some
  271) (.node (some 303) (.node (some 367) (.node (some 144) (.node (some 161) (.node (some 0)
  (.node (some 244) (.node (some 582) .nil .nil) .nil) (.node (some 438) .nil .nil)) (.node
  (some 358) (.node (some 36) (.node (some 470) .nil .nil) .nil) (.node (some 354) .nil .nil)))
  (.node (some 422) (.node (some 406) (.node (some 0) (.node (some 214) .nil .nil) .nil) (.node
  (some 402) .nil .nil)) (.node (some 269) (.node (some 36) .nil .nil) (.node (some 114) .nil
  .nil)))) (.node (some 342) (.node (some 294) (.node (some 278) (.node (some 372) (.node (some
  86) .nil .nil) .nil) (.node (some 274) .nil .nil)) (.node (some 597) (.node (some 340) .nil
  .nil) (.node (some 44) .nil .nil))) (.node (some 303) (.node (some 0) (.node (some 324) (.node
  (some 342) .nil .nil) .nil) (.node (some 154) .nil .nil)) (.node (some 397) (.node (some 299)
  .nil .nil) (.node (some 454) .nil .nil))))) (.node (some 0) (.node (some 278) (.node (some 0)
  (.node (some 144) (.node (some 309) (.node (some 22) .nil .nil) .nil) (.node (some 141) .nil
  .nil)) (.node (some 422) (.node (some 276) (.node (some 534) .nil .nil) .nil) (.node (some
  418) .nil .nil))) (.node (some 239) (.node (some 161) (.node (some 260) (.node (some 278) .nil
  .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 333) (.node (some 235) .nil .nil) (.node
  (some 155) .nil .nil)))) (.node (some 406) (.node (some 358) (.node (some 342) (.node (some 1)
  (.node (some 150) .nil .nil) .nil) (.node (some 338) .nil .nil)) (.node (some 141) (.node
  (some 404) .nil .nil) (.node (some 61) .nil .nil))) (.node (some 367) (.node (some 294) (.node
  (some 388) (.node (some 406) .nil .nil) .nil) (.node (some 290) .nil .nil)) (.node (some 1)
  (.node (some 363) .nil .nil) (.node (some 518) .nil .nil)))))) (.node (some 335) (.node (some
  399) (.node (some 246) (.node (some 1) (.node (some 159) (.node (some 276) (.node (some 45)
  .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 390) (.node (some 244) (.node (some
  502) .nil .nil) .nil) (.node (some 386) .nil .nil))) (.node (some 38) (.node (some 116) (.node
  (some 156) (.node (some 246) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 301)
  (.node (some 36) .nil .nil) (.node (some 597) .nil .nil)))) (.node (some 374) (.node (some
  326) (.node (some 310) (.node (some 404) (.node (some 118) .nil .nil) .nil) (.node (some 306)
  .nil .nil)) (.node (some 1) (.node (some 372) .nil .nil) (.node (some 34) .nil .nil))) (.node
  (some 335) (.node (some 262) (.node (some 356) (.node (some 374) .nil .nil) .nil) (.node (some
  258) .nil .nil)) (.node (some 440) (.node (some 331) .nil .nil) (.node (some 486) .nil
  .nil))))) (.node (some 159) (.node (some 310) (.node (some 262) (.node (some 246) (.node (some
  340) (.node (some 54) .nil .nil) .nil) (.node (some 242) .nil .nil)) (.node (some 38) (.node
  (some 309) (.node (some 566) .nil .nil) .nil) (.node (some 33) .nil .nil))) (.node (some 271)
  (.node (some 1) (.node (some 292) (.node (some 310) .nil .nil) .nil) (.node (some 46) .nil
  .nil)) (.node (some 365) (.node (some 267) .nil .nil) (.node (some 26) .nil .nil)))) (.node
  (some 116) (.node (some 390) (.node (some 374) (.node (some 159) (.node (some 182) .nil .nil)
  .nil) (.node (some 371) .nil .nil)) (.node (some 237) (.node (some 1) .nil .nil) (.node (some
  93) .nil .nil))) (.node (some 399) (.node (some 326) (.node (some 420) (.node (some 438) .nil
  .nil) .nil) (.node (some 322) .nil .nil)) (.node (some 142) (.node (some 395) .nil .nil)
  (.node (some 551) .nil .nil))))))))) (.node (some 1) (.node (some 235) (.node (some 251)
  (.node (some 283) (.node (some 347) (.node (some 1) (.node (some 597) (.node (some 411) (.node
  (some 154) (.node (some 562) .nil .nil) .nil) (.node (some 407) .nil .nil)) (.node (some 338)
  (.node (some 431) (.node (some 450) .nil .nil) .nil) (.node (some 334) .nil .nil))) (.node
  (some 402) (.node (some 386) (.node (some 1) (.node (some 194) .nil .nil) .nil) (.node (some
  382) .nil .nil)) (.node (some 249) (.node (some 44) .nil .nil) (.node (some 38) .nil .nil))))
  (.node (some 322) (.node (some 274) (.node (some 258) (.node (some 352) (.node (some 66) .nil
  .nil) .nil) (.node (some 254) .nil .nil)) (.node (some 1) (.node (some 320) (.node (some 578)
  .nil .nil) .nil) (.node (some 45) .nil .nil))) (.node (some 283) (.node (some 138) (.node
  (some 304) (.node (some 322) .nil .nil) .nil) (.node (some 134) .nil .nil)) (.node (some 377)
  (.node (some 279) .nil .nil) (.node (some 16) .nil .nil))))) (.node (some 411) (.node (some
  258) (.node (some 138) (.node (some 1) (.node (some 288) (.node (some 2) .nil .nil) .nil)
  (.node (some 597) .nil .nil)) (.node (some 402) (.node (some 256) (.node (some 515) .nil .nil)
  .nil) (.node (some 398) .nil .nil))) (.node (some 1) (.node (some 597) (.node (some 240)
  (.node (some 258) .nil .nil) .nil) (.node (some 124) .nil .nil)) (.node (some 313) (.node
  (some 0) .nil .nil) (.node (some 135) .nil .nil)))) (.node (some 386) (.node (some 338) (.node
  (some 322) (.node (some 416) (.node (some 130) .nil .nil) .nil) (.node (some 318) .nil .nil))
  (.node (some 41) (.node (some 384) .nil .nil) (.node (some 46) .nil .nil))) (.node (some 347)
  (.node (some 274) (.node (some 368) (.node (some 386) .nil .nil) .nil) (.node (some 270) .nil
  .nil)) (.node (some 123) (.node (some 343) .nil .nil) (.node (some 498) .nil .nil)))))) (.node
  (some 315) (.node (some 379) (.node (some 156) (.node (some 1) (.node (some 125) (.node (some
  256) (.node (some 594) .nil .nil) .nil) (.node (some 121) .nil .nil)) (.node (some 371) (.node
  (some 0) (.node (some 482) .nil .nil) .nil) (.node (some 366) .nil .nil))) (.node (some 433)
  (.node (some 418) (.node (some 136) (.node (some 226) .nil .nil) .nil) (.node (some 414) .nil
  .nil)) (.node (some 281) (.node (some 0) .nil .nil) (.node (some 137) .nil .nil)))) (.node
  (some 354) (.node (some 306) (.node (some 290) (.node (some 384) (.node (some 98) .nil .nil)
  .nil) (.node (some 286) .nil .nil)) (.node (some 1) (.node (some 352) .nil .nil) (.node (some
  35) .nil .nil))) (.node (some 315) (.node (some 242) (.node (some 336) (.node (some 354) .nil
  .nil) .nil) (.node (some 238) .nil .nil)) (.node (some 409) (.node (some 311) .nil .nil)
  (.node (some 466) .nil .nil))))) (.node (some 125) (.node (some 290) (.node (some 242) (.node
  (some 156) (.node (some 320) (.node (some 34) .nil .nil) .nil) (.node (some 152) .nil .nil))
  (.node (some 433) (.node (some 288) (.node (some 546) .nil .nil) .nil) (.node (some 429) .nil
  .nil))) (.node (some 251) (.node (some 1) (.node (some 272) (.node (some 290) .nil .nil) .nil)
  (.node (some 1) .nil .nil)) (.node (some 345) (.node (some 247) .nil .nil) (.node (some 1)
  .nil .nil)))) (.node (some 418) (.node (some 371) (.node (some 354) (.node (some 126) (.node
  (some 162) .nil .nil) .nil) (.node (some 350) .nil .nil)) (.node (some 152) (.node (some 416)
  .nil .nil) (.node (some 74) .nil .nil))) (.node (some 379) (.node (some 306) (.node (some 400)
  (.node (some 418) .nil .nil) .nil) (.node (some 302) .nil .nil)) (.node (some 1) (.node (some
  375) .nil .nil) (.node (some 530) .nil .nil))))))) (.node (some 267) (.node (some 299) (.node
  (some 363) (.node (some 141) (.node (some 1) (.node (some 438) (.node (some 240) (.node (some
  578) .nil .nil) .nil) (.node (some 423) .nil .nil)) (.node (some 354) (.node (some 1) (.node
  (some 466) .nil .nil) .nil) (.node (some 350) .nil .nil))) (.node (some 418) (.node (some 402)
  (.node (some 44) (.node (some 210) .nil .nil) .nil) (.node (some 398) .nil .nil)) (.node (some
  265) (.node (some 1) .nil .nil) (.node (some 110) .nil .nil)))) (.node (some 338) (.node (some
  290) (.node (some 274) (.node (some 368) (.node (some 82) .nil .nil) .nil) (.node (some 270)
  .nil .nil)) (.node (some 124) (.node (some 336) (.node (some 594) .nil .nil) .nil) (.node
  (some 40) .nil .nil))) (.node (some 299) (.node (some 154) (.node (some 320) (.node (some 338)
  .nil .nil) .nil) (.node (some 150) .nil .nil)) (.node (some 394) (.node (some 296) .nil .nil)
  (.node (some 450) .nil .nil))))) (.node (some 438) (.node (some 274) (.node (some 154) (.node
  (some 141) (.node (some 304) (.node (some 18) .nil .nil) .nil) (.node (some 136) .nil .nil))
  (.node (some 418) (.node (some 272) (.node (some 530) .nil .nil) .nil) (.node (some 414) .nil
  .nil))) (.node (some 235) (.node (some 1) (.node (some 256) (.node (some 274) .nil .nil) .nil)
  (.node (some 1) .nil .nil)) (.node (some 329) (.node (some 1) .nil .nil) (.node (some 151)
  .nil .nil)))) (.node (some 402) (.node (some 354) (.node (some 338) (.node (some 1) (.node
  (some 146) .nil .nil) .nil) (.node (some 334) .nil .nil)) (.node (some 136) (.node (some 400)
  .nil .nil) (.node (some 57) .nil .nil))) (.node (some 363) (.node (some 290) (.node (some 384)
  (.node (some 402) .nil .nil) .nil) (.node (some 286) .nil .nil)) (.node (some 1) (.node (some
  359) .nil .nil) (.node (some 515) .nil .nil)))))) (.node (some 331) (.node (some 395) (.node
  (some 242) (.node (some 46) (.node (some 1) (.node (some 272) (.node (some 41) .nil .nil)
  .nil) (.node (some 597) .nil .nil)) (.node (some 386) (.node (some 240) (.node (some 498) .nil
  .nil) .nil) (.node (some 382) .nil .nil))) (.node (some 34) (.node (some 1) (.node (some 152)
  (.node (some 242) .nil .nil) .nil) (.node (some 597) .nil .nil)) (.node (some 297) (.node
  (some 1) .nil .nil) (.node (some 153) .nil .nil)))) (.node (some 371) (.node (some 322) (.node
  (some 306) (.node (some 400) (.node (some 114) .nil .nil) .nil) (.node (some 302) .nil .nil))
  (.node (some 1) (.node (some 368) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 331)
  (.node (some 258) (.node (some 352) (.node (some 371) .nil .nil) .nil) (.node (some 254) .nil
  .nil)) (.node (some 424) (.node (some 327) .nil .nil) (.node (some 482) .nil .nil))))) (.node
  (some 1) (.node (some 306) (.node (some 258) (.node (some 242) (.node (some 336) (.node (some
  50) .nil .nil) .nil) (.node (some 238) .nil .nil)) (.node (some 34) (.node (some 304) (.node
  (some 562) .nil .nil) .nil) (.node (some 1) .nil .nil))) (.node (some 267) (.node (some 46)
  (.node (some 288) (.node (some 306) .nil .nil) .nil) (.node (some 42) .nil .nil)) (.node (some
  361) (.node (some 263) .nil .nil) (.node (some 22) .nil .nil)))) (.node (some 1) (.node (some
  386) (.node (some 371) (.node (some 1) (.node (some 179) .nil .nil) .nil) (.node (some 366)
  .nil .nil)) (.node (some 233) (.node (some 1) .nil .nil) (.node (some 90) .nil .nil))) (.node
  (some 395) (.node (some 322) (.node (some 416) (.node (some 434) .nil .nil) .nil) (.node (some
  318) .nil .nil)) (.node (some 138) (.node (some 391) .nil .nil) (.node (some 546) .nil
  .nil)))))))) (.node (some 243) (.node (some 259) (.node (some 291) (.node (some 355) (.node
  (some 132) (.node (some 114) (.node (some 419) (.node (some 1) (.node (some 570) .nil .nil)
  .nil) (.node (some 415) .nil .nil)) (.node (some 346) (.node (some 439) (.node (some 458) .nil
  .nil) .nil) (.node (some 342) .nil .nil))) (.node (some 411) (.node (some 394) (.node (some
  36) (.node (some 202) .nil .nil) .nil) (.node (some 390) .nil .nil)) (.node (some 257) (.node
  (some 13) .nil .nil) (.node (some 46) .nil .nil)))) (.node (some 330) (.node (some 283) (.node
  (some 266) (.node (some 360) (.node (some 74) .nil .nil) .nil) (.node (some 262) .nil .nil))
  (.node (some 116) (.node (some 329) (.node (some 586) .nil .nil) .nil) (.node (some 1) .nil
  .nil))) (.node (some 291) (.node (some 146) (.node (some 312) (.node (some 330) .nil .nil)
  .nil) (.node (some 142) .nil .nil)) (.node (some 385) (.node (some 287) .nil .nil) (.node
  (some 442) .nil .nil))))) (.node (some 419) (.node (some 266) (.node (some 146) (.node (some
  132) (.node (some 296) (.node (some 10) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node
  (some 411) (.node (some 264) (.node (some 522) .nil .nil) .nil) (.node (some 406) .nil .nil)))
  (.node (some 1) (.node (some 114) (.node (some 248) (.node (some 266) .nil .nil) .nil) (.node
  (some 110) .nil .nil)) (.node (some 321) (.node (some 1) .nil .nil) (.node (some 143) .nil
  .nil)))) (.node (some 394) (.node (some 346) (.node (some 330) (.node (some 424) (.node (some
  138) .nil .nil) .nil) (.node (some 326) .nil .nil)) (.node (some 1) (.node (some 392) .nil
  .nil) (.node (some 49) .nil .nil))) (.node (some 355) (.node (some 283) (.node (some 376)
  (.node (some 394) .nil .nil) .nil) (.node (some 278) .nil .nil)) (.node (some 109) (.node
  (some 351) .nil .nil) (.node (some 506) .nil .nil)))))) (.node (some 324) (.node (some 387)
  (.node (some 234) (.node (some 38) (.node (some 111) (.node (some 264) (.node (some 33) .nil
  .nil) .nil) (.node (some 0) .nil .nil)) (.node (some 378) (.node (some 1) (.node (some 490)
  .nil .nil) .nil) (.node (some 374) .nil .nil))) (.node (some 597) (.node (some 437) (.node
  (some 144) (.node (some 234) .nil .nil) .nil) (.node (some 422) .nil .nil)) (.node (some 289)
  (.node (some 26) .nil .nil) (.node (some 145) .nil .nil)))) (.node (some 362) (.node (some
  314) (.node (some 298) (.node (some 392) (.node (some 106) .nil .nil) .nil) (.node (some 294)
  .nil .nil)) (.node (some 162) (.node (some 360) .nil .nil) (.node (some 43) .nil .nil)))
  (.node (some 324) (.node (some 250) (.node (some 344) (.node (some 362) .nil .nil) .nil)
  (.node (some 246) .nil .nil)) (.node (some 417) (.node (some 319) .nil .nil) (.node (some 474)
  .nil .nil))))) (.node (some 111) (.node (some 298) (.node (some 250) (.node (some 234) (.node
  (some 329) (.node (some 42) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 597)
  (.node (some 296) (.node (some 554) .nil .nil) .nil) (.node (some 437) .nil .nil))) (.node
  (some 259) (.node (some 38) (.node (some 280) (.node (some 298) .nil .nil) .nil) (.node (some
  34) .nil .nil)) (.node (some 353) (.node (some 255) .nil .nil) (.node (some 1) .nil .nil))))
  (.node (some 437) (.node (some 378) (.node (some 362) (.node (some 112) (.node (some 170) .nil
  .nil) .nil) (.node (some 358) .nil .nil)) (.node (some 1) (.node (some 424) .nil .nil) (.node
  (some 81) .nil .nil))) (.node (some 387) (.node (some 314) (.node (some 411) (.node (some 426)
  .nil .nil) .nil) (.node (some 310) .nil .nil)) (.node (some 130) (.node (some 383) .nil .nil)
  (.node (some 538) .nil .nil))))))) (.node (some 275) (.node (some 307) (.node (some 371)
  (.node (some 148) (.node (some 165) (.node (some 117) (.node (some 248) (.node (some 586) .nil
  .nil) .nil) (.node (some 0) .nil .nil)) (.node (some 362) (.node (some 40) (.node (some 474)
  .nil .nil) .nil) (.node (some 358) .nil .nil))) (.node (some 425) (.node (some 411) (.node
  (some 1) (.node (some 218) .nil .nil) .nil) (.node (some 406) .nil .nil)) (.node (some 273)
  (.node (some 40) .nil .nil) (.node (some 129) .nil .nil)))) (.node (some 346) (.node (some
  298) (.node (some 283) (.node (some 376) (.node (some 90) .nil .nil) .nil) (.node (some 278)
  .nil .nil)) (.node (some 110) (.node (some 344) .nil .nil) (.node (some 0) .nil .nil))) (.node
  (some 307) (.node (some 234) (.node (some 329) (.node (some 346) .nil .nil) .nil) (.node (some
  0) .nil .nil)) (.node (some 401) (.node (some 303) .nil .nil) (.node (some 458) .nil .nil)))))
  (.node (some 117) (.node (some 283) (.node (some 234) (.node (some 148) (.node (some 312)
  (.node (some 26) .nil .nil) .nil) (.node (some 144) .nil .nil)) (.node (some 425) (.node (some
  280) (.node (some 538) .nil .nil) .nil) (.node (some 422) .nil .nil))) (.node (some 243)
  (.node (some 165) (.node (some 264) (.node (some 283) .nil .nil) .nil) (.node (some 161) .nil
  .nil)) (.node (some 337) (.node (some 239) .nil .nil) (.node (some 1) .nil .nil)))) (.node
  (some 411) (.node (some 362) (.node (some 346) (.node (some 118) (.node (some 154) .nil .nil)
  .nil) (.node (some 342) .nil .nil)) (.node (some 144) (.node (some 411) .nil .nil) (.node
  (some 65) .nil .nil))) (.node (some 371) (.node (some 298) (.node (some 392) (.node (some 411)
  .nil .nil) .nil) (.node (some 294) .nil .nil)) (.node (some 161) (.node (some 367) .nil .nil)
  (.node (some 522) .nil .nil)))))) (.node (some 339) (.node (some 403) (.node (some 250) (.node
  (some 130) (.node (some 163) (.node (some 280) (.node (some 1) .nil .nil) .nil) (.node (some
  159) .nil .nil)) (.node (some 394) (.node (some 248) (.node (some 506) .nil .nil) .nil) (.node
  (some 390) .nil .nil))) (.node (some 42) (.node (some 120) (.node (some 1) (.node (some 250)
  .nil .nil) .nil) (.node (some 116) .nil .nil)) (.node (some 305) (.node (some 40) .nil .nil)
  (.node (some 1) .nil .nil)))) (.node (some 378) (.node (some 330) (.node (some 314) (.node
  (some 411) (.node (some 122) .nil .nil) .nil) (.node (some 310) .nil .nil)) (.node (some 33)
  (.node (some 376) .nil .nil) (.node (some 38) .nil .nil))) (.node (some 339) (.node (some 266)
  (.node (some 360) (.node (some 378) .nil .nil) .nil) (.node (some 262) .nil .nil)) (.node
  (some 1) (.node (some 335) .nil .nil) (.node (some 490) .nil .nil))))) (.node (some 163)
  (.node (some 314) (.node (some 266) (.node (some 250) (.node (some 344) (.node (some 58) .nil
  .nil) .nil) (.node (some 246) .nil .nil)) (.node (some 42) (.node (some 312) (.node (some 570)
  .nil .nil) .nil) (.node (some 37) .nil .nil))) (.node (some 275) (.node (some 130) (.node
  (some 296) (.node (some 314) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 369)
  (.node (some 271) .nil .nil) (.node (some 30) .nil .nil)))) (.node (some 120) (.node (some
  394) (.node (some 378) (.node (some 163) (.node (some 186) .nil .nil) .nil) (.node (some 374)
  .nil .nil)) (.node (some 241) (.node (some 36) .nil .nil) (.node (some 1) .nil .nil))) (.node
  (some 403) (.node (some 330) (.node (some 424) (.node (some 442) .nil .nil) .nil) (.node (some
  326) .nil .nil)) (.node (some 146) (.node (some 399) .nil .nil) (.node (some 554) .nil
  .nil))))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  246) (.node (some 278) (.node (some 342) (.node (some 166) (.node (some 123) (.node (some 406)
  (.node (some 149) (.node (some 557) .nil .nil) .nil) (.node (some 402) .nil .nil)) (.node
  (some 333) (.node (some 426) (.node (some 445) .nil .nil) .nil) (.node (some 329) .nil .nil)))
  (.node (some 397) (.node (some 381) (.node (some 166) (.node (some 189) .nil .nil) .nil)
  (.node (some 377) .nil .nil)) (.node (some 244) (.node (some 39) .nil .nil) (.node (some 33)
  .nil .nil)))) (.node (some 317) (.node (some 269) (.node (some 253) (.node (some 347) (.node
  (some 61) .nil .nil) .nil) (.node (some 249) .nil .nil)) (.node (some 45) (.node (some 315)
  (.node (some 573) .nil .nil) .nil) (.node (some 40) .nil .nil))) (.node (some 278) (.node
  (some 133) (.node (some 299) (.node (some 317) .nil .nil) .nil) (.node (some 129) .nil .nil))
  (.node (some 372) (.node (some 274) .nil .nil) (.node (some 0) .nil .nil))))) (.node (some
  406) (.node (some 253) (.node (some 133) (.node (some 166) (.node (some 283) (.node (some 1)
  .nil .nil) .nil) (.node (some 162) .nil .nil)) (.node (some 397) (.node (some 251) (.node
  (some 509) .nil .nil) .nil) (.node (some 394) .nil .nil))) (.node (some 45) (.node (some 123)
  (.node (some 235) (.node (some 253) .nil .nil) .nil) (.node (some 119) .nil .nil)) (.node
  (some 309) (.node (some 43) .nil .nil) (.node (some 130) .nil .nil)))) (.node (some 381)
  (.node (some 333) (.node (some 317) (.node (some 411) (.node (some 125) .nil .nil) .nil)
  (.node (some 313) .nil .nil)) (.node (some 36) (.node (some 379) .nil .nil) (.node (some 41)
  .nil .nil))) (.node (some 342) (.node (some 269) (.node (some 363) (.node (some 381) .nil
  .nil) .nil) (.node (some 265) .nil .nil)) (.node (some 118) (.node (some 338) .nil .nil)
  (.node (some 493) .nil .nil)))))) (.node (some 310) (.node (some 374) (.node (some 151) (.node
  (some 0) (.node (some 120) (.node (some 251) (.node (some 589) .nil .nil) .nil) (.node (some
  116) .nil .nil)) (.node (some 365) (.node (some 43) (.node (some 477) .nil .nil) .nil) (.node
  (some 361) .nil .nil))) (.node (some 428) (.node (some 413) (.node (some 131) (.node (some
  221) .nil .nil) .nil) (.node (some 409) .nil .nil)) (.node (some 276) (.node (some 43) .nil
  .nil) (.node (some 132) .nil .nil)))) (.node (some 349) (.node (some 301) (.node (some 285)
  (.node (some 379) (.node (some 93) .nil .nil) .nil) (.node (some 281) .nil .nil)) (.node (some
  113) (.node (some 347) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 310) (.node (some
  237) (.node (some 331) (.node (some 349) .nil .nil) .nil) (.node (some 233) .nil .nil)) (.node
  (some 404) (.node (some 306) .nil .nil) (.node (some 461) .nil .nil))))) (.node (some 120)
  (.node (some 285) (.node (some 237) (.node (some 151) (.node (some 315) (.node (some 29) .nil
  .nil) .nil) (.node (some 147) .nil .nil)) (.node (some 428) (.node (some 283) (.node (some
  541) .nil .nil) .nil) (.node (some 424) .nil .nil))) (.node (some 246) (.node (some 0) (.node
  (some 267) (.node (some 285) .nil .nil) .nil) (.node (some 164) .nil .nil)) (.node (some 340)
  (.node (some 242) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 413) (.node (some 365)
  (.node (some 349) (.node (some 121) (.node (some 157) .nil .nil) .nil) (.node (some 345) .nil
  .nil)) (.node (some 147) (.node (some 411) .nil .nil) (.node (some 68) .nil .nil))) (.node
  (some 374) (.node (some 301) (.node (some 395) (.node (some 413) .nil .nil) .nil) (.node (some
  297) .nil .nil)) (.node (some 164) (.node (some 371) .nil .nil) (.node (some 525) .nil
  .nil))))))) (.node (some 262) (.node (some 294) (.node (some 358) (.node (some 135) (.node
  (some 1) (.node (some 422) (.node (some 235) (.node (some 573) .nil .nil) .nil) (.node (some
  418) .nil .nil)) (.node (some 349) (.node (some 0) (.node (some 461) .nil .nil) .nil) (.node
  (some 345) .nil .nil))) (.node (some 413) (.node (some 397) (.node (some 39) (.node (some 205)
  .nil .nil) .nil) (.node (some 394) .nil .nil)) (.node (some 260) (.node (some 16) .nil .nil)
  (.node (some 1) .nil .nil)))) (.node (some 333) (.node (some 285) (.node (some 269) (.node
  (some 363) (.node (some 77) .nil .nil) .nil) (.node (some 265) .nil .nil)) (.node (some 119)
  (.node (some 331) (.node (some 589) .nil .nil) .nil) (.node (some 35) .nil .nil))) (.node
  (some 294) (.node (some 149) (.node (some 315) (.node (some 333) .nil .nil) .nil) (.node (some
  145) .nil .nil)) (.node (some 388) (.node (some 290) .nil .nil) (.node (some 445) .nil
  .nil))))) (.node (some 422) (.node (some 269) (.node (some 149) (.node (some 135) (.node (some
  299) (.node (some 13) .nil .nil) .nil) (.node (some 131) .nil .nil)) (.node (some 413) (.node
  (some 267) (.node (some 525) .nil .nil) .nil) (.node (some 409) .nil .nil))) (.node (some 1)
  (.node (some 1) (.node (some 251) (.node (some 269) .nil .nil) .nil) (.node (some 113) .nil
  .nil)) (.node (some 324) (.node (some 1) .nil .nil) (.node (some 146) .nil .nil)))) (.node
  (some 397) (.node (some 349) (.node (some 333) (.node (some 438) (.node (some 141) .nil .nil)
  .nil) (.node (some 329) .nil .nil)) (.node (some 131) (.node (some 395) .nil .nil) (.node
  (some 52) .nil .nil))) (.node (some 358) (.node (some 285) (.node (some 379) (.node (some 397)
  .nil .nil) .nil) (.node (some 281) .nil .nil)) (.node (some 112) (.node (some 354) .nil .nil)
  (.node (some 509) .nil .nil)))))) (.node (some 326) (.node (some 390) (.node (some 237) (.node
  (some 41) (.node (some 114) (.node (some 267) (.node (some 36) .nil .nil) .nil) (.node (some
  110) .nil .nil)) (.node (some 381) (.node (some 235) (.node (some 493) .nil .nil) .nil) (.node
  (some 377) .nil .nil))) (.node (some 1) (.node (some 440) (.node (some 147) (.node (some 237)
  .nil .nil) .nil) (.node (some 424) .nil .nil)) (.node (some 292) (.node (some 29) .nil .nil)
  (.node (some 148) .nil .nil)))) (.node (some 365) (.node (some 317) (.node (some 301) (.node
  (some 395) (.node (some 109) .nil .nil) .nil) (.node (some 297) .nil .nil)) (.node (some 165)
  (.node (some 363) .nil .nil) (.node (some 46) .nil .nil))) (.node (some 326) (.node (some 253)
  (.node (some 347) (.node (some 365) .nil .nil) .nil) (.node (some 249) .nil .nil)) (.node
  (some 420) (.node (some 322) .nil .nil) (.node (some 477) .nil .nil))))) (.node (some 114)
  (.node (some 301) (.node (some 253) (.node (some 237) (.node (some 331) (.node (some 45) .nil
  .nil) .nil) (.node (some 233) .nil .nil)) (.node (some 1) (.node (some 299) (.node (some 557)
  .nil .nil) .nil) (.node (some 440) .nil .nil))) (.node (some 262) (.node (some 41) (.node
  (some 283) (.node (some 301) .nil .nil) .nil) (.node (some 37) .nil .nil)) (.node (some 356)
  (.node (some 258) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 440) (.node (some 381)
  (.node (some 365) (.node (some 597) (.node (some 173) .nil .nil) .nil) (.node (some 361) .nil
  .nil)) (.node (some 1) (.node (some 438) .nil .nil) (.node (some 84) .nil .nil))) (.node (some
  390) (.node (some 317) (.node (some 411) (.node (some 429) .nil .nil) .nil) (.node (some 313)
  .nil .nil)) (.node (some 133) (.node (some 386) .nil .nil) (.node (some 541) .nil .nil))))))))
  (.node (some 238) (.node (some 254) (.node (some 286) (.node (some 350) (.node (some 1) (.node
  (some 109) (.node (some 414) (.node (some 597) (.node (some 565) .nil .nil) .nil) (.node (some
  411) .nil .nil)) (.node (some 341) (.node (some 434) (.node (some 453) .nil .nil) .nil) (.node
  (some 337) .nil .nil))) (.node (some 405) (.node (some 389) (.node (some 1) (.node (some 197)
  .nil .nil) .nil) (.node (some 385) .nil .nil)) (.node (some 252) (.node (some 597) .nil .nil)
  (.node (some 41) .nil .nil)))) (.node (some 325) (.node (some 277) (.node (some 261) (.node
  (some 355) (.node (some 69) .nil .nil) .nil) (.node (some 257) .nil .nil)) (.node (some 1)
  (.node (some 324) (.node (some 581) .nil .nil) .nil) (.node (some 0) .nil .nil))) (.node (some
  286) (.node (some 141) (.node (some 307) (.node (some 325) .nil .nil) .nil) (.node (some 137)
  .nil .nil)) (.node (some 380) (.node (some 283) .nil .nil) (.node (some 597) .nil .nil)))))
  (.node (some 414) (.node (some 261) (.node (some 141) (.node (some 1) (.node (some 291) (.node
  (some 5) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 405) (.node (some 259)
  (.node (some 517) .nil .nil) .nil) (.node (some 401) .nil .nil))) (.node (some 1) (.node (some
  109) (.node (some 243) (.node (some 261) .nil .nil) .nil) (.node (some 127) .nil .nil)) (.node
  (some 316) (.node (some 1) .nil .nil) (.node (some 138) .nil .nil)))) (.node (some 389) (.node
  (some 341) (.node (some 325) (.node (some 419) (.node (some 133) .nil .nil) .nil) (.node (some
  321) .nil .nil)) (.node (some 44) (.node (some 387) .nil .nil) (.node (some 1) .nil .nil)))
  (.node (some 350) (.node (some 277) (.node (some 371) (.node (some 389) .nil .nil) .nil)
  (.node (some 273) .nil .nil)) (.node (some 126) (.node (some 346) .nil .nil) (.node (some 501)
  .nil .nil)))))) (.node (some 318) (.node (some 382) (.node (some 1) (.node (some 33) (.node
  (some 597) (.node (some 259) (.node (some 597) .nil .nil) .nil) (.node (some 124) .nil .nil))
  (.node (some 373) (.node (some 1) (.node (some 485) .nil .nil) .nil) (.node (some 369) .nil
  .nil))) (.node (some 436) (.node (some 421) (.node (some 139) (.node (some 229) .nil .nil)
  .nil) (.node (some 417) .nil .nil)) (.node (some 284) (.node (some 21) .nil .nil) (.node (some
  141) .nil .nil)))) (.node (some 357) (.node (some 309) (.node (some 293) (.node (some 387)
  (.node (some 101) .nil .nil) .nil) (.node (some 289) .nil .nil)) (.node (some 1) (.node (some
  355) .nil .nil) (.node (some 38) .nil .nil))) (.node (some 318) (.node (some 245) (.node (some
  339) (.node (some 357) .nil .nil) .nil) (.node (some 241) .nil .nil)) (.node (some 412) (.node
  (some 314) .nil .nil) (.node (some 469) .nil .nil))))) (.node (some 597) (.node (some 293)
  (.node (some 245) (.node (some 1) (.node (some 324) (.node (some 37) .nil .nil) .nil) (.node
  (some 155) .nil .nil)) (.node (some 436) (.node (some 291) (.node (some 549) .nil .nil) .nil)
  (.node (some 432) .nil .nil))) (.node (some 254) (.node (some 33) (.node (some 275) (.node
  (some 293) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 348) (.node (some 250)
  .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 421) (.node (some 373) (.node (some 357)
  (.node (some 0) (.node (some 165) .nil .nil) .nil) (.node (some 353) .nil .nil)) (.node (some
  155) (.node (some 419) .nil .nil) (.node (some 76) .nil .nil))) (.node (some 382) (.node (some
  309) (.node (some 403) (.node (some 421) .nil .nil) .nil) (.node (some 305) .nil .nil)) (.node
  (some 1) (.node (some 378) .nil .nil) (.node (some 533) .nil .nil))))))) (.node (some 270)
  (.node (some 302) (.node (some 366) (.node (some 143) (.node (some 160) (.node (some 597)
  (.node (some 243) (.node (some 581) .nil .nil) .nil) (.node (some 437) .nil .nil)) (.node
  (some 357) (.node (some 35) (.node (some 469) .nil .nil) .nil) (.node (some 353) .nil .nil)))
  (.node (some 421) (.node (some 405) (.node (some 597) (.node (some 213) .nil .nil) .nil)
  (.node (some 401) .nil .nil)) (.node (some 268) (.node (some 35) .nil .nil) (.node (some 113)
  .nil .nil)))) (.node (some 341) (.node (some 293) (.node (some 277) (.node (some 371) (.node
  (some 85) .nil .nil) .nil) (.node (some 273) .nil .nil)) (.node (some 127) (.node (some 339)
  (.node (some 597) .nil .nil) .nil) (.node (some 43) .nil .nil))) (.node (some 302) (.node
  (some 597) (.node (some 324) (.node (some 341) .nil .nil) .nil) (.node (some 153) .nil .nil))
  (.node (some 396) (.node (some 298) .nil .nil) (.node (some 453) .nil .nil))))) (.node (some
  597) (.node (some 277) (.node (some 597) (.node (some 143) (.node (some 307) (.node (some 21)
  .nil .nil) .nil) (.node (some 139) .nil .nil)) (.node (some 421) (.node (some 275) (.node
  (some 533) .nil .nil) .nil) (.node (some 417) .nil .nil))) (.node (some 238) (.node (some 160)
  (.node (some 259) (.node (some 277) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some
  332) (.node (some 234) .nil .nil) (.node (some 154) .nil .nil)))) (.node (some 405) (.node
  (some 357) (.node (some 341) (.node (some 1) (.node (some 149) .nil .nil) .nil) (.node (some
  337) .nil .nil)) (.node (some 139) (.node (some 403) .nil .nil) (.node (some 61) .nil .nil)))
  (.node (some 366) (.node (some 293) (.node (some 387) (.node (some 405) .nil .nil) .nil)
  (.node (some 289) .nil .nil)) (.node (some 1) (.node (some 362) .nil .nil) (.node (some 517)
  .nil .nil)))))) (.node (some 334) (.node (some 398) (.node (some 245) (.node (some 1) (.node
  (some 158) (.node (some 275) (.node (some 44) .nil .nil) .nil) (.node (some 1) .nil .nil))
  (.node (some 389) (.node (some 243) (.node (some 501) .nil .nil) .nil) (.node (some 385) .nil
  .nil))) (.node (some 37) (.node (some 1) (.node (some 155) (.node (some 245) .nil .nil) .nil)
  (.node (some 1) .nil .nil)) (.node (some 300) (.node (some 35) .nil .nil) (.node (some 156)
  .nil .nil)))) (.node (some 373) (.node (some 325) (.node (some 309) (.node (some 403) (.node
  (some 117) .nil .nil) .nil) (.node (some 305) .nil .nil)) (.node (some 1) (.node (some 371)
  .nil .nil) (.node (some 33) .nil .nil))) (.node (some 334) (.node (some 261) (.node (some 355)
  (.node (some 373) .nil .nil) .nil) (.node (some 257) .nil .nil)) (.node (some 439) (.node
  (some 330) .nil .nil) (.node (some 485) .nil .nil))))) (.node (some 158) (.node (some 309)
  (.node (some 261) (.node (some 245) (.node (some 339) (.node (some 53) .nil .nil) .nil) (.node
  (some 241) .nil .nil)) (.node (some 37) (.node (some 307) (.node (some 565) .nil .nil) .nil)
  (.node (some 1) .nil .nil))) (.node (some 270) (.node (some 1) (.node (some 291) (.node (some
  309) .nil .nil) .nil) (.node (some 45) .nil .nil)) (.node (some 364) (.node (some 266) .nil
  .nil) (.node (some 25) .nil .nil)))) (.node (some 1) (.node (some 389) (.node (some 373)
  (.node (some 158) (.node (some 181) .nil .nil) .nil) (.node (some 369) .nil .nil)) (.node
  (some 236) (.node (some 1) .nil .nil) (.node (some 92) .nil .nil))) (.node (some 398) (.node
  (some 325) (.node (some 419) (.node (some 437) .nil .nil) .nil) (.node (some 321) .nil .nil))
  (.node (some 141) (.node (some 394) .nil .nil) (.node (some 549) .nil .nil))))))))) (.node
  (some 1) (.node (some 234) (.node (some 250) (.node (some 283) (.node (some 346) (.node (some
  1) (.node (some 127) (.node (some 411) (.node (some 153) (.node (some 561) .nil .nil) .nil)
  (.node (some 406) .nil .nil)) (.node (some 337) (.node (some 430) (.node (some 449) .nil .nil)
  .nil) (.node (some 333) .nil .nil))) (.node (some 401) (.node (some 385) (.node (some 1)
  (.node (some 193) .nil .nil) .nil) (.node (some 381) .nil .nil)) (.node (some 248) (.node
  (some 43) .nil .nil) (.node (some 37) .nil .nil)))) (.node (some 321) (.node (some 273) (.node
  (some 257) (.node (some 351) (.node (some 65) .nil .nil) .nil) (.node (some 253) .nil .nil))
  (.node (some 1) (.node (some 319) (.node (some 577) .nil .nil) .nil) (.node (some 44) .nil
  .nil))) (.node (some 283) (.node (some 137) (.node (some 303) (.node (some 321) .nil .nil)
  .nil) (.node (some 133) .nil .nil)) (.node (some 376) (.node (some 278) .nil .nil) (.node
  (some 15) .nil .nil))))) (.node (some 411) (.node (some 257) (.node (some 137) (.node (some 1)
  (.node (some 287) (.node (some 1) .nil .nil) .nil) (.node (some 166) .nil .nil)) (.node (some
  401) (.node (some 255) (.node (some 513) .nil .nil) .nil) (.node (some 397) .nil .nil)))
  (.node (some 1) (.node (some 127) (.node (some 239) (.node (some 257) .nil .nil) .nil) (.node
  (some 123) .nil .nil)) (.node (some 312) (.node (some 597) .nil .nil) (.node (some 134) .nil
  .nil)))) (.node (some 385) (.node (some 337) (.node (some 321) (.node (some 415) (.node (some
  129) .nil .nil) .nil) (.node (some 317) .nil .nil)) (.node (some 40) (.node (some 383) .nil
  .nil) (.node (some 45) .nil .nil))) (.node (some 346) (.node (some 273) (.node (some 367)
  (.node (some 385) .nil .nil) .nil) (.node (some 269) .nil .nil)) (.node (some 122) (.node
  (some 342) .nil .nil) (.node (some 497) .nil .nil)))))) (.node (some 314) (.node (some 378)
  (.node (some 155) (.node (some 1) (.node (some 124) (.node (some 255) (.node (some 593) .nil
  .nil) .nil) (.node (some 120) .nil .nil)) (.node (some 369) (.node (some 597) (.node (some
  481) .nil .nil) .nil) (.node (some 365) .nil .nil))) (.node (some 432) (.node (some 417)
  (.node (some 135) (.node (some 225) .nil .nil) .nil) (.node (some 413) .nil .nil)) (.node
  (some 280) (.node (some 597) .nil .nil) (.node (some 136) .nil .nil)))) (.node (some 353)
  (.node (some 305) (.node (some 289) (.node (some 383) (.node (some 97) .nil .nil) .nil) (.node
  (some 285) .nil .nil)) (.node (some 1) (.node (some 351) .nil .nil) (.node (some 34) .nil
  .nil))) (.node (some 314) (.node (some 241) (.node (some 335) (.node (some 353) .nil .nil)
  .nil) (.node (some 237) .nil .nil)) (.node (some 411) (.node (some 310) .nil .nil) (.node
  (some 465) .nil .nil))))) (.node (some 124) (.node (some 289) (.node (some 241) (.node (some
  155) (.node (some 319) (.node (some 33) .nil .nil) .nil) (.node (some 151) .nil .nil)) (.node
  (some 432) (.node (some 287) (.node (some 545) .nil .nil) .nil) (.node (some 428) .nil .nil)))
  (.node (some 250) (.node (some 1) (.node (some 271) (.node (some 289) .nil .nil) .nil) (.node
  (some 0) .nil .nil)) (.node (some 344) (.node (some 246) .nil .nil) (.node (some 1) .nil
  .nil)))) (.node (some 417) (.node (some 369) (.node (some 353) (.node (some 125) (.node (some
  161) .nil .nil) .nil) (.node (some 349) .nil .nil)) (.node (some 151) (.node (some 415) .nil
  .nil) (.node (some 72) .nil .nil))) (.node (some 378) (.node (some 305) (.node (some 399)
  (.node (some 417) .nil .nil) .nil) (.node (some 301) .nil .nil)) (.node (some 0) (.node (some
  374) .nil .nil) (.node (some 529) .nil .nil))))))) (.node (some 266) (.node (some 298) (.node
  (some 362) (.node (some 139) (.node (some 1) (.node (some 437) (.node (some 239) (.node (some
  577) .nil .nil) .nil) (.node (some 422) .nil .nil)) (.node (some 353) (.node (some 1) (.node
  (some 465) .nil .nil) .nil) (.node (some 349) .nil .nil))) (.node (some 417) (.node (some 401)
  (.node (some 43) (.node (some 209) .nil .nil) .nil) (.node (some 397) .nil .nil)) (.node (some
  264) (.node (some 0) .nil .nil) (.node (some 109) .nil .nil)))) (.node (some 337) (.node (some
  289) (.node (some 273) (.node (some 367) (.node (some 81) .nil .nil) .nil) (.node (some 269)
  .nil .nil)) (.node (some 123) (.node (some 335) (.node (some 593) .nil .nil) .nil) (.node
  (some 39) .nil .nil))) (.node (some 298) (.node (some 153) (.node (some 319) (.node (some 337)
  .nil .nil) .nil) (.node (some 149) .nil .nil)) (.node (some 392) (.node (some 294) .nil .nil)
  (.node (some 449) .nil .nil))))) (.node (some 437) (.node (some 273) (.node (some 153) (.node
  (some 139) (.node (some 303) (.node (some 17) .nil .nil) .nil) (.node (some 135) .nil .nil))
  (.node (some 417) (.node (some 271) (.node (some 529) .nil .nil) .nil) (.node (some 413) .nil
  .nil))) (.node (some 234) (.node (some 1) (.node (some 255) (.node (some 273) .nil .nil) .nil)
  (.node (some 1) .nil .nil)) (.node (some 329) (.node (some 1) .nil .nil) (.node (some 150)
  .nil .nil)))) (.node (some 401) (.node (some 353) (.node (some 337) (.node (some 0) (.node
  (some 145) .nil .nil) .nil) (.node (some 333) .nil .nil)) (.node (some 135) (.node (some 399)
  .nil .nil) (.node (some 56) .nil .nil))) (.node (some 362) (.node (some 289) (.node (some 383)
  (.node (some 401) .nil .nil) .nil) (.node (some 285) .nil .nil)) (.node (some 0) (.node (some
  358) .nil .nil) (.node (some 513) .nil .nil)))))) (.node (some 330) (.node (some 394) (.node
  (some 241) (.node (some 45) (.node (some 1) (.node (some 271) (.node (some 40) .nil .nil)
  .nil) (.node (some 114) .nil .nil)) (.node (some 385) (.node (some 239) (.node (some 497) .nil
  .nil) .nil) (.node (some 381) .nil .nil))) (.node (some 33) (.node (some 1) (.node (some 151)
  (.node (some 241) .nil .nil) .nil) (.node (some 440) .nil .nil)) (.node (some 296) (.node
  (some 0) .nil .nil) (.node (some 152) .nil .nil)))) (.node (some 369) (.node (some 321) (.node
  (some 305) (.node (some 399) (.node (some 113) .nil .nil) .nil) (.node (some 301) .nil .nil))
  (.node (some 1) (.node (some 367) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 330)
  (.node (some 257) (.node (some 351) (.node (some 369) .nil .nil) .nil) (.node (some 253) .nil
  .nil)) (.node (some 424) (.node (some 326) .nil .nil) (.node (some 481) .nil .nil))))) (.node
  (some 1) (.node (some 305) (.node (some 257) (.node (some 241) (.node (some 335) (.node (some
  49) .nil .nil) .nil) (.node (some 237) .nil .nil)) (.node (some 33) (.node (some 303) (.node
  (some 561) .nil .nil) .nil) (.node (some 1) .nil .nil))) (.node (some 266) (.node (some 45)
  (.node (some 287) (.node (some 305) .nil .nil) .nil) (.node (some 41) .nil .nil)) (.node (some
  360) (.node (some 262) .nil .nil) (.node (some 21) .nil .nil)))) (.node (some 1) (.node (some
  385) (.node (some 369) (.node (some 1) (.node (some 177) .nil .nil) .nil) (.node (some 365)
  .nil .nil)) (.node (some 1) (.node (some 0) .nil .nil) (.node (some 88) .nil .nil))) (.node
  (some 394) (.node (some 321) (.node (some 415) (.node (some 433) .nil .nil) .nil) (.node (some
  317) .nil .nil)) (.node (some 137) (.node (some 390) .nil .nil) (.node (some 545) .nil
  .nil)))))))) (.node (some 242) (.node (some 258) (.node (some 290) (.node (some 354) (.node
  (some 131) (.node (some 113) (.node (some 418) (.node (some 1) (.node (some 569) .nil .nil)
  .nil) (.node (some 414) .nil .nil)) (.node (some 345) (.node (some 438) (.node (some 457) .nil
  .nil) .nil) (.node (some 341) .nil .nil))) (.node (some 409) (.node (some 394) (.node (some
  35) (.node (some 201) .nil .nil) .nil) (.node (some 389) .nil .nil)) (.node (some 256) (.node
  (some 1) .nil .nil) (.node (some 45) .nil .nil)))) (.node (some 329) (.node (some 281) (.node
  (some 265) (.node (some 359) (.node (some 74) .nil .nil) .nil) (.node (some 261) .nil .nil))
  (.node (some 1) (.node (some 327) (.node (some 585) .nil .nil) .nil) (.node (some 1) .nil
  .nil))) (.node (some 290) (.node (some 145) (.node (some 311) (.node (some 329) .nil .nil)
  .nil) (.node (some 141) .nil .nil)) (.node (some 384) (.node (some 286) .nil .nil) (.node
  (some 441) .nil .nil))))) (.node (some 418) (.node (some 265) (.node (some 145) (.node (some
  131) (.node (some 296) (.node (some 9) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node
  (some 409) (.node (some 263) (.node (some 521) .nil .nil) .nil) (.node (some 405) .nil .nil)))
  (.node (some 1) (.node (some 113) (.node (some 247) (.node (some 265) .nil .nil) .nil) (.node
  (some 109) .nil .nil)) (.node (some 320) (.node (some 1) .nil .nil) (.node (some 142) .nil
  .nil)))) (.node (some 394) (.node (some 345) (.node (some 329) (.node (some 423) (.node (some
  137) .nil .nil) .nil) (.node (some 325) .nil .nil)) (.node (some 0) (.node (some 391) .nil
  .nil) (.node (some 48) .nil .nil))) (.node (some 354) (.node (some 281) (.node (some 375)
  (.node (some 394) .nil .nil) .nil) (.node (some 277) .nil .nil)) (.node (some 1) (.node (some
  350) .nil .nil) (.node (some 505) .nil .nil)))))) (.node (some 322) (.node (some 386) (.node
  (some 233) (.node (some 37) (.node (some 110) (.node (some 263) (.node (some 1) .nil .nil)
  .nil) (.node (some 597) .nil .nil)) (.node (some 377) (.node (some 1) (.node (some 489) .nil
  .nil) .nil) (.node (some 373) .nil .nil))) (.node (some 440) (.node (some 424) (.node (some
  143) (.node (some 233) .nil .nil) .nil) (.node (some 421) .nil .nil)) (.node (some 288) (.node
  (some 25) .nil .nil) (.node (some 144) .nil .nil)))) (.node (some 361) (.node (some 313)
  (.node (some 297) (.node (some 391) (.node (some 105) .nil .nil) .nil) (.node (some 293) .nil
  .nil)) (.node (some 161) (.node (some 359) .nil .nil) (.node (some 42) .nil .nil))) (.node
  (some 322) (.node (some 249) (.node (some 343) (.node (some 361) .nil .nil) .nil) (.node (some
  245) .nil .nil)) (.node (some 416) (.node (some 318) .nil .nil) (.node (some 473) .nil
  .nil))))) (.node (some 110) (.node (some 297) (.node (some 249) (.node (some 233) (.node (some
  327) (.node (some 41) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 440) (.node
  (some 296) (.node (some 553) .nil .nil) .nil) (.node (some 436) .nil .nil))) (.node (some 258)
  (.node (some 37) (.node (some 279) (.node (some 297) .nil .nil) .nil) (.node (some 33) .nil
  .nil)) (.node (some 352) (.node (some 254) .nil .nil) (.node (some 1) .nil .nil)))) (.node
  (some 424) (.node (some 377) (.node (some 361) (.node (some 111) (.node (some 169) .nil .nil)
  .nil) (.node (some 357) .nil .nil)) (.node (some 1) (.node (some 423) .nil .nil) (.node (some
  80) .nil .nil))) (.node (some 386) (.node (some 313) (.node (some 407) (.node (some 425) .nil
  .nil) .nil) (.node (some 309) .nil .nil)) (.node (some 129) (.node (some 382) .nil .nil)
  (.node (some 538) .nil .nil))))))) (.node (some 274) (.node (some 306) (.node (some 371)
  (.node (some 147) (.node (some 164) (.node (some 116) (.node (some 247) (.node (some 585) .nil
  .nil) .nil) (.node (some 597) .nil .nil)) (.node (some 361) (.node (some 39) (.node (some 473)
  .nil .nil) .nil) (.node (some 357) .nil .nil))) (.node (some 424) (.node (some 409) (.node
  (some 1) (.node (some 217) .nil .nil) .nil) (.node (some 405) .nil .nil)) (.node (some 272)
  (.node (some 39) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 345) (.node (some 297)
  (.node (some 281) (.node (some 375) (.node (some 90) .nil .nil) .nil) (.node (some 277) .nil
  .nil)) (.node (some 109) (.node (some 343) .nil .nil) (.node (some 597) .nil .nil))) (.node
  (some 306) (.node (some 233) (.node (some 327) (.node (some 345) .nil .nil) .nil) (.node (some
  597) .nil .nil)) (.node (some 400) (.node (some 302) .nil .nil) (.node (some 457) .nil
  .nil))))) (.node (some 116) (.node (some 281) (.node (some 233) (.node (some 147) (.node (some
  311) (.node (some 25) .nil .nil) .nil) (.node (some 143) .nil .nil)) (.node (some 424) (.node
  (some 279) (.node (some 538) .nil .nil) .nil) (.node (some 421) .nil .nil))) (.node (some 242)
  (.node (some 164) (.node (some 263) (.node (some 281) .nil .nil) .nil) (.node (some 160) .nil
  .nil)) (.node (some 336) (.node (some 238) .nil .nil) (.node (some 0) .nil .nil)))) (.node
  (some 409) (.node (some 361) (.node (some 345) (.node (some 117) (.node (some 153) .nil .nil)
  .nil) (.node (some 341) .nil .nil)) (.node (some 143) (.node (some 407) .nil .nil) (.node
  (some 64) .nil .nil))) (.node (some 371) (.node (some 297) (.node (some 391) (.node (some 409)
  .nil .nil) .nil) (.node (some 293) .nil .nil)) (.node (some 160) (.node (some 366) .nil .nil)
  (.node (some 521) .nil .nil)))))) (.node (some 338) (.node (some 402) (.node (some 249) (.node
  (some 129) (.node (some 162) (.node (some 279) (.node (some 0) .nil .nil) .nil) (.node (some
  158) .nil .nil)) (.node (some 394) (.node (some 247) (.node (some 505) .nil .nil) .nil) (.node
  (some 389) .nil .nil))) (.node (some 41) (.node (some 119) (.node (some 1) (.node (some 249)
  .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 304) (.node (some 39) .nil .nil)
  (.node (some 1) .nil .nil)))) (.node (some 377) (.node (some 329) (.node (some 313) (.node
  (some 407) (.node (some 121) .nil .nil) .nil) (.node (some 309) .nil .nil)) (.node (some 1)
  (.node (some 375) .nil .nil) (.node (some 37) .nil .nil))) (.node (some 338) (.node (some 265)
  (.node (some 359) (.node (some 377) .nil .nil) .nil) (.node (some 261) .nil .nil)) (.node
  (some 1) (.node (some 334) .nil .nil) (.node (some 489) .nil .nil))))) (.node (some 162)
  (.node (some 313) (.node (some 265) (.node (some 249) (.node (some 343) (.node (some 57) .nil
  .nil) .nil) (.node (some 245) .nil .nil)) (.node (some 41) (.node (some 311) (.node (some 569)
  .nil .nil) .nil) (.node (some 36) .nil .nil))) (.node (some 274) (.node (some 129) (.node
  (some 296) (.node (some 313) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 368)
  (.node (some 270) .nil .nil) (.node (some 29) .nil .nil)))) (.node (some 119) (.node (some
  394) (.node (some 377) (.node (some 162) (.node (some 185) .nil .nil) .nil) (.node (some 373)
  .nil .nil)) (.node (some 240) (.node (some 35) .nil .nil) (.node (some 0) .nil .nil))) (.node
  (some 402) (.node (some 329) (.node (some 423) (.node (some 441) .nil .nil) .nil) (.node (some
  325) .nil .nil)) (.node (some 145) (.node (some 398) .nil .nil) (.node (some 553) .nil
  .nil)))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 248) (.node (some
  280) (.node (some 344) (.node (some 0) (.node (some 125) (.node (some 411) (.node (some 151)
  (.node (some 559) .nil .nil) .nil) (.node (some 404) .nil .nil)) (.node (some 335) (.node
  (some 428) (.node (some 447) .nil .nil) .nil) (.node (some 331) .nil .nil))) (.node (some 399)
  (.node (some 383) (.node (some 0) (.node (some 191) .nil .nil) .nil) (.node (some 379) .nil
  .nil)) (.node (some 246) (.node (some 41) .nil .nil) (.node (some 35) .nil .nil)))) (.node
  (some 319) (.node (some 271) (.node (some 255) (.node (some 349) (.node (some 63) .nil .nil)
  .nil) (.node (some 251) .nil .nil)) (.node (some 597) (.node (some 317) (.node (some 575) .nil
  .nil) .nil) (.node (some 42) .nil .nil))) (.node (some 280) (.node (some 135) (.node (some
  301) (.node (some 319) .nil .nil) .nil) (.node (some 131) .nil .nil)) (.node (some 374) (.node
  (some 276) .nil .nil) (.node (some 13) .nil .nil))))) (.node (some 411) (.node (some 255)
  (.node (some 135) (.node (some 0) (.node (some 285) (.node (some 1) .nil .nil) .nil) (.node
  (some 164) .nil .nil)) (.node (some 399) (.node (some 253) (.node (some 511) .nil .nil) .nil)
  (.node (some 395) .nil .nil))) (.node (some 597) (.node (some 125) (.node (some 237) (.node
  (some 255) .nil .nil) .nil) (.node (some 121) .nil .nil)) (.node (some 310) (.node (some 45)
  .nil .nil) (.node (some 132) .nil .nil)))) (.node (some 383) (.node (some 335) (.node (some
  319) (.node (some 413) (.node (some 127) .nil .nil) .nil) (.node (some 315) .nil .nil)) (.node
  (some 38) (.node (some 381) .nil .nil) (.node (some 43) .nil .nil))) (.node (some 344) (.node
  (some 271) (.node (some 365) (.node (some 383) .nil .nil) .nil) (.node (some 267) .nil .nil))
  (.node (some 120) (.node (some 340) .nil .nil) (.node (some 495) .nil .nil)))))) (.node (some
  312) (.node (some 376) (.node (some 153) (.node (some 1) (.node (some 122) (.node (some 253)
  (.node (some 591) .nil .nil) .nil) (.node (some 118) .nil .nil)) (.node (some 367) (.node
  (some 45) (.node (some 479) .nil .nil) .nil) (.node (some 363) .nil .nil))) (.node (some 430)
  (.node (some 415) (.node (some 133) (.node (some 223) .nil .nil) .nil) (.node (some 411) .nil
  .nil)) (.node (some 278) (.node (some 45) .nil .nil) (.node (some 134) .nil .nil)))) (.node
  (some 351) (.node (some 303) (.node (some 287) (.node (some 381) (.node (some 95) .nil .nil)
  .nil) (.node (some 283) .nil .nil)) (.node (some 597) (.node (some 349) .nil .nil) (.node
  (some 1) .nil .nil))) (.node (some 312) (.node (some 239) (.node (some 333) (.node (some 351)
  .nil .nil) .nil) (.node (some 235) .nil .nil)) (.node (some 406) (.node (some 309) .nil .nil)
  (.node (some 463) .nil .nil))))) (.node (some 122) (.node (some 287) (.node (some 239) (.node
  (some 153) (.node (some 317) (.node (some 31) .nil .nil) .nil) (.node (some 149) .nil .nil))
  (.node (some 430) (.node (some 285) (.node (some 543) .nil .nil) .nil) (.node (some 426) .nil
  .nil))) (.node (some 248) (.node (some 1) (.node (some 269) (.node (some 287) .nil .nil) .nil)
  (.node (some 166) .nil .nil)) (.node (some 342) (.node (some 244) .nil .nil) (.node (some 1)
  .nil .nil)))) (.node (some 415) (.node (some 367) (.node (some 351) (.node (some 123) (.node
  (some 159) .nil .nil) .nil) (.node (some 347) .nil .nil)) (.node (some 149) (.node (some 413)
  .nil .nil) (.node (some 70) .nil .nil))) (.node (some 376) (.node (some 303) (.node (some 397)
  (.node (some 415) .nil .nil) .nil) (.node (some 299) .nil .nil)) (.node (some 166) (.node
  (some 372) .nil .nil) (.node (some 527) .nil .nil))))))) (.node (some 264) (.node (some 296)
  (.node (some 360) (.node (some 137) (.node (some 1) (.node (some 424) (.node (some 237) (.node
  (some 575) .nil .nil) .nil) (.node (some 420) .nil .nil)) (.node (some 351) (.node (some 1)
  (.node (some 463) .nil .nil) .nil) (.node (some 347) .nil .nil))) (.node (some 415) (.node
  (some 399) (.node (some 41) (.node (some 207) .nil .nil) .nil) (.node (some 395) .nil .nil))
  (.node (some 262) (.node (some 18) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 335)
  (.node (some 287) (.node (some 271) (.node (some 365) (.node (some 79) .nil .nil) .nil) (.node
  (some 267) .nil .nil)) (.node (some 121) (.node (some 333) (.node (some 591) .nil .nil) .nil)
  (.node (some 37) .nil .nil))) (.node (some 296) (.node (some 151) (.node (some 317) (.node
  (some 335) .nil .nil) .nil) (.node (some 147) .nil .nil)) (.node (some 390) (.node (some 292)
  .nil .nil) (.node (some 447) .nil .nil))))) (.node (some 424) (.node (some 271) (.node (some
  151) (.node (some 137) (.node (some 301) (.node (some 15) .nil .nil) .nil) (.node (some 133)
  .nil .nil)) (.node (some 415) (.node (some 269) (.node (some 527) .nil .nil) .nil) (.node
  (some 411) .nil .nil))) (.node (some 1) (.node (some 1) (.node (some 253) (.node (some 271)
  .nil .nil) .nil) (.node (some 597) .nil .nil)) (.node (some 326) (.node (some 1) .nil .nil)
  (.node (some 148) .nil .nil)))) (.node (some 399) (.node (some 351) (.node (some 335) (.node
  (some 440) (.node (some 143) .nil .nil) .nil) (.node (some 331) .nil .nil)) (.node (some 133)
  (.node (some 397) .nil .nil) (.node (some 54) .nil .nil))) (.node (some 360) (.node (some 287)
  (.node (some 381) (.node (some 399) .nil .nil) .nil) (.node (some 283) .nil .nil)) (.node
  (some 114) (.node (some 356) .nil .nil) (.node (some 511) .nil .nil)))))) (.node (some 329)
  (.node (some 392) (.node (some 239) (.node (some 43) (.node (some 0) (.node (some 269) (.node
  (some 38) .nil .nil) .nil) (.node (some 112) .nil .nil)) (.node (some 383) (.node (some 237)
  (.node (some 495) .nil .nil) .nil) (.node (some 379) .nil .nil))) (.node (some 1) (.node (some
  0) (.node (some 149) (.node (some 239) .nil .nil) .nil) (.node (some 438) .nil .nil)) (.node
  (some 294) (.node (some 31) .nil .nil) (.node (some 150) .nil .nil)))) (.node (some 367)
  (.node (some 319) (.node (some 303) (.node (some 397) (.node (some 111) .nil .nil) .nil)
  (.node (some 299) .nil .nil)) (.node (some 597) (.node (some 365) .nil .nil) (.node (some 0)
  .nil .nil))) (.node (some 329) (.node (some 255) (.node (some 349) (.node (some 367) .nil
  .nil) .nil) (.node (some 251) .nil .nil)) (.node (some 422) (.node (some 324) .nil .nil)
  (.node (some 479) .nil .nil))))) (.node (some 0) (.node (some 303) (.node (some 255) (.node
  (some 239) (.node (some 333) (.node (some 47) .nil .nil) .nil) (.node (some 235) .nil .nil))
  (.node (some 1) (.node (some 301) (.node (some 559) .nil .nil) .nil) (.node (some 0) .nil
  .nil))) (.node (some 264) (.node (some 43) (.node (some 285) (.node (some 303) .nil .nil)
  .nil) (.node (some 39) .nil .nil)) (.node (some 358) (.node (some 260) .nil .nil) (.node (some
  1) .nil .nil)))) (.node (some 0) (.node (some 383) (.node (some 367) (.node (some 1) (.node
  (some 175) .nil .nil) .nil) (.node (some 363) .nil .nil)) (.node (some 1) (.node (some 440)
  .nil .nil) (.node (some 86) .nil .nil))) (.node (some 392) (.node (some 319) (.node (some 413)
  (.node (some 431) .nil .nil) .nil) (.node (some 315) .nil .nil)) (.node (some 135) (.node
  (some 388) .nil .nil) (.node (some 543) .nil .nil)))))))) (.node (some 240) (.node (some 256)
  (.node (some 288) (.node (some 352) (.node (some 129) (.node (some 111) (.node (some 416)
  (.node (some 1) (.node (some 567) .nil .nil) .nil) (.node (some 412) .nil .nil)) (.node (some
  343) (.node (some 436) (.node (some 455) .nil .nil) .nil) (.node (some 339) .nil .nil)))
  (.node (some 407) (.node (some 391) (.node (some 33) (.node (some 199) .nil .nil) .nil) (.node
  (some 387) .nil .nil)) (.node (some 254) (.node (some 1) .nil .nil) (.node (some 43) .nil
  .nil)))) (.node (some 327) (.node (some 279) (.node (some 263) (.node (some 357) (.node (some
  71) .nil .nil) .nil) (.node (some 259) .nil .nil)) (.node (some 1) (.node (some 325) (.node
  (some 583) .nil .nil) .nil) (.node (some 1) .nil .nil))) (.node (some 288) (.node (some 143)
  (.node (some 309) (.node (some 327) .nil .nil) .nil) (.node (some 139) .nil .nil)) (.node
  (some 382) (.node (some 284) .nil .nil) (.node (some 1) .nil .nil))))) (.node (some 416)
  (.node (some 263) (.node (some 143) (.node (some 129) (.node (some 293) (.node (some 7) .nil
  .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 407) (.node (some 261) (.node (some 519)
  .nil .nil) .nil) (.node (some 403) .nil .nil))) (.node (some 1) (.node (some 111) (.node (some
  245) (.node (some 263) .nil .nil) .nil) (.node (some 0) .nil .nil)) (.node (some 318) (.node
  (some 1) .nil .nil) (.node (some 141) .nil .nil)))) (.node (some 391) (.node (some 343) (.node
  (some 327) (.node (some 421) (.node (some 135) .nil .nil) .nil) (.node (some 324) .nil .nil))
  (.node (some 46) (.node (some 389) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 352)
  (.node (some 279) (.node (some 373) (.node (some 391) .nil .nil) .nil) (.node (some 275) .nil
  .nil)) (.node (some 597) (.node (some 348) .nil .nil) (.node (some 503) .nil .nil)))))) (.node
  (some 320) (.node (some 384) (.node (some 1) (.node (some 35) (.node (some 1) (.node (some
  261) (.node (some 1) .nil .nil) .nil) (.node (some 126) .nil .nil)) (.node (some 375) (.node
  (some 1) (.node (some 487) .nil .nil) .nil) (.node (some 371) .nil .nil))) (.node (some 438)
  (.node (some 423) (.node (some 141) (.node (some 231) .nil .nil) .nil) (.node (some 419) .nil
  .nil)) (.node (some 286) (.node (some 23) .nil .nil) (.node (some 142) .nil .nil)))) (.node
  (some 359) (.node (some 311) (.node (some 296) (.node (some 389) (.node (some 103) .nil .nil)
  .nil) (.node (some 291) .nil .nil)) (.node (some 159) (.node (some 357) .nil .nil) (.node
  (some 40) .nil .nil))) (.node (some 320) (.node (some 247) (.node (some 341) (.node (some 359)
  .nil .nil) .nil) (.node (some 243) .nil .nil)) (.node (some 414) (.node (some 316) .nil .nil)
  (.node (some 471) .nil .nil))))) (.node (some 1) (.node (some 296) (.node (some 247) (.node
  (some 1) (.node (some 325) (.node (some 39) .nil .nil) .nil) (.node (some 597) .nil .nil))
  (.node (some 438) (.node (some 293) (.node (some 551) .nil .nil) .nil) (.node (some 434) .nil
  .nil))) (.node (some 256) (.node (some 35) (.node (some 277) (.node (some 296) .nil .nil)
  .nil) (.node (some 1) .nil .nil)) (.node (some 350) (.node (some 252) .nil .nil) (.node (some
  1) .nil .nil)))) (.node (some 423) (.node (some 375) (.node (some 359) (.node (some 109)
  (.node (some 167) .nil .nil) .nil) (.node (some 355) .nil .nil)) (.node (some 597) (.node
  (some 421) .nil .nil) (.node (some 78) .nil .nil))) (.node (some 384) (.node (some 311) (.node
  (some 405) (.node (some 423) .nil .nil) .nil) (.node (some 307) .nil .nil)) (.node (some 1)
  (.node (some 380) .nil .nil) (.node (some 535) .nil .nil))))))) (.node (some 272) (.node (some
  304) (.node (some 368) (.node (some 145) (.node (some 162) (.node (some 1) (.node (some 245)
  (.node (some 583) .nil .nil) .nil) (.node (some 439) .nil .nil)) (.node (some 359) (.node
  (some 37) (.node (some 471) .nil .nil) .nil) (.node (some 355) .nil .nil))) (.node (some 423)
  (.node (some 407) (.node (some 1) (.node (some 215) .nil .nil) .nil) (.node (some 403) .nil
  .nil)) (.node (some 270) (.node (some 37) .nil .nil) (.node (some 597) .nil .nil)))) (.node
  (some 343) (.node (some 296) (.node (some 279) (.node (some 373) (.node (some 87) .nil .nil)
  .nil) (.node (some 275) .nil .nil)) (.node (some 0) (.node (some 341) .nil .nil) (.node (some
  45) .nil .nil))) (.node (some 304) (.node (some 1) (.node (some 325) (.node (some 343) .nil
  .nil) .nil) (.node (some 155) .nil .nil)) (.node (some 398) (.node (some 300) .nil .nil)
  (.node (some 455) .nil .nil))))) (.node (some 1) (.node (some 279) (.node (some 1) (.node
  (some 145) (.node (some 309) (.node (some 23) .nil .nil) .nil) (.node (some 141) .nil .nil))
  (.node (some 423) (.node (some 277) (.node (some 535) .nil .nil) .nil) (.node (some 419) .nil
  .nil))) (.node (some 240) (.node (some 162) (.node (some 261) (.node (some 279) .nil .nil)
  .nil) (.node (some 158) .nil .nil)) (.node (some 334) (.node (some 236) .nil .nil) (.node
  (some 156) .nil .nil)))) (.node (some 407) (.node (some 359) (.node (some 343) (.node (some 1)
  (.node (some 151) .nil .nil) .nil) (.node (some 339) .nil .nil)) (.node (some 141) (.node
  (some 405) .nil .nil) (.node (some 62) .nil .nil))) (.node (some 368) (.node (some 296) (.node
  (some 389) (.node (some 407) .nil .nil) .nil) (.node (some 291) .nil .nil)) (.node (some 158)
  (.node (some 364) .nil .nil) (.node (some 519) .nil .nil)))))) (.node (some 336) (.node (some
  400) (.node (some 247) (.node (some 1) (.node (some 160) (.node (some 277) (.node (some 46)
  .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 391) (.node (some 245) (.node (some
  503) .nil .nil) .nil) (.node (some 387) .nil .nil))) (.node (some 39) (.node (some 117) (.node
  (some 597) (.node (some 247) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 302)
  (.node (some 37) .nil .nil) (.node (some 0) .nil .nil)))) (.node (some 375) (.node (some 327)
  (.node (some 311) (.node (some 405) (.node (some 119) .nil .nil) .nil) (.node (some 307) .nil
  .nil)) (.node (some 1) (.node (some 373) .nil .nil) (.node (some 35) .nil .nil))) (.node (some
  336) (.node (some 263) (.node (some 357) (.node (some 375) .nil .nil) .nil) (.node (some 259)
  .nil .nil)) (.node (some 597) (.node (some 332) .nil .nil) (.node (some 487) .nil .nil)))))
  (.node (some 160) (.node (some 311) (.node (some 263) (.node (some 247) (.node (some 341)
  (.node (some 55) .nil .nil) .nil) (.node (some 243) .nil .nil)) (.node (some 39) (.node (some
  309) (.node (some 567) .nil .nil) .nil) (.node (some 34) .nil .nil))) (.node (some 272) (.node
  (some 1) (.node (some 293) (.node (some 311) .nil .nil) .nil) (.node (some 597) .nil .nil))
  (.node (some 366) (.node (some 268) .nil .nil) (.node (some 27) .nil .nil)))) (.node (some
  117) (.node (some 391) (.node (some 375) (.node (some 160) (.node (some 183) .nil .nil) .nil)
  (.node (some 371) .nil .nil)) (.node (some 238) (.node (some 33) .nil .nil) (.node (some 94)
  .nil .nil))) (.node (some 400) (.node (some 327) (.node (some 421) (.node (some 439) .nil
  .nil) .nil) (.node (some 324) .nil .nil)) (.node (some 143) (.node (some 396) .nil .nil)
  (.node (some 551) .nil .nil))))))))) (.node (some 1) (.node (some 236) (.node (some 252)
  (.node (some 284) (.node (some 348) (.node (some 1) (.node (some 0) (.node (some 412) (.node
  (some 155) (.node (some 563) .nil .nil) .nil) (.node (some 411) .nil .nil)) (.node (some 339)
  (.node (some 432) (.node (some 451) .nil .nil) .nil) (.node (some 335) .nil .nil))) (.node
  (some 403) (.node (some 387) (.node (some 1) (.node (some 195) .nil .nil) .nil) (.node (some
  383) .nil .nil)) (.node (some 250) (.node (some 45) .nil .nil) (.node (some 39) .nil .nil))))
  (.node (some 324) (.node (some 275) (.node (some 259) (.node (some 353) (.node (some 67) .nil
  .nil) .nil) (.node (some 255) .nil .nil)) (.node (some 1) (.node (some 321) (.node (some 579)
  .nil .nil) .nil) (.node (some 46) .nil .nil))) (.node (some 284) (.node (some 139) (.node
  (some 305) (.node (some 324) .nil .nil) .nil) (.node (some 135) .nil .nil)) (.node (some 378)
  (.node (some 280) .nil .nil) (.node (some 17) .nil .nil))))) (.node (some 412) (.node (some
  259) (.node (some 139) (.node (some 1) (.node (some 289) (.node (some 3) .nil .nil) .nil)
  (.node (some 0) .nil .nil)) (.node (some 403) (.node (some 257) (.node (some 515) .nil .nil)
  .nil) (.node (some 399) .nil .nil))) (.node (some 1) (.node (some 0) (.node (some 241) (.node
  (some 259) .nil .nil) .nil) (.node (some 125) .nil .nil)) (.node (some 314) (.node (some 1)
  .nil .nil) (.node (some 136) .nil .nil)))) (.node (some 387) (.node (some 339) (.node (some
  324) (.node (some 417) (.node (some 131) .nil .nil) .nil) (.node (some 319) .nil .nil)) (.node
  (some 42) (.node (some 385) .nil .nil) (.node (some 597) .nil .nil))) (.node (some 348) (.node
  (some 275) (.node (some 369) (.node (some 387) .nil .nil) .nil) (.node (some 271) .nil .nil))
  (.node (some 124) (.node (some 344) .nil .nil) (.node (some 499) .nil .nil)))))) (.node (some
  316) (.node (some 380) (.node (some 597) (.node (some 1) (.node (some 126) (.node (some 257)
  (.node (some 595) .nil .nil) .nil) (.node (some 122) .nil .nil)) (.node (some 371) (.node
  (some 1) (.node (some 483) .nil .nil) .nil) (.node (some 367) .nil .nil))) (.node (some 434)
  (.node (some 419) (.node (some 137) (.node (some 227) .nil .nil) .nil) (.node (some 415) .nil
  .nil)) (.node (some 283) (.node (some 1) .nil .nil) (.node (some 138) .nil .nil)))) (.node
  (some 355) (.node (some 307) (.node (some 291) (.node (some 385) (.node (some 99) .nil .nil)
  .nil) (.node (some 287) .nil .nil)) (.node (some 1) (.node (some 353) .nil .nil) (.node (some
  36) .nil .nil))) (.node (some 316) (.node (some 243) (.node (some 337) (.node (some 355) .nil
  .nil) .nil) (.node (some 239) .nil .nil)) (.node (some 411) (.node (some 312) .nil .nil)
  (.node (some 468) .nil .nil))))) (.node (some 126) (.node (some 291) (.node (some 243) (.node
  (some 597) (.node (some 321) (.node (some 35) .nil .nil) .nil) (.node (some 153) .nil .nil))
  (.node (some 434) (.node (some 289) (.node (some 547) .nil .nil) .nil) (.node (some 430) .nil
  .nil))) (.node (some 252) (.node (some 1) (.node (some 273) (.node (some 291) .nil .nil) .nil)
  (.node (some 1) .nil .nil)) (.node (some 346) (.node (some 248) .nil .nil) (.node (some 1)
  .nil .nil)))) (.node (some 419) (.node (some 371) (.node (some 355) (.node (some 127) (.node
  (some 163) .nil .nil) .nil) (.node (some 351) .nil .nil)) (.node (some 153) (.node (some 417)
  .nil .nil) (.node (some 74) .nil .nil))) (.node (some 380) (.node (some 307) (.node (some 401)
  (.node (some 419) .nil .nil) .nil) (.node (some 303) .nil .nil)) (.node (some 1) (.node (some
  376) .nil .nil) (.node (some 531) .nil .nil))))))) (.node (some 268) (.node (some 300) (.node
  (some 364) (.node (some 141) (.node (some 158) (.node (some 439) (.node (some 241) (.node
  (some 579) .nil .nil) .nil) (.node (some 424) .nil .nil)) (.node (some 355) (.node (some 33)
  (.node (some 468) .nil .nil) .nil) (.node (some 351) .nil .nil))) (.node (some 419) (.node
  (some 403) (.node (some 45) (.node (some 211) .nil .nil) .nil) (.node (some 399) .nil .nil))
  (.node (some 266) (.node (some 33) .nil .nil) (.node (some 111) .nil .nil)))) (.node (some
  339) (.node (some 291) (.node (some 275) (.node (some 369) (.node (some 83) .nil .nil) .nil)
  (.node (some 271) .nil .nil)) (.node (some 125) (.node (some 337) (.node (some 595) .nil .nil)
  .nil) (.node (some 41) .nil .nil))) (.node (some 300) (.node (some 155) (.node (some 321)
  (.node (some 339) .nil .nil) .nil) (.node (some 151) .nil .nil)) (.node (some 394) (.node
  (some 296) .nil .nil) (.node (some 451) .nil .nil))))) (.node (some 439) (.node (some 275)
  (.node (some 155) (.node (some 141) (.node (some 305) (.node (some 19) .nil .nil) .nil) (.node
  (some 137) .nil .nil)) (.node (some 419) (.node (some 273) (.node (some 531) .nil .nil) .nil)
  (.node (some 415) .nil .nil))) (.node (some 236) (.node (some 158) (.node (some 257) (.node
  (some 275) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 330) (.node (some 1) .nil
  .nil) (.node (some 152) .nil .nil)))) (.node (some 403) (.node (some 355) (.node (some 339)
  (.node (some 1) (.node (some 147) .nil .nil) .nil) (.node (some 335) .nil .nil)) (.node (some
  137) (.node (some 401) .nil .nil) (.node (some 58) .nil .nil))) (.node (some 364) (.node (some
  291) (.node (some 385) (.node (some 403) .nil .nil) .nil) (.node (some 287) .nil .nil)) (.node
  (some 1) (.node (some 360) .nil .nil) (.node (some 515) .nil .nil)))))) (.node (some 332)
  (.node (some 396) (.node (some 243) (.node (some 597) (.node (some 1) (.node (some 273) (.node
  (some 42) .nil .nil) .nil) (.node (some 0) .nil .nil)) (.node (some 387) (.node (some 241)
  (.node (some 499) .nil .nil) .nil) (.node (some 383) .nil .nil))) (.node (some 35) (.node
  (some 1) (.node (some 153) (.node (some 243) .nil .nil) .nil) (.node (some 0) .nil .nil))
  (.node (some 298) (.node (some 33) .nil .nil) (.node (some 154) .nil .nil)))) (.node (some
  371) (.node (some 324) (.node (some 307) (.node (some 401) (.node (some 115) .nil .nil) .nil)
  (.node (some 303) .nil .nil)) (.node (some 1) (.node (some 369) .nil .nil) (.node (some 1)
  .nil .nil))) (.node (some 332) (.node (some 259) (.node (some 353) (.node (some 371) .nil
  .nil) .nil) (.node (some 255) .nil .nil)) (.node (some 437) (.node (some 329) .nil .nil)
  (.node (some 483) .nil .nil))))) (.node (some 1) (.node (some 307) (.node (some 259) (.node
  (some 243) (.node (some 337) (.node (some 51) .nil .nil) .nil) (.node (some 239) .nil .nil))
  (.node (some 35) (.node (some 305) (.node (some 563) .nil .nil) .nil) (.node (some 1) .nil
  .nil))) (.node (some 268) (.node (some 597) (.node (some 289) (.node (some 307) .nil .nil)
  .nil) (.node (some 43) .nil .nil)) (.node (some 362) (.node (some 264) .nil .nil) (.node (some
  23) .nil .nil)))) (.node (some 1) (.node (some 387) (.node (some 371) (.node (some 1) (.node
  (some 179) .nil .nil) .nil) (.node (some 367) .nil .nil)) (.node (some 234) (.node (some 1)
  .nil .nil) (.node (some 90) .nil .nil))) (.node (some 396) (.node (some 324) (.node (some 417)
  (.node (some 435) .nil .nil) .nil) (.node (some 319) .nil .nil)) (.node (some 139) (.node
  (some 392) .nil .nil) (.node (some 547) .nil .nil)))))))) (.node (some 244) (.node (some 260)
  (.node (some 292) (.node (some 356) (.node (some 133) (.node (some 597) (.node (some 420)
  (.node (some 233) (.node (some 571) .nil .nil) .nil) (.node (some 416) .nil .nil)) (.node
  (some 347) (.node (some 440) (.node (some 459) .nil .nil) .nil) (.node (some 343) .nil .nil)))
  (.node (some 411) (.node (some 395) (.node (some 37) (.node (some 203) .nil .nil) .nil) (.node
  (some 391) .nil .nil)) (.node (some 258) (.node (some 14) .nil .nil) (.node (some 597) .nil
  .nil)))) (.node (some 331) (.node (some 283) (.node (some 267) (.node (some 361) (.node (some
  75) .nil .nil) .nil) (.node (some 263) .nil .nil)) (.node (some 117) (.node (some 329) (.node
  (some 587) .nil .nil) .nil) (.node (some 33) .nil .nil))) (.node (some 292) (.node (some 147)
  (.node (some 313) (.node (some 331) .nil .nil) .nil) (.node (some 143) .nil .nil)) (.node
  (some 386) (.node (some 288) .nil .nil) (.node (some 443) .nil .nil))))) (.node (some 420)
  (.node (some 267) (.node (some 147) (.node (some 133) (.node (some 297) (.node (some 11) .nil
  .nil) .nil) (.node (some 129) .nil .nil)) (.node (some 411) (.node (some 265) (.node (some
  523) .nil .nil) .nil) (.node (some 407) .nil .nil))) (.node (some 1) (.node (some 597) (.node
  (some 249) (.node (some 267) .nil .nil) .nil) (.node (some 111) .nil .nil)) (.node (some 322)
  (.node (some 1) .nil .nil) (.node (some 144) .nil .nil)))) (.node (some 395) (.node (some 347)
  (.node (some 331) (.node (some 424) (.node (some 139) .nil .nil) .nil) (.node (some 327) .nil
  .nil)) (.node (some 129) (.node (some 394) .nil .nil) (.node (some 50) .nil .nil))) (.node
  (some 356) (.node (some 283) (.node (some 377) (.node (some 395) .nil .nil) .nil) (.node (some
  279) .nil .nil)) (.node (some 110) (.node (some 352) .nil .nil) (.node (some 507) .nil
  .nil)))))) (.node (some 324) (.node (some 388) (.node (some 235) (.node (some 39) (.node (some
  112) (.node (some 265) (.node (some 34) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node
  (some 379) (.node (some 233) (.node (some 491) .nil .nil) .nil) (.node (some 375) .nil .nil)))
  (.node (some 0) (.node (some 438) (.node (some 145) (.node (some 235) .nil .nil) .nil) (.node
  (some 423) .nil .nil)) (.node (some 290) (.node (some 27) .nil .nil) (.node (some 146) .nil
  .nil)))) (.node (some 363) (.node (some 315) (.node (some 299) (.node (some 394) (.node (some
  107) .nil .nil) .nil) (.node (some 296) .nil .nil)) (.node (some 163) (.node (some 361) .nil
  .nil) (.node (some 44) .nil .nil))) (.node (some 324) (.node (some 251) (.node (some 345)
  (.node (some 363) .nil .nil) .nil) (.node (some 247) .nil .nil)) (.node (some 418) (.node
  (some 320) .nil .nil) (.node (some 475) .nil .nil))))) (.node (some 112) (.node (some 299)
  (.node (some 251) (.node (some 235) (.node (some 329) (.node (some 43) .nil .nil) .nil) (.node
  (some 1) .nil .nil)) (.node (some 0) (.node (some 297) (.node (some 555) .nil .nil) .nil)
  (.node (some 438) .nil .nil))) (.node (some 260) (.node (some 39) (.node (some 281) (.node
  (some 299) .nil .nil) .nil) (.node (some 35) .nil .nil)) (.node (some 354) (.node (some 256)
  .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 438) (.node (some 379) (.node (some 363)
  (.node (some 113) (.node (some 171) .nil .nil) .nil) (.node (some 359) .nil .nil)) (.node
  (some 1) (.node (some 424) .nil .nil) (.node (some 82) .nil .nil))) (.node (some 388) (.node
  (some 315) (.node (some 409) (.node (some 427) .nil .nil) .nil) (.node (some 311) .nil .nil))
  (.node (some 131) (.node (some 384) .nil .nil) (.node (some 539) .nil .nil))))))) (.node (some
  276) (.node (some 309) (.node (some 372) (.node (some 149) (.node (some 166) (.node (some 118)
  (.node (some 249) (.node (some 587) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some
  363) (.node (some 41) (.node (some 475) .nil .nil) .nil) (.node (some 359) .nil .nil))) (.node
  (some 426) (.node (some 411) (.node (some 129) (.node (some 219) .nil .nil) .nil) (.node (some
  407) .nil .nil)) (.node (some 274) (.node (some 41) .nil .nil) (.node (some 130) .nil .nil))))
  (.node (some 347) (.node (some 299) (.node (some 283) (.node (some 377) (.node (some 91) .nil
  .nil) .nil) (.node (some 279) .nil .nil)) (.node (some 111) (.node (some 345) .nil .nil)
  (.node (some 1) .nil .nil))) (.node (some 309) (.node (some 235) (.node (some 329) (.node
  (some 347) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 402) (.node (some 304)
  .nil .nil) (.node (some 459) .nil .nil))))) (.node (some 118) (.node (some 283) (.node (some
  235) (.node (some 149) (.node (some 313) (.node (some 27) .nil .nil) .nil) (.node (some 145)
  .nil .nil)) (.node (some 426) (.node (some 281) (.node (some 539) .nil .nil) .nil) (.node
  (some 423) .nil .nil))) (.node (some 244) (.node (some 166) (.node (some 265) (.node (some
  283) .nil .nil) .nil) (.node (some 162) .nil .nil)) (.node (some 338) (.node (some 240) .nil
  .nil) (.node (some 1) .nil .nil)))) (.node (some 411) (.node (some 363) (.node (some 347)
  (.node (some 119) (.node (some 155) .nil .nil) .nil) (.node (some 343) .nil .nil)) (.node
  (some 145) (.node (some 409) .nil .nil) (.node (some 66) .nil .nil))) (.node (some 372) (.node
  (some 299) (.node (some 394) (.node (some 411) .nil .nil) .nil) (.node (some 296) .nil .nil))
  (.node (some 162) (.node (some 368) .nil .nil) (.node (some 523) .nil .nil)))))) (.node (some
  340) (.node (some 404) (.node (some 251) (.node (some 131) (.node (some 164) (.node (some 281)
  (.node (some 1) .nil .nil) .nil) (.node (some 160) .nil .nil)) (.node (some 395) (.node (some
  249) (.node (some 507) .nil .nil) .nil) (.node (some 391) .nil .nil))) (.node (some 43) (.node
  (some 121) (.node (some 233) (.node (some 251) .nil .nil) .nil) (.node (some 117) .nil .nil))
  (.node (some 306) (.node (some 41) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 379)
  (.node (some 331) (.node (some 315) (.node (some 409) (.node (some 123) .nil .nil) .nil)
  (.node (some 311) .nil .nil)) (.node (some 34) (.node (some 377) .nil .nil) (.node (some 39)
  .nil .nil))) (.node (some 340) (.node (some 267) (.node (some 361) (.node (some 379) .nil
  .nil) .nil) (.node (some 263) .nil .nil)) (.node (some 116) (.node (some 336) .nil .nil)
  (.node (some 491) .nil .nil))))) (.node (some 164) (.node (some 315) (.node (some 267) (.node
  (some 251) (.node (some 345) (.node (some 59) .nil .nil) .nil) (.node (some 247) .nil .nil))
  (.node (some 43) (.node (some 313) (.node (some 571) .nil .nil) .nil) (.node (some 38) .nil
  .nil))) (.node (some 276) (.node (some 131) (.node (some 297) (.node (some 315) .nil .nil)
  .nil) (.node (some 1) .nil .nil)) (.node (some 371) (.node (some 272) .nil .nil) (.node (some
  31) .nil .nil)))) (.node (some 121) (.node (some 395) (.node (some 379) (.node (some 164)
  (.node (some 187) .nil .nil) .nil) (.node (some 375) .nil .nil)) (.node (some 242) (.node
  (some 37) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 404) (.node (some 331) (.node
  (some 424) (.node (some 443) .nil .nil) .nil) (.node (some 327) .nil .nil)) (.node (some 147)
  (.node (some 400) .nil .nil) (.node (some 555) .nil .nil))))))))))))
-- END trie

set_option maxRecDepth 100000 in
theorem phiTr_ok : phiTr.holds 0 phiT = true := by decide +kernel

theorem phiT_length : phiT.length = progN := by decide +kernel

/-- `m` with its pc map read from the trie: the same map. -/
def mF : RMap := { keepW := keptW, keepL := keptL, φ := fun p => (phiTr.idx progN p).getD 598 }

theorem m_eq : m = mF := by
  show RMap.mk keptW keptL m.φ = _
  unfold mF
  congr 1
  funext p
  rw [Tr.idx_eq phiTr_ok phiT_length]
  rfl

/-! ## The named places -/

/-- Where each of vnode.lean's operations begins: the instruction
after its test in the chain (the last, the path's, has none). -/
def goPc : List Nat := [3, 13, 20, 33, 48, 96, 109, 116, 129, 158, 168, 213, 223, 233, 441]

/-- A named place, by its text and the map. -/
def namedOK (mm : RMap) (p : Nat) (ins : Instr) : Bool :=
  match ins with
  | .assign x (.lit j) =>
      (x == "op" && mm.φ p == 1 && decide (j < 15) && mm.φ (p + 1) == goPc.getD j 0) ||
      (x == "lk" && j == 0 && mm.φ p == 234 && mm.φ (p + 1) == 235) ||
      (x == "t_" && j == 0 && mm.φ p == 424 && mm.φ (p + 1) == 437)
  | _ => false

/-- One instruction's check. -/
def insOK (mm : RMap) (p : Nat) (ins : Instr) : Bool :=
  stutterOK mm p ins || matchOK mm Vn.progL p ins || namedOK mm p ins

def cls (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => insOK m p ins
  | none => true

/-- A chunk's check, run down the chunk (model/Trie.lean). -/
theorem all_cls (lo n : Nat)
    (h : seqAll (fun p ins => insOK m p ins) lo ((progL.drop lo).take n) = true) :
    (List.range' lo n).all cls = true :=
  all_range'_seq (L := progL) (f := fun p ins => insOK m p ins)
    (fun p a hc => by simp only [cls, hc]) (fun p hc => by simp only [cls, hc]) h

macro "cls_chunk" : tactic =>
  `(tactic| (refine all_cls _ _ ?_; simp only [m_eq]; decide +kernel))

-- BEGIN chunks
set_option maxRecDepth 100000 in
theorem cls_chunk0 : (List.range' 0 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk1 : (List.range' 100 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk2 : (List.range' 200 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk3 : (List.range' 300 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk4 : (List.range' 400 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk5 : (List.range' 500 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk6 : (List.range' 600 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk7 : (List.range' 700 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk8 : (List.range' 800 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk9 : (List.range' 900 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk10 : (List.range' 1000 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk11 : (List.range' 1100 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk12 : (List.range' 1200 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk13 : (List.range' 1300 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk14 : (List.range' 1400 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk15 : (List.range' 1500 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk16 : (List.range' 1600 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk17 : (List.range' 1700 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk18 : (List.range' 1800 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk19 : (List.range' 1900 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk20 : (List.range' 2000 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk21 : (List.range' 2100 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk22 : (List.range' 2200 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk23 : (List.range' 2300 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk24 : (List.range' 2400 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk25 : (List.range' 2500 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk26 : (List.range' 2600 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk27 : (List.range' 2700 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk28 : (List.range' 2800 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk29 : (List.range' 2900 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk30 : (List.range' 3000 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk31 : (List.range' 3100 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk32 : (List.range' 3200 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk33 : (List.range' 3300 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk34 : (List.range' 3400 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk35 : (List.range' 3500 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk36 : (List.range' 3600 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk37 : (List.range' 3700 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk38 : (List.range' 3800 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk39 : (List.range' 3900 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk40 : (List.range' 4000 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk41 : (List.range' 4100 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk42 : (List.range' 4200 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk43 : (List.range' 4300 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk44 : (List.range' 4400 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk45 : (List.range' 4500 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk46 : (List.range' 4600 100).all cls = true := by cls_chunk
set_option maxRecDepth 100000 in
theorem cls_chunk47 : (List.range' 4700 61).all cls = true := by cls_chunk

theorem cls_chunk_all (p : Nat) (hp : p < 4761) : cls p = true := by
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
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 cls_chunk7 p (hmem 700 100 (by omega) (by omega))
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 cls_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 cls_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 cls_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 cls_chunk11 p (hmem 1100 100 (by omega) (by omega))
  by_cases h12 : p < 1300
  · exact List.all_eq_true.1 cls_chunk12 p (hmem 1200 100 (by omega) (by omega))
  by_cases h13 : p < 1400
  · exact List.all_eq_true.1 cls_chunk13 p (hmem 1300 100 (by omega) (by omega))
  by_cases h14 : p < 1500
  · exact List.all_eq_true.1 cls_chunk14 p (hmem 1400 100 (by omega) (by omega))
  by_cases h15 : p < 1600
  · exact List.all_eq_true.1 cls_chunk15 p (hmem 1500 100 (by omega) (by omega))
  by_cases h16 : p < 1700
  · exact List.all_eq_true.1 cls_chunk16 p (hmem 1600 100 (by omega) (by omega))
  by_cases h17 : p < 1800
  · exact List.all_eq_true.1 cls_chunk17 p (hmem 1700 100 (by omega) (by omega))
  by_cases h18 : p < 1900
  · exact List.all_eq_true.1 cls_chunk18 p (hmem 1800 100 (by omega) (by omega))
  by_cases h19 : p < 2000
  · exact List.all_eq_true.1 cls_chunk19 p (hmem 1900 100 (by omega) (by omega))
  by_cases h20 : p < 2100
  · exact List.all_eq_true.1 cls_chunk20 p (hmem 2000 100 (by omega) (by omega))
  by_cases h21 : p < 2200
  · exact List.all_eq_true.1 cls_chunk21 p (hmem 2100 100 (by omega) (by omega))
  by_cases h22 : p < 2300
  · exact List.all_eq_true.1 cls_chunk22 p (hmem 2200 100 (by omega) (by omega))
  by_cases h23 : p < 2400
  · exact List.all_eq_true.1 cls_chunk23 p (hmem 2300 100 (by omega) (by omega))
  by_cases h24 : p < 2500
  · exact List.all_eq_true.1 cls_chunk24 p (hmem 2400 100 (by omega) (by omega))
  by_cases h25 : p < 2600
  · exact List.all_eq_true.1 cls_chunk25 p (hmem 2500 100 (by omega) (by omega))
  by_cases h26 : p < 2700
  · exact List.all_eq_true.1 cls_chunk26 p (hmem 2600 100 (by omega) (by omega))
  by_cases h27 : p < 2800
  · exact List.all_eq_true.1 cls_chunk27 p (hmem 2700 100 (by omega) (by omega))
  by_cases h28 : p < 2900
  · exact List.all_eq_true.1 cls_chunk28 p (hmem 2800 100 (by omega) (by omega))
  by_cases h29 : p < 3000
  · exact List.all_eq_true.1 cls_chunk29 p (hmem 2900 100 (by omega) (by omega))
  by_cases h30 : p < 3100
  · exact List.all_eq_true.1 cls_chunk30 p (hmem 3000 100 (by omega) (by omega))
  by_cases h31 : p < 3200
  · exact List.all_eq_true.1 cls_chunk31 p (hmem 3100 100 (by omega) (by omega))
  by_cases h32 : p < 3300
  · exact List.all_eq_true.1 cls_chunk32 p (hmem 3200 100 (by omega) (by omega))
  by_cases h33 : p < 3400
  · exact List.all_eq_true.1 cls_chunk33 p (hmem 3300 100 (by omega) (by omega))
  by_cases h34 : p < 3500
  · exact List.all_eq_true.1 cls_chunk34 p (hmem 3400 100 (by omega) (by omega))
  by_cases h35 : p < 3600
  · exact List.all_eq_true.1 cls_chunk35 p (hmem 3500 100 (by omega) (by omega))
  by_cases h36 : p < 3700
  · exact List.all_eq_true.1 cls_chunk36 p (hmem 3600 100 (by omega) (by omega))
  by_cases h37 : p < 3800
  · exact List.all_eq_true.1 cls_chunk37 p (hmem 3700 100 (by omega) (by omega))
  by_cases h38 : p < 3900
  · exact List.all_eq_true.1 cls_chunk38 p (hmem 3800 100 (by omega) (by omega))
  by_cases h39 : p < 4000
  · exact List.all_eq_true.1 cls_chunk39 p (hmem 3900 100 (by omega) (by omega))
  by_cases h40 : p < 4100
  · exact List.all_eq_true.1 cls_chunk40 p (hmem 4000 100 (by omega) (by omega))
  by_cases h41 : p < 4200
  · exact List.all_eq_true.1 cls_chunk41 p (hmem 4100 100 (by omega) (by omega))
  by_cases h42 : p < 4300
  · exact List.all_eq_true.1 cls_chunk42 p (hmem 4200 100 (by omega) (by omega))
  by_cases h43 : p < 4400
  · exact List.all_eq_true.1 cls_chunk43 p (hmem 4300 100 (by omega) (by omega))
  by_cases h44 : p < 4500
  · exact List.all_eq_true.1 cls_chunk44 p (hmem 4400 100 (by omega) (by omega))
  by_cases h45 : p < 4600
  · exact List.all_eq_true.1 cls_chunk45 p (hmem 4500 100 (by omega) (by omega))
  by_cases h46 : p < 4700
  · exact List.all_eq_true.1 cls_chunk46 p (hmem 4600 100 (by omega) (by omega))
  exact List.all_eq_true.1 cls_chunk47 p (hmem 4700 61 (by omega) (by omega))
-- END chunks

/-! ## The empty hand

The places `handless` (ranges of pcs, inside the arms) are entered
only by the arm's test that both hands are empty, falling through, or
from one another by an instruction that does not assign `hv`. -/

/-- Whether an instruction assigns the local `x`. -/
def writesL (x : String) : Instr → Bool
  | .assign y _ | .load y _ | .fetchAdd y _ _ | .cas y _ _ _ | .xchg y _ _ | .choose y _ => y == x
  | _ => false

-- BEGIN handless
def handless : List (Nat × Nat) :=
  [(4, 213), (219, 254), (277, 277), (297, 494), (500, 540), (583, 583), (653, 653), (666, 666),
   (679, 679), (694, 694), (699, 699), (741, 741), (764, 764), (779, 779), (781, 781), (838,
   1045), (1051, 1086), (1109, 1109), (1129, 1326), (1332, 1372), (1415, 1415), (1485, 1485),
   (1498, 1498), (1511, 1511), (1526, 1526), (1531, 1531), (1573, 1573), (1596, 1596), (1611,
   1611), (1613, 1613), (1670, 1711), (1753, 1753), (1773, 1975), (1981, 2016), (2039, 2039),
   (2059, 2256), (2262, 2302), (2345, 2345), (2415, 2415), (2428, 2428), (2441, 2441), (2456,
   2456), (2461, 2461), (2503, 2503), (2526, 2526), (2541, 2541), (2543, 2543), (2600, 2800),
   (2889, 3097), (3103, 3138), (3161, 3161), (3181, 3378), (3384, 3424), (3467, 3467), (3537,
   3537), (3550, 3550), (3563, 3563), (3578, 3578), (3583, 3583), (3625, 3625), (3648, 3648),
   (3663, 3663), (3665, 3665), (3800, 3800), (3813, 3813), (3829, 3829), (3880, 3880), (3914,
   3914), (3943, 3962), (4006, 4006), (4011, 4011), (4053, 4053), (4076, 4076), (4089, 4089),
   (4103, 4103), (4223, 4223), (4236, 4236), (4252, 4252), (4303, 4303), (4341, 4341), (4371,
   4371), (4445, 4445), (4458, 4458), (4471, 4471), (4486, 4486), (4491, 4491), (4533, 4533),
   (4556, 4556), (4571, 4571), (4573, 4573), (4630, 4630), (4635, 4635), (4677, 4677), (4700,
   4700), (4713, 4713), (4727, 4727)]
-- END handless

def inHandless (p : Nat) : Bool := handless.any fun r => decide (r.1 ≤ p) && decide (p ≤ r.2)

/-- The arm's test, falling through. -/
def armTest : Cond := .and (.eq (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))

def handOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all fun q =>
    !inHandless q || (inHandless p && !writesL "hv" ins) ||
      (match ins with
       | .br c t => c == armTest && q == p + 1 && t != p + 1
       | _ => false)

def handAt (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => handOK p ins
  | none => true

theorem all_hand (lo n : Nat)
    (h : seqAll (fun p ins => handOK p ins) lo ((progL.drop lo).take n) = true) :
    (List.range' lo n).all handAt = true :=
  all_range'_seq (L := progL) (f := fun p ins => handOK p ins)
    (fun p a hc => by simp only [handAt, hc]) (fun p hc => by simp only [handAt, hc]) h

macro "hand_chunk" : tactic => `(tactic| (refine all_hand _ _ ?_; decide +kernel))

-- BEGIN handchunks
set_option maxRecDepth 100000 in
theorem hand_chunk0 : (List.range' 0 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk1 : (List.range' 100 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk2 : (List.range' 200 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk3 : (List.range' 300 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk4 : (List.range' 400 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk5 : (List.range' 500 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk6 : (List.range' 600 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk7 : (List.range' 700 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk8 : (List.range' 800 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk9 : (List.range' 900 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk10 : (List.range' 1000 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk11 : (List.range' 1100 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk12 : (List.range' 1200 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk13 : (List.range' 1300 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk14 : (List.range' 1400 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk15 : (List.range' 1500 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk16 : (List.range' 1600 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk17 : (List.range' 1700 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk18 : (List.range' 1800 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk19 : (List.range' 1900 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk20 : (List.range' 2000 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk21 : (List.range' 2100 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk22 : (List.range' 2200 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk23 : (List.range' 2300 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk24 : (List.range' 2400 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk25 : (List.range' 2500 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk26 : (List.range' 2600 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk27 : (List.range' 2700 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk28 : (List.range' 2800 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk29 : (List.range' 2900 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk30 : (List.range' 3000 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk31 : (List.range' 3100 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk32 : (List.range' 3200 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk33 : (List.range' 3300 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk34 : (List.range' 3400 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk35 : (List.range' 3500 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk36 : (List.range' 3600 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk37 : (List.range' 3700 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk38 : (List.range' 3800 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk39 : (List.range' 3900 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk40 : (List.range' 4000 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk41 : (List.range' 4100 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk42 : (List.range' 4200 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk43 : (List.range' 4300 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk44 : (List.range' 4400 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk45 : (List.range' 4500 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk46 : (List.range' 4600 100).all handAt = true := by hand_chunk
set_option maxRecDepth 100000 in
theorem hand_chunk47 : (List.range' 4700 61).all handAt = true := by hand_chunk

theorem hand_chunk_all (p : Nat) (hp : p < 4761) : handAt p = true := by
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 hand_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 hand_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 hand_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 hand_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 hand_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 hand_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 hand_chunk6 p (hmem 600 100 (by omega) (by omega))
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 hand_chunk7 p (hmem 700 100 (by omega) (by omega))
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 hand_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 hand_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 hand_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 hand_chunk11 p (hmem 1100 100 (by omega) (by omega))
  by_cases h12 : p < 1300
  · exact List.all_eq_true.1 hand_chunk12 p (hmem 1200 100 (by omega) (by omega))
  by_cases h13 : p < 1400
  · exact List.all_eq_true.1 hand_chunk13 p (hmem 1300 100 (by omega) (by omega))
  by_cases h14 : p < 1500
  · exact List.all_eq_true.1 hand_chunk14 p (hmem 1400 100 (by omega) (by omega))
  by_cases h15 : p < 1600
  · exact List.all_eq_true.1 hand_chunk15 p (hmem 1500 100 (by omega) (by omega))
  by_cases h16 : p < 1700
  · exact List.all_eq_true.1 hand_chunk16 p (hmem 1600 100 (by omega) (by omega))
  by_cases h17 : p < 1800
  · exact List.all_eq_true.1 hand_chunk17 p (hmem 1700 100 (by omega) (by omega))
  by_cases h18 : p < 1900
  · exact List.all_eq_true.1 hand_chunk18 p (hmem 1800 100 (by omega) (by omega))
  by_cases h19 : p < 2000
  · exact List.all_eq_true.1 hand_chunk19 p (hmem 1900 100 (by omega) (by omega))
  by_cases h20 : p < 2100
  · exact List.all_eq_true.1 hand_chunk20 p (hmem 2000 100 (by omega) (by omega))
  by_cases h21 : p < 2200
  · exact List.all_eq_true.1 hand_chunk21 p (hmem 2100 100 (by omega) (by omega))
  by_cases h22 : p < 2300
  · exact List.all_eq_true.1 hand_chunk22 p (hmem 2200 100 (by omega) (by omega))
  by_cases h23 : p < 2400
  · exact List.all_eq_true.1 hand_chunk23 p (hmem 2300 100 (by omega) (by omega))
  by_cases h24 : p < 2500
  · exact List.all_eq_true.1 hand_chunk24 p (hmem 2400 100 (by omega) (by omega))
  by_cases h25 : p < 2600
  · exact List.all_eq_true.1 hand_chunk25 p (hmem 2500 100 (by omega) (by omega))
  by_cases h26 : p < 2700
  · exact List.all_eq_true.1 hand_chunk26 p (hmem 2600 100 (by omega) (by omega))
  by_cases h27 : p < 2800
  · exact List.all_eq_true.1 hand_chunk27 p (hmem 2700 100 (by omega) (by omega))
  by_cases h28 : p < 2900
  · exact List.all_eq_true.1 hand_chunk28 p (hmem 2800 100 (by omega) (by omega))
  by_cases h29 : p < 3000
  · exact List.all_eq_true.1 hand_chunk29 p (hmem 2900 100 (by omega) (by omega))
  by_cases h30 : p < 3100
  · exact List.all_eq_true.1 hand_chunk30 p (hmem 3000 100 (by omega) (by omega))
  by_cases h31 : p < 3200
  · exact List.all_eq_true.1 hand_chunk31 p (hmem 3100 100 (by omega) (by omega))
  by_cases h32 : p < 3300
  · exact List.all_eq_true.1 hand_chunk32 p (hmem 3200 100 (by omega) (by omega))
  by_cases h33 : p < 3400
  · exact List.all_eq_true.1 hand_chunk33 p (hmem 3300 100 (by omega) (by omega))
  by_cases h34 : p < 3500
  · exact List.all_eq_true.1 hand_chunk34 p (hmem 3400 100 (by omega) (by omega))
  by_cases h35 : p < 3600
  · exact List.all_eq_true.1 hand_chunk35 p (hmem 3500 100 (by omega) (by omega))
  by_cases h36 : p < 3700
  · exact List.all_eq_true.1 hand_chunk36 p (hmem 3600 100 (by omega) (by omega))
  by_cases h37 : p < 3800
  · exact List.all_eq_true.1 hand_chunk37 p (hmem 3700 100 (by omega) (by omega))
  by_cases h38 : p < 3900
  · exact List.all_eq_true.1 hand_chunk38 p (hmem 3800 100 (by omega) (by omega))
  by_cases h39 : p < 4000
  · exact List.all_eq_true.1 hand_chunk39 p (hmem 3900 100 (by omega) (by omega))
  by_cases h40 : p < 4100
  · exact List.all_eq_true.1 hand_chunk40 p (hmem 4000 100 (by omega) (by omega))
  by_cases h41 : p < 4200
  · exact List.all_eq_true.1 hand_chunk41 p (hmem 4100 100 (by omega) (by omega))
  by_cases h42 : p < 4300
  · exact List.all_eq_true.1 hand_chunk42 p (hmem 4200 100 (by omega) (by omega))
  by_cases h43 : p < 4400
  · exact List.all_eq_true.1 hand_chunk43 p (hmem 4300 100 (by omega) (by omega))
  by_cases h44 : p < 4500
  · exact List.all_eq_true.1 hand_chunk44 p (hmem 4400 100 (by omega) (by omega))
  by_cases h45 : p < 4600
  · exact List.all_eq_true.1 hand_chunk45 p (hmem 4500 100 (by omega) (by omega))
  by_cases h46 : p < 4700
  · exact List.all_eq_true.1 hand_chunk46 p (hmem 4600 100 (by omega) (by omega))
  exact List.all_eq_true.1 hand_chunk47 p (hmem 4700 61 (by omega) (by omega))
-- END handchunks

/-- Every place where the test's program tests for a start it was
not handed is one of them. -/
def nsOK (p : Nat) (ins : Instr) : Bool := ins != .assign "t_" (.lit 0) || inHandless p

set_option maxRecDepth 1000000 in
theorem noStart_handless : seqAll nsOK 0 progL = true := by decide +kernel

/-! ## A vnode in use

Two more sets of places, for `use_live` (files/calls_vn_sim.lean).
`cvR`: entered only by the assignment `cv = hv` (the caller's vnode
is the hand's: after `vn_resolve`, after `file_vnode_get`), or from
one another by an instruction that assigns neither. `useR`: entered
only from a place of `cvR` by the caller's own test that its vnode
is not NULL, on the side where it is not, or from one another
likewise. Every use of a vnode (`vn_stat`, `vn_access`,
`vn_readlink`: the `choose` of the use's result) is a place of
`useR`, and stands where vnode.lean's program is at its loop's top
(`uses_ok`). -/

-- BEGIN use
def cvR : List (Nat × Nat) :=
  [(68, 68), (81, 81), (94, 94), (109, 109), (114, 114), (156, 156), (179, 179), (194, 194),
   (196, 196), (260, 295), (349, 349), (362, 362), (375, 375), (390, 390), (395, 395), (437,
   437), (460, 460), (475, 475), (477, 477), (546, 554), (570, 570), (583, 583), (653, 653),
   (666, 666), (679, 679), (694, 694), (699, 699), (741, 741), (764, 764), (779, 779), (781,
   781), (817, 822), (900, 900), (913, 913), (926, 926), (941, 941), (946, 946), (988, 988),
   (1011, 1011), (1026, 1026), (1028, 1028), (1092, 1127), (1181, 1181), (1194, 1194), (1207,
   1207), (1222, 1222), (1227, 1227), (1269, 1269), (1292, 1292), (1307, 1307), (1309, 1309),
   (1378, 1386), (1402, 1402), (1415, 1415), (1485, 1485), (1498, 1498), (1511, 1511), (1526,
   1526), (1531, 1531), (1573, 1573), (1596, 1596), (1611, 1611), (1613, 1613), (1649, 1654),
   (1717, 1727), (1753, 1753), (1830, 1830), (1843, 1843), (1856, 1856), (1871, 1871), (1876,
   1876), (1918, 1918), (1941, 1941), (1956, 1956), (1958, 1958), (2022, 2057), (2111, 2111),
   (2124, 2124), (2137, 2137), (2152, 2152), (2157, 2157), (2199, 2199), (2222, 2222), (2237,
   2237), (2239, 2239), (2308, 2316), (2332, 2332), (2345, 2345), (2415, 2415), (2428, 2428),
   (2441, 2441), (2456, 2456), (2461, 2461), (2503, 2503), (2526, 2526), (2541, 2541), (2543,
   2543), (2579, 2584), (2655, 2655), (2668, 2668), (2681, 2681), (2696, 2696), (2701, 2701),
   (2743, 2743), (2766, 2766), (2781, 2781), (2783, 2783), (2806, 2812), (2828, 2840), (2952,
   2952), (2965, 2965), (2978, 2978), (2993, 2993), (2998, 2998), (3040, 3040), (3063, 3063),
   (3078, 3078), (3080, 3080), (3144, 3179), (3233, 3233), (3246, 3246), (3259, 3259), (3274,
   3274), (3279, 3279), (3321, 3321), (3344, 3344), (3359, 3359), (3361, 3361), (3430, 3438),
   (3454, 3454), (3467, 3467), (3537, 3537), (3550, 3550), (3563, 3563), (3578, 3578), (3583,
   3583), (3625, 3625), (3648, 3648), (3663, 3663), (3665, 3665), (3701, 3707), (3723, 3728),
   (3744, 3749), (3765, 3770), (3786, 3842), (3880, 3880), (3914, 3914), (3936, 3941), (4006,
   4006), (4011, 4011), (4053, 4053), (4076, 4076), (4089, 4089), (4103, 4103), (4223, 4223),
   (4236, 4236), (4252, 4252), (4303, 4303), (4341, 4341), (4371, 4371), (4445, 4445), (4458,
   4458), (4471, 4471), (4486, 4486), (4491, 4491), (4533, 4533), (4556, 4556), (4571, 4571),
   (4573, 4573), (4630, 4630), (4635, 4635), (4677, 4677), (4700, 4700), (4713, 4713), (4727,
   4727)]
def useR : List (Nat × Nat) :=
  [(68, 68), (81, 81), (94, 94), (109, 109), (114, 114), (156, 156), (179, 179), (194, 194),
   (196, 196), (263, 264), (277, 277), (349, 349), (362, 362), (375, 375), (390, 390), (395,
   395), (437, 437), (460, 460), (475, 475), (477, 477), (549, 554), (570, 570), (583, 583),
   (653, 653), (666, 666), (679, 679), (694, 694), (699, 699), (741, 741), (764, 764), (779,
   779), (781, 781), (818, 822), (900, 900), (913, 913), (926, 926), (941, 941), (946, 946),
   (988, 988), (1011, 1011), (1026, 1026), (1028, 1028), (1095, 1096), (1109, 1109), (1181,
   1181), (1194, 1194), (1207, 1207), (1222, 1222), (1227, 1227), (1269, 1269), (1292, 1292),
   (1307, 1307), (1309, 1309), (1381, 1386), (1402, 1402), (1415, 1415), (1485, 1485), (1498,
   1498), (1511, 1511), (1526, 1526), (1531, 1531), (1573, 1573), (1596, 1596), (1611, 1611),
   (1613, 1613), (1650, 1654), (1720, 1727), (1753, 1753), (1830, 1830), (1843, 1843), (1856,
   1856), (1871, 1871), (1876, 1876), (1918, 1918), (1941, 1941), (1956, 1956), (1958, 1958),
   (2025, 2026), (2039, 2039), (2111, 2111), (2124, 2124), (2137, 2137), (2152, 2152), (2157,
   2157), (2199, 2199), (2222, 2222), (2237, 2237), (2239, 2239), (2311, 2316), (2332, 2332),
   (2345, 2345), (2415, 2415), (2428, 2428), (2441, 2441), (2456, 2456), (2461, 2461), (2503,
   2503), (2526, 2526), (2541, 2541), (2543, 2543), (2580, 2584), (2655, 2655), (2668, 2668),
   (2681, 2681), (2696, 2696), (2701, 2701), (2743, 2743), (2766, 2766), (2781, 2781), (2783,
   2783), (2952, 2952), (2965, 2965), (2978, 2978), (2993, 2993), (2998, 2998), (3040, 3040),
   (3063, 3063), (3078, 3078), (3080, 3080), (3147, 3148), (3161, 3161), (3233, 3233), (3246,
   3246), (3259, 3259), (3274, 3274), (3279, 3279), (3321, 3321), (3344, 3344), (3359, 3359),
   (3361, 3361), (3433, 3438), (3454, 3454), (3467, 3467), (3537, 3537), (3550, 3550), (3563,
   3563), (3578, 3578), (3583, 3583), (3625, 3625), (3648, 3648), (3663, 3663), (3665, 3665),
   (3702, 3707), (3723, 3728), (3744, 3749), (3765, 3770), (3786, 3842), (3880, 3880), (3914,
   3914), (4006, 4006), (4011, 4011), (4053, 4053), (4076, 4076), (4089, 4089), (4103, 4103),
   (4223, 4223), (4236, 4236), (4252, 4252), (4303, 4303), (4341, 4341), (4371, 4371), (4445,
   4445), (4458, 4458), (4471, 4471), (4486, 4486), (4491, 4491), (4533, 4533), (4556, 4556),
   (4571, 4571), (4573, 4573), (4630, 4630), (4635, 4635), (4677, 4677), (4700, 4700), (4713,
   4713), (4727, 4727)]
-- END use

def inR (R : List (Nat × Nat)) (p : Nat) : Bool := R.any fun r => decide (r.1 ≤ p) && decide (p ≤ r.2)

/-- The places `R` are entered only by an edge `E` admits, or from
inside by an instruction that assigns none of `xs`
(files/calls_fd_tab.lean's `regOK`). -/
def regOK (R : Nat → Bool) (xs : List String) (E : Nat → Instr → Nat → Bool) (p : Nat)
    (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all fun q =>
    !R q || (R p && xs.all (fun x => !writesL x ins)) || E p ins q

def eCv (_ : Nat) (ins : Instr) (_ : Nat) : Bool := ins == .assign "cv" (.var "hv")

def eUse (p : Nat) (ins : Instr) (q : Nat) : Bool :=
  inR cvR p &&
    match ins with
    | .br c t =>
        (c == .ne (.var "cv") (.sym "NULL" 0) && q == p + 1 && t != p + 1) ||
        (c == .eq (.var "cv") (.sym "NULL" 0) && q == t && t != p + 1)
    | _ => false

def cvOK (p : Nat) (ins : Instr) : Bool := regOK (inR cvR) ["cv", "hv"] eCv p ins
def useOK (p : Nat) (ins : Instr) : Bool := regOK (inR useR) ["cv", "hv"] eUse p ins

def cvAt (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => cvOK p ins
  | none => true
def useAt (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => useOK p ins
  | none => true

theorem all_cv (lo n : Nat) (h : seqAll (fun p ins => cvOK p ins) lo ((progL.drop lo).take n) = true) :
    (List.range' lo n).all cvAt = true :=
  all_range'_seq (L := progL) (f := fun p ins => cvOK p ins)
    (fun p a hc => by simp only [cvAt, hc]) (fun p hc => by simp only [cvAt, hc]) h
theorem all_use (lo n : Nat) (h : seqAll (fun p ins => useOK p ins) lo ((progL.drop lo).take n) = true) :
    (List.range' lo n).all useAt = true :=
  all_range'_seq (L := progL) (f := fun p ins => useOK p ins)
    (fun p a hc => by simp only [useAt, hc]) (fun p hc => by simp only [useAt, hc]) h

macro "cv_chunk" : tactic => `(tactic| (refine all_cv _ _ ?_; decide +kernel))
macro "use_chunk" : tactic => `(tactic| (refine all_use _ _ ?_; decide +kernel))

-- BEGIN usechunks
set_option maxRecDepth 100000 in
theorem cv_chunk0 : (List.range' 0 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk1 : (List.range' 100 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk2 : (List.range' 200 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk3 : (List.range' 300 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk4 : (List.range' 400 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk5 : (List.range' 500 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk6 : (List.range' 600 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk7 : (List.range' 700 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk8 : (List.range' 800 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk9 : (List.range' 900 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk10 : (List.range' 1000 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk11 : (List.range' 1100 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk12 : (List.range' 1200 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk13 : (List.range' 1300 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk14 : (List.range' 1400 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk15 : (List.range' 1500 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk16 : (List.range' 1600 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk17 : (List.range' 1700 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk18 : (List.range' 1800 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk19 : (List.range' 1900 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk20 : (List.range' 2000 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk21 : (List.range' 2100 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk22 : (List.range' 2200 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk23 : (List.range' 2300 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk24 : (List.range' 2400 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk25 : (List.range' 2500 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk26 : (List.range' 2600 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk27 : (List.range' 2700 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk28 : (List.range' 2800 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk29 : (List.range' 2900 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk30 : (List.range' 3000 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk31 : (List.range' 3100 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk32 : (List.range' 3200 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk33 : (List.range' 3300 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk34 : (List.range' 3400 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk35 : (List.range' 3500 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk36 : (List.range' 3600 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk37 : (List.range' 3700 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk38 : (List.range' 3800 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk39 : (List.range' 3900 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk40 : (List.range' 4000 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk41 : (List.range' 4100 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk42 : (List.range' 4200 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk43 : (List.range' 4300 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk44 : (List.range' 4400 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk45 : (List.range' 4500 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk46 : (List.range' 4600 100).all cvAt = true := by cv_chunk
set_option maxRecDepth 100000 in
theorem cv_chunk47 : (List.range' 4700 61).all cvAt = true := by cv_chunk

theorem cv_chunk_all (p : Nat) (hp : p < 4761) : cvAt p = true := by
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 cv_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 cv_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 cv_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 cv_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 cv_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 cv_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 cv_chunk6 p (hmem 600 100 (by omega) (by omega))
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 cv_chunk7 p (hmem 700 100 (by omega) (by omega))
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 cv_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 cv_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 cv_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 cv_chunk11 p (hmem 1100 100 (by omega) (by omega))
  by_cases h12 : p < 1300
  · exact List.all_eq_true.1 cv_chunk12 p (hmem 1200 100 (by omega) (by omega))
  by_cases h13 : p < 1400
  · exact List.all_eq_true.1 cv_chunk13 p (hmem 1300 100 (by omega) (by omega))
  by_cases h14 : p < 1500
  · exact List.all_eq_true.1 cv_chunk14 p (hmem 1400 100 (by omega) (by omega))
  by_cases h15 : p < 1600
  · exact List.all_eq_true.1 cv_chunk15 p (hmem 1500 100 (by omega) (by omega))
  by_cases h16 : p < 1700
  · exact List.all_eq_true.1 cv_chunk16 p (hmem 1600 100 (by omega) (by omega))
  by_cases h17 : p < 1800
  · exact List.all_eq_true.1 cv_chunk17 p (hmem 1700 100 (by omega) (by omega))
  by_cases h18 : p < 1900
  · exact List.all_eq_true.1 cv_chunk18 p (hmem 1800 100 (by omega) (by omega))
  by_cases h19 : p < 2000
  · exact List.all_eq_true.1 cv_chunk19 p (hmem 1900 100 (by omega) (by omega))
  by_cases h20 : p < 2100
  · exact List.all_eq_true.1 cv_chunk20 p (hmem 2000 100 (by omega) (by omega))
  by_cases h21 : p < 2200
  · exact List.all_eq_true.1 cv_chunk21 p (hmem 2100 100 (by omega) (by omega))
  by_cases h22 : p < 2300
  · exact List.all_eq_true.1 cv_chunk22 p (hmem 2200 100 (by omega) (by omega))
  by_cases h23 : p < 2400
  · exact List.all_eq_true.1 cv_chunk23 p (hmem 2300 100 (by omega) (by omega))
  by_cases h24 : p < 2500
  · exact List.all_eq_true.1 cv_chunk24 p (hmem 2400 100 (by omega) (by omega))
  by_cases h25 : p < 2600
  · exact List.all_eq_true.1 cv_chunk25 p (hmem 2500 100 (by omega) (by omega))
  by_cases h26 : p < 2700
  · exact List.all_eq_true.1 cv_chunk26 p (hmem 2600 100 (by omega) (by omega))
  by_cases h27 : p < 2800
  · exact List.all_eq_true.1 cv_chunk27 p (hmem 2700 100 (by omega) (by omega))
  by_cases h28 : p < 2900
  · exact List.all_eq_true.1 cv_chunk28 p (hmem 2800 100 (by omega) (by omega))
  by_cases h29 : p < 3000
  · exact List.all_eq_true.1 cv_chunk29 p (hmem 2900 100 (by omega) (by omega))
  by_cases h30 : p < 3100
  · exact List.all_eq_true.1 cv_chunk30 p (hmem 3000 100 (by omega) (by omega))
  by_cases h31 : p < 3200
  · exact List.all_eq_true.1 cv_chunk31 p (hmem 3100 100 (by omega) (by omega))
  by_cases h32 : p < 3300
  · exact List.all_eq_true.1 cv_chunk32 p (hmem 3200 100 (by omega) (by omega))
  by_cases h33 : p < 3400
  · exact List.all_eq_true.1 cv_chunk33 p (hmem 3300 100 (by omega) (by omega))
  by_cases h34 : p < 3500
  · exact List.all_eq_true.1 cv_chunk34 p (hmem 3400 100 (by omega) (by omega))
  by_cases h35 : p < 3600
  · exact List.all_eq_true.1 cv_chunk35 p (hmem 3500 100 (by omega) (by omega))
  by_cases h36 : p < 3700
  · exact List.all_eq_true.1 cv_chunk36 p (hmem 3600 100 (by omega) (by omega))
  by_cases h37 : p < 3800
  · exact List.all_eq_true.1 cv_chunk37 p (hmem 3700 100 (by omega) (by omega))
  by_cases h38 : p < 3900
  · exact List.all_eq_true.1 cv_chunk38 p (hmem 3800 100 (by omega) (by omega))
  by_cases h39 : p < 4000
  · exact List.all_eq_true.1 cv_chunk39 p (hmem 3900 100 (by omega) (by omega))
  by_cases h40 : p < 4100
  · exact List.all_eq_true.1 cv_chunk40 p (hmem 4000 100 (by omega) (by omega))
  by_cases h41 : p < 4200
  · exact List.all_eq_true.1 cv_chunk41 p (hmem 4100 100 (by omega) (by omega))
  by_cases h42 : p < 4300
  · exact List.all_eq_true.1 cv_chunk42 p (hmem 4200 100 (by omega) (by omega))
  by_cases h43 : p < 4400
  · exact List.all_eq_true.1 cv_chunk43 p (hmem 4300 100 (by omega) (by omega))
  by_cases h44 : p < 4500
  · exact List.all_eq_true.1 cv_chunk44 p (hmem 4400 100 (by omega) (by omega))
  by_cases h45 : p < 4600
  · exact List.all_eq_true.1 cv_chunk45 p (hmem 4500 100 (by omega) (by omega))
  by_cases h46 : p < 4700
  · exact List.all_eq_true.1 cv_chunk46 p (hmem 4600 100 (by omega) (by omega))
  exact List.all_eq_true.1 cv_chunk47 p (hmem 4700 61 (by omega) (by omega))

set_option maxRecDepth 100000 in
theorem use_chunk0 : (List.range' 0 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk1 : (List.range' 100 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk2 : (List.range' 200 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk3 : (List.range' 300 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk4 : (List.range' 400 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk5 : (List.range' 500 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk6 : (List.range' 600 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk7 : (List.range' 700 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk8 : (List.range' 800 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk9 : (List.range' 900 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk10 : (List.range' 1000 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk11 : (List.range' 1100 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk12 : (List.range' 1200 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk13 : (List.range' 1300 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk14 : (List.range' 1400 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk15 : (List.range' 1500 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk16 : (List.range' 1600 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk17 : (List.range' 1700 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk18 : (List.range' 1800 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk19 : (List.range' 1900 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk20 : (List.range' 2000 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk21 : (List.range' 2100 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk22 : (List.range' 2200 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk23 : (List.range' 2300 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk24 : (List.range' 2400 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk25 : (List.range' 2500 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk26 : (List.range' 2600 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk27 : (List.range' 2700 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk28 : (List.range' 2800 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk29 : (List.range' 2900 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk30 : (List.range' 3000 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk31 : (List.range' 3100 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk32 : (List.range' 3200 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk33 : (List.range' 3300 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk34 : (List.range' 3400 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk35 : (List.range' 3500 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk36 : (List.range' 3600 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk37 : (List.range' 3700 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk38 : (List.range' 3800 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk39 : (List.range' 3900 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk40 : (List.range' 4000 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk41 : (List.range' 4100 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk42 : (List.range' 4200 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk43 : (List.range' 4300 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk44 : (List.range' 4400 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk45 : (List.range' 4500 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk46 : (List.range' 4600 100).all useAt = true := by use_chunk
set_option maxRecDepth 100000 in
theorem use_chunk47 : (List.range' 4700 61).all useAt = true := by use_chunk

theorem use_chunk_all (p : Nat) (hp : p < 4761) : useAt p = true := by
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 use_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 use_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 use_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 use_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 use_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 use_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 use_chunk6 p (hmem 600 100 (by omega) (by omega))
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 use_chunk7 p (hmem 700 100 (by omega) (by omega))
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 use_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 use_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 use_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 use_chunk11 p (hmem 1100 100 (by omega) (by omega))
  by_cases h12 : p < 1300
  · exact List.all_eq_true.1 use_chunk12 p (hmem 1200 100 (by omega) (by omega))
  by_cases h13 : p < 1400
  · exact List.all_eq_true.1 use_chunk13 p (hmem 1300 100 (by omega) (by omega))
  by_cases h14 : p < 1500
  · exact List.all_eq_true.1 use_chunk14 p (hmem 1400 100 (by omega) (by omega))
  by_cases h15 : p < 1600
  · exact List.all_eq_true.1 use_chunk15 p (hmem 1500 100 (by omega) (by omega))
  by_cases h16 : p < 1700
  · exact List.all_eq_true.1 use_chunk16 p (hmem 1600 100 (by omega) (by omega))
  by_cases h17 : p < 1800
  · exact List.all_eq_true.1 use_chunk17 p (hmem 1700 100 (by omega) (by omega))
  by_cases h18 : p < 1900
  · exact List.all_eq_true.1 use_chunk18 p (hmem 1800 100 (by omega) (by omega))
  by_cases h19 : p < 2000
  · exact List.all_eq_true.1 use_chunk19 p (hmem 1900 100 (by omega) (by omega))
  by_cases h20 : p < 2100
  · exact List.all_eq_true.1 use_chunk20 p (hmem 2000 100 (by omega) (by omega))
  by_cases h21 : p < 2200
  · exact List.all_eq_true.1 use_chunk21 p (hmem 2100 100 (by omega) (by omega))
  by_cases h22 : p < 2300
  · exact List.all_eq_true.1 use_chunk22 p (hmem 2200 100 (by omega) (by omega))
  by_cases h23 : p < 2400
  · exact List.all_eq_true.1 use_chunk23 p (hmem 2300 100 (by omega) (by omega))
  by_cases h24 : p < 2500
  · exact List.all_eq_true.1 use_chunk24 p (hmem 2400 100 (by omega) (by omega))
  by_cases h25 : p < 2600
  · exact List.all_eq_true.1 use_chunk25 p (hmem 2500 100 (by omega) (by omega))
  by_cases h26 : p < 2700
  · exact List.all_eq_true.1 use_chunk26 p (hmem 2600 100 (by omega) (by omega))
  by_cases h27 : p < 2800
  · exact List.all_eq_true.1 use_chunk27 p (hmem 2700 100 (by omega) (by omega))
  by_cases h28 : p < 2900
  · exact List.all_eq_true.1 use_chunk28 p (hmem 2800 100 (by omega) (by omega))
  by_cases h29 : p < 3000
  · exact List.all_eq_true.1 use_chunk29 p (hmem 2900 100 (by omega) (by omega))
  by_cases h30 : p < 3100
  · exact List.all_eq_true.1 use_chunk30 p (hmem 3000 100 (by omega) (by omega))
  by_cases h31 : p < 3200
  · exact List.all_eq_true.1 use_chunk31 p (hmem 3100 100 (by omega) (by omega))
  by_cases h32 : p < 3300
  · exact List.all_eq_true.1 use_chunk32 p (hmem 3200 100 (by omega) (by omega))
  by_cases h33 : p < 3400
  · exact List.all_eq_true.1 use_chunk33 p (hmem 3300 100 (by omega) (by omega))
  by_cases h34 : p < 3500
  · exact List.all_eq_true.1 use_chunk34 p (hmem 3400 100 (by omega) (by omega))
  by_cases h35 : p < 3600
  · exact List.all_eq_true.1 use_chunk35 p (hmem 3500 100 (by omega) (by omega))
  by_cases h36 : p < 3700
  · exact List.all_eq_true.1 use_chunk36 p (hmem 3600 100 (by omega) (by omega))
  by_cases h37 : p < 3800
  · exact List.all_eq_true.1 use_chunk37 p (hmem 3700 100 (by omega) (by omega))
  by_cases h38 : p < 3900
  · exact List.all_eq_true.1 use_chunk38 p (hmem 3800 100 (by omega) (by omega))
  by_cases h39 : p < 4000
  · exact List.all_eq_true.1 use_chunk39 p (hmem 3900 100 (by omega) (by omega))
  by_cases h40 : p < 4100
  · exact List.all_eq_true.1 use_chunk40 p (hmem 4000 100 (by omega) (by omega))
  by_cases h41 : p < 4200
  · exact List.all_eq_true.1 use_chunk41 p (hmem 4100 100 (by omega) (by omega))
  by_cases h42 : p < 4300
  · exact List.all_eq_true.1 use_chunk42 p (hmem 4200 100 (by omega) (by omega))
  by_cases h43 : p < 4400
  · exact List.all_eq_true.1 use_chunk43 p (hmem 4300 100 (by omega) (by omega))
  by_cases h44 : p < 4500
  · exact List.all_eq_true.1 use_chunk44 p (hmem 4400 100 (by omega) (by omega))
  by_cases h45 : p < 4600
  · exact List.all_eq_true.1 use_chunk45 p (hmem 4500 100 (by omega) (by omega))
  by_cases h46 : p < 4700
  · exact List.all_eq_true.1 use_chunk46 p (hmem 4600 100 (by omega) (by omega))
  exact List.all_eq_true.1 use_chunk47 p (hmem 4700 61 (by omega) (by omega))
-- END usechunks

/-! ## sys_getcwd's use

`cwdR`: the places entered only by the assignment `cwd = hv`
(`fscontext_cwd`'s answer is the hand's vnode), or from one another
by an instruction that assigns neither. The use (`vfs_path_of`: the
`choose` of its result) is one of them and stands where vnode.lean's
program is at its loop's top (`paths_ok`). -/

-- BEGIN cwd
def cwdR : List (Nat × Nat) :=
  [(68, 68), (81, 81), (94, 94), (109, 109), (114, 114), (156, 156), (179, 179), (194, 194),
   (196, 196), (277, 277), (349, 349), (362, 362), (375, 375), (390, 390), (395, 395), (437,
   437), (460, 460), (475, 475), (477, 477), (583, 583), (653, 653), (666, 666), (679, 679),
   (694, 694), (699, 699), (741, 741), (764, 764), (779, 779), (781, 781), (900, 900), (913,
   913), (926, 926), (941, 941), (946, 946), (988, 988), (1011, 1011), (1026, 1026), (1028,
   1028), (1109, 1109), (1181, 1181), (1194, 1194), (1207, 1207), (1222, 1222), (1227, 1227),
   (1269, 1269), (1292, 1292), (1307, 1307), (1309, 1309), (1415, 1415), (1485, 1485), (1498,
   1498), (1511, 1511), (1526, 1526), (1531, 1531), (1573, 1573), (1596, 1596), (1611, 1611),
   (1613, 1613), (1753, 1753), (1830, 1830), (1843, 1843), (1856, 1856), (1871, 1871), (1876,
   1876), (1918, 1918), (1941, 1941), (1956, 1956), (1958, 1958), (2039, 2039), (2111, 2111),
   (2124, 2124), (2137, 2137), (2152, 2152), (2157, 2157), (2199, 2199), (2222, 2222), (2237,
   2237), (2239, 2239), (2345, 2345), (2415, 2415), (2428, 2428), (2441, 2441), (2456, 2456),
   (2461, 2461), (2503, 2503), (2526, 2526), (2541, 2541), (2543, 2543), (2655, 2655), (2668,
   2668), (2681, 2681), (2696, 2696), (2701, 2701), (2743, 2743), (2766, 2766), (2781, 2781),
   (2783, 2783), (2952, 2952), (2965, 2965), (2978, 2978), (2993, 2993), (2998, 2998), (3040,
   3040), (3063, 3063), (3078, 3078), (3080, 3080), (3161, 3161), (3233, 3233), (3246, 3246),
   (3259, 3259), (3274, 3274), (3279, 3279), (3321, 3321), (3344, 3344), (3359, 3359), (3361,
   3361), (3467, 3467), (3537, 3537), (3550, 3550), (3563, 3563), (3578, 3578), (3583, 3583),
   (3625, 3625), (3648, 3648), (3663, 3663), (3665, 3665), (3800, 3800), (3813, 3813), (3829,
   3829), (3880, 3880), (3914, 3914), (3979, 4143), (4223, 4223), (4236, 4236), (4252, 4252),
   (4303, 4303), (4341, 4341), (4371, 4371), (4445, 4445), (4458, 4458), (4471, 4471), (4486,
   4486), (4491, 4491), (4533, 4533), (4556, 4556), (4571, 4571), (4573, 4573), (4630, 4630),
   (4635, 4635), (4677, 4677), (4700, 4700), (4713, 4713), (4727, 4727)]
-- END cwd

def eCwd (_ : Nat) (ins : Instr) (_ : Nat) : Bool := ins == .assign "cwd" (.var "hv")

def cwdOK (p : Nat) (ins : Instr) : Bool := regOK (inR cwdR) ["cwd", "hv"] eCwd p ins

def cwdAt (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => cwdOK p ins
  | none => true

theorem all_cwd (lo n : Nat) (h : seqAll (fun p ins => cwdOK p ins) lo ((progL.drop lo).take n) = true) :
    (List.range' lo n).all cwdAt = true :=
  all_range'_seq (L := progL) (f := fun p ins => cwdOK p ins)
    (fun p a hc => by simp only [cwdAt, hc]) (fun p hc => by simp only [cwdAt, hc]) h

macro "cwd_chunk" : tactic => `(tactic| (refine all_cwd _ _ ?_; decide +kernel))

-- BEGIN cwdchunks
set_option maxRecDepth 100000 in
theorem cwd_chunk0 : (List.range' 0 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk1 : (List.range' 100 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk2 : (List.range' 200 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk3 : (List.range' 300 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk4 : (List.range' 400 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk5 : (List.range' 500 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk6 : (List.range' 600 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk7 : (List.range' 700 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk8 : (List.range' 800 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk9 : (List.range' 900 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk10 : (List.range' 1000 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk11 : (List.range' 1100 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk12 : (List.range' 1200 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk13 : (List.range' 1300 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk14 : (List.range' 1400 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk15 : (List.range' 1500 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk16 : (List.range' 1600 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk17 : (List.range' 1700 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk18 : (List.range' 1800 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk19 : (List.range' 1900 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk20 : (List.range' 2000 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk21 : (List.range' 2100 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk22 : (List.range' 2200 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk23 : (List.range' 2300 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk24 : (List.range' 2400 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk25 : (List.range' 2500 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk26 : (List.range' 2600 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk27 : (List.range' 2700 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk28 : (List.range' 2800 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk29 : (List.range' 2900 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk30 : (List.range' 3000 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk31 : (List.range' 3100 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk32 : (List.range' 3200 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk33 : (List.range' 3300 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk34 : (List.range' 3400 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk35 : (List.range' 3500 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk36 : (List.range' 3600 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk37 : (List.range' 3700 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk38 : (List.range' 3800 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk39 : (List.range' 3900 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk40 : (List.range' 4000 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk41 : (List.range' 4100 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk42 : (List.range' 4200 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk43 : (List.range' 4300 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk44 : (List.range' 4400 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk45 : (List.range' 4500 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk46 : (List.range' 4600 100).all cwdAt = true := by cwd_chunk
set_option maxRecDepth 100000 in
theorem cwd_chunk47 : (List.range' 4700 61).all cwdAt = true := by cwd_chunk

theorem cwd_chunk_all (p : Nat) (hp : p < 4761) : cwdAt p = true := by
  have hmem : ∀ lo len, lo ≤ p → p < lo + len → p ∈ List.range' lo len := fun lo len h1 h2 =>
    List.mem_range'_1.2 ⟨h1, h2⟩
  by_cases h0 : p < 100
  · exact List.all_eq_true.1 cwd_chunk0 p (hmem 0 100 (by omega) (by omega))
  by_cases h1 : p < 200
  · exact List.all_eq_true.1 cwd_chunk1 p (hmem 100 100 (by omega) (by omega))
  by_cases h2 : p < 300
  · exact List.all_eq_true.1 cwd_chunk2 p (hmem 200 100 (by omega) (by omega))
  by_cases h3 : p < 400
  · exact List.all_eq_true.1 cwd_chunk3 p (hmem 300 100 (by omega) (by omega))
  by_cases h4 : p < 500
  · exact List.all_eq_true.1 cwd_chunk4 p (hmem 400 100 (by omega) (by omega))
  by_cases h5 : p < 600
  · exact List.all_eq_true.1 cwd_chunk5 p (hmem 500 100 (by omega) (by omega))
  by_cases h6 : p < 700
  · exact List.all_eq_true.1 cwd_chunk6 p (hmem 600 100 (by omega) (by omega))
  by_cases h7 : p < 800
  · exact List.all_eq_true.1 cwd_chunk7 p (hmem 700 100 (by omega) (by omega))
  by_cases h8 : p < 900
  · exact List.all_eq_true.1 cwd_chunk8 p (hmem 800 100 (by omega) (by omega))
  by_cases h9 : p < 1000
  · exact List.all_eq_true.1 cwd_chunk9 p (hmem 900 100 (by omega) (by omega))
  by_cases h10 : p < 1100
  · exact List.all_eq_true.1 cwd_chunk10 p (hmem 1000 100 (by omega) (by omega))
  by_cases h11 : p < 1200
  · exact List.all_eq_true.1 cwd_chunk11 p (hmem 1100 100 (by omega) (by omega))
  by_cases h12 : p < 1300
  · exact List.all_eq_true.1 cwd_chunk12 p (hmem 1200 100 (by omega) (by omega))
  by_cases h13 : p < 1400
  · exact List.all_eq_true.1 cwd_chunk13 p (hmem 1300 100 (by omega) (by omega))
  by_cases h14 : p < 1500
  · exact List.all_eq_true.1 cwd_chunk14 p (hmem 1400 100 (by omega) (by omega))
  by_cases h15 : p < 1600
  · exact List.all_eq_true.1 cwd_chunk15 p (hmem 1500 100 (by omega) (by omega))
  by_cases h16 : p < 1700
  · exact List.all_eq_true.1 cwd_chunk16 p (hmem 1600 100 (by omega) (by omega))
  by_cases h17 : p < 1800
  · exact List.all_eq_true.1 cwd_chunk17 p (hmem 1700 100 (by omega) (by omega))
  by_cases h18 : p < 1900
  · exact List.all_eq_true.1 cwd_chunk18 p (hmem 1800 100 (by omega) (by omega))
  by_cases h19 : p < 2000
  · exact List.all_eq_true.1 cwd_chunk19 p (hmem 1900 100 (by omega) (by omega))
  by_cases h20 : p < 2100
  · exact List.all_eq_true.1 cwd_chunk20 p (hmem 2000 100 (by omega) (by omega))
  by_cases h21 : p < 2200
  · exact List.all_eq_true.1 cwd_chunk21 p (hmem 2100 100 (by omega) (by omega))
  by_cases h22 : p < 2300
  · exact List.all_eq_true.1 cwd_chunk22 p (hmem 2200 100 (by omega) (by omega))
  by_cases h23 : p < 2400
  · exact List.all_eq_true.1 cwd_chunk23 p (hmem 2300 100 (by omega) (by omega))
  by_cases h24 : p < 2500
  · exact List.all_eq_true.1 cwd_chunk24 p (hmem 2400 100 (by omega) (by omega))
  by_cases h25 : p < 2600
  · exact List.all_eq_true.1 cwd_chunk25 p (hmem 2500 100 (by omega) (by omega))
  by_cases h26 : p < 2700
  · exact List.all_eq_true.1 cwd_chunk26 p (hmem 2600 100 (by omega) (by omega))
  by_cases h27 : p < 2800
  · exact List.all_eq_true.1 cwd_chunk27 p (hmem 2700 100 (by omega) (by omega))
  by_cases h28 : p < 2900
  · exact List.all_eq_true.1 cwd_chunk28 p (hmem 2800 100 (by omega) (by omega))
  by_cases h29 : p < 3000
  · exact List.all_eq_true.1 cwd_chunk29 p (hmem 2900 100 (by omega) (by omega))
  by_cases h30 : p < 3100
  · exact List.all_eq_true.1 cwd_chunk30 p (hmem 3000 100 (by omega) (by omega))
  by_cases h31 : p < 3200
  · exact List.all_eq_true.1 cwd_chunk31 p (hmem 3100 100 (by omega) (by omega))
  by_cases h32 : p < 3300
  · exact List.all_eq_true.1 cwd_chunk32 p (hmem 3200 100 (by omega) (by omega))
  by_cases h33 : p < 3400
  · exact List.all_eq_true.1 cwd_chunk33 p (hmem 3300 100 (by omega) (by omega))
  by_cases h34 : p < 3500
  · exact List.all_eq_true.1 cwd_chunk34 p (hmem 3400 100 (by omega) (by omega))
  by_cases h35 : p < 3600
  · exact List.all_eq_true.1 cwd_chunk35 p (hmem 3500 100 (by omega) (by omega))
  by_cases h36 : p < 3700
  · exact List.all_eq_true.1 cwd_chunk36 p (hmem 3600 100 (by omega) (by omega))
  by_cases h37 : p < 3800
  · exact List.all_eq_true.1 cwd_chunk37 p (hmem 3700 100 (by omega) (by omega))
  by_cases h38 : p < 3900
  · exact List.all_eq_true.1 cwd_chunk38 p (hmem 3800 100 (by omega) (by omega))
  by_cases h39 : p < 4000
  · exact List.all_eq_true.1 cwd_chunk39 p (hmem 3900 100 (by omega) (by omega))
  by_cases h40 : p < 4100
  · exact List.all_eq_true.1 cwd_chunk40 p (hmem 4000 100 (by omega) (by omega))
  by_cases h41 : p < 4200
  · exact List.all_eq_true.1 cwd_chunk41 p (hmem 4100 100 (by omega) (by omega))
  by_cases h42 : p < 4300
  · exact List.all_eq_true.1 cwd_chunk42 p (hmem 4200 100 (by omega) (by omega))
  by_cases h43 : p < 4400
  · exact List.all_eq_true.1 cwd_chunk43 p (hmem 4300 100 (by omega) (by omega))
  by_cases h44 : p < 4500
  · exact List.all_eq_true.1 cwd_chunk44 p (hmem 4400 100 (by omega) (by omega))
  by_cases h45 : p < 4600
  · exact List.all_eq_true.1 cwd_chunk45 p (hmem 4500 100 (by omega) (by omega))
  by_cases h46 : p < 4700
  · exact List.all_eq_true.1 cwd_chunk46 p (hmem 4600 100 (by omega) (by omega))
  exact List.all_eq_true.1 cwd_chunk47 p (hmem 4700 61 (by omega) (by omega))
-- END cwdchunks

/-- sys_getcwd's use: the `choose` of vfs_path_of's result. -/
def pathI : Instr := .choose "cp" (.lit (2 ^ 64))

def pathPl (mm : RMap) (p : Nat) (ins : Instr) : Bool := ins != pathI || (inR cwdR p && mm.φ p == 1)

set_option maxRecDepth 1000000 in
theorem paths_ok : seqAll (fun p ins => pathPl m p ins) 0 progL = true := by
  simp only [m_eq]; decide +kernel

/-- A use's instruction: the `choose` of its result. -/
def useI : Instr := .choose "cr" (.lit (2 ^ 64))

def usePl (mm : RMap) (p : Nat) (ins : Instr) : Bool := ins != useI || (inR useR p && mm.φ p == 1)

set_option maxRecDepth 1000000 in
theorem uses_ok : seqAll (fun p ins => usePl m p ins) 0 progL = true := by
  simp only [m_eq]; decide +kernel

end Files.CallsVn
