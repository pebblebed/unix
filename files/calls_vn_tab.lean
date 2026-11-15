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
* `lk = 0` (`lkPick`): at vnode.lean's choice of which lookup (233),
  next past it;
* `t_ = 0` (`noStart`): at vnode.lean's test for a start to put
  (423), next where that test goes with none (436).
-/

set_option warningAsError true

namespace Files.CallsVn
open Model

set_option maxRecDepth 100000 in
-- BEGIN prog
def progL : List Instr :=
    [
      .br .tt 4431,   -- 0
      .choose "again" (.lit 2),   -- 1
      .br (.ne (.var "again") (.lit 0)) 3992,   -- 2
      .br (.and (.eq (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 3990,   -- 3
      .choose "dirfd" (.lit 18446744073709551616),   -- 4
      .choose "atflags" (.lit 18446744073709551616),   -- 5
      .choose "mode" (.lit 18446744073709551616),   -- 6
      .choose "flags" (.lit 18446744073709551616),   -- 7
      .choose "n" (.lit 18446744073709551616),   -- 8
      .choose "kind" (.lit 6),   -- 9
      .br (.eq (.var "kind") (.lit 0)) 835,   -- 10
      .choose "ce" (.lit 2),   -- 11
      .br (.ne (.var "ce") (.lit 0)) 296,   -- 12
      .choose "a" (.lit 2),   -- 13
      .br (.eq (.var "a") (.lit 0)) 17,   -- 14
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 15
      .jmp 295,   -- 16
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 218,   -- 17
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
      .jmp 295,   -- 217
      .assign "op" (.lit 7),   -- 218
      .br (.eq (.var "hf") (.lit 0)) 230,   -- 219
      .choose "mf" (.lit 3),   -- 220
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 221
      .load "e" (Ref.at "fext" (.var "mf")),   -- 222
      .br (.ne (.var "e") (.lit 0)) 229,   -- 223
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 224
      .br (.eq (.var "ok") (.var "e")) 228,   -- 225
      .assign "hf" (.var "mf"),   -- 226
      .jmp 228,   -- 227
      .jmp 229,   -- 228
      .jmp 230,   -- 229
      .assign "h_" (.lit 0),   -- 230
      .assign "h_" (.lit 0),   -- 231
      .assign "h_" (.lit 0),   -- 232
      .assign "op" (.lit 6),   -- 233
      .br (.ne (.var "hf") (.lit 0)) 239,   -- 234
      .assign "f" (.var "hf"),   -- 235
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 236
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 237
      .jmp 239,   -- 238
      .assign "h_" (.lit 0),   -- 239
      .assign "h_" (.lit 0),   -- 240
      .assign "h_" (.lit 0),   -- 241
      .assign "cf" (.var "hf"),   -- 242
      .br (.eq (.var "cf") (.sym "NULL" 0)) 246,   -- 243
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 244
      .jmp 295,   -- 245
      .assign "op" (.lit 9),   -- 246
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 255,   -- 247
      .assign "f" (.var "hf"),   -- 248
      .load "x" (Ref.at "fv" (.var "f")),   -- 249
      .br (.ne (.var "x") (.sym "NULL" 0)) 253,   -- 250
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 251
      .jmp 253,   -- 252
      .assign "hv" (.var "x"),   -- 253
      .jmp 255,   -- 254
      .assign "h_" (.lit 0),   -- 255
      .assign "h_" (.lit 0),   -- 256
      .assign "h_" (.lit 0),   -- 257
      .assign "cv" (.var "hv"),   -- 258
      .br (.eq (.var "cv") (.sym "NULL" 0)) 262,   -- 259
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 260
      .jmp 264,   -- 261
      .assign "cr" (.lit 0),   -- 262
      .assign "g_" (.lit 0),   -- 263
      .assign "op" (.lit 8),   -- 264
      .br (.ne (.var "hf") (.lit 0)) 292,   -- 265
      .assign "f" (.var "hf"),   -- 266
      .assign "hf" (.lit 0),   -- 267
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 268
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 269
      .br (.ne (.var "sn") (.var "ov")) 274,   -- 270
      .assign "ov" (.var "sn"),   -- 271
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 272
      .jmp 270,   -- 273
      .br (.ne (.var "ov") (.lit 1)) 277,   -- 274
      .jmp 291,   -- 275
      .jmp 277,   -- 276
      .prim "file_release(f)",   -- 277
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 278
      .br (.ne (.var "x") (.sym "NULL" 0)) 290,   -- 279
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 280
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 281
      .br (.ne (.var "sn") (.var "ov")) 286,   -- 282
      .assign "ov" (.var "sn"),   -- 283
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 284
      .jmp 282,   -- 285
      .br (.eq (.var "ov") (.lit 1)) 289,   -- 286
      .prim "vnode_release(x)",   -- 287
      .jmp 289,   -- 288
      .jmp 290,   -- 289
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 290
      .jmp 292,   -- 291
      .assign "h_" (.lit 0),   -- 292
      .assign "h_" (.lit 0),   -- 293
      .assign "h_" (.lit 0),   -- 294
      .jmp 813,   -- 295
      .choose "b" (.lit 2),   -- 296
      .br (.ne (.var "b") (.lit 0)) 498,   -- 297
      .assign "op" (.lit 13),   -- 298
      .assign "ls" (.var "hv"),   -- 299
      .assign "lk" (.lit 0),   -- 300
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 316,   -- 301
      .choose "root" (.lit 4),   -- 302
      .br (.ne (.var "root") (.lit 0)) 306,   -- 303
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 304
      .jmp 306,   -- 305
      .br (.ne (.var "root") (.sym "NULL" 0)) 315,   -- 306
      .br (.ne (.var "ls") (.sym "NULL" 0)) 311,   -- 307
      .assign "start" (.var "ls"),   -- 308
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 309
      .jmp 314,   -- 310
      .choose "start" (.lit 3),   -- 311
      .assign "start" (.add (.var "start") (.lit 1)),   -- 312
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 313
      .jmp 315,   -- 314
      .jmp 326,   -- 315
      .choose "m" (.lit 3),   -- 316
      .load "x" (Ref.at "mroot" (.var "m")),   -- 317
      .br (.ne (.var "x") (.sym "NULL" 0)) 321,   -- 318
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 319
      .jmp 321,   -- 320
      .assign "root" (.var "x"),   -- 321
      .br (.ne (.var "root") (.sym "NULL" 0)) 326,   -- 322
      .assign "start" (.var "root"),   -- 323
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 324
      .jmp 326,   -- 325
      .br (.ne (.var "root") (.sym "NULL" 0)) 489,   -- 326
      .assign "cur" (.var "start"),   -- 327
      .choose "wk" (.lit 2),   -- 328
      .br (.ne (.var "wk") (.lit 0)) 342,   -- 329
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 330
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 331
      .br (.ne (.var "sn") (.var "ov")) 336,   -- 332
      .assign "ov" (.var "sn"),   -- 333
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 334
      .jmp 332,   -- 335
      .br (.eq (.var "ov") (.lit 1)) 339,   -- 336
      .prim "vnode_release(cur)",   -- 337
      .jmp 339,   -- 338
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 339
      .assign "cur" (.var "root"),   -- 340
      .jmp 342,   -- 341
      .br .tt 479,   -- 342
      .choose "wk" (.lit 5),   -- 343
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 349,   -- 344
      .assign "w" (.var "cur"),   -- 345
      .assign "r" (.lit 0),   -- 346
      .jmp 479,   -- 347
      .jmp 349,   -- 348
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 362,   -- 349
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 350
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 351
      .br (.ne (.var "sn") (.var "ov")) 356,   -- 352
      .assign "ov" (.var "sn"),   -- 353
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 354
      .jmp 352,   -- 355
      .br (.eq (.var "ov") (.lit 1)) 359,   -- 356
      .prim "vnode_release(cur)",   -- 357
      .jmp 359,   -- 358
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 359
      .jmp 479,   -- 360
      .jmp 362,   -- 361
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 375,   -- 362
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 363
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 364
      .br (.ne (.var "sn") (.var "ov")) 369,   -- 365
      .assign "ov" (.var "sn"),   -- 366
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 367
      .jmp 365,   -- 368
      .br (.eq (.var "ov") (.lit 1)) 372,   -- 369
      .prim "vnode_release(cur)",   -- 370
      .jmp 372,   -- 371
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 372
      .jmp 479,   -- 373
      .jmp 375,   -- 374
      .assign "dir" (.var "cur"),   -- 375
      .choose "sk" (.lit 4),   -- 376
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 390,   -- 377
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 378
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 379
      .br (.ne (.var "sn") (.var "ov")) 384,   -- 380
      .assign "ov" (.var "sn"),   -- 381
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 382
      .jmp 380,   -- 383
      .br (.eq (.var "ov") (.lit 1)) 387,   -- 384
      .prim "vnode_release(dir)",   -- 385
      .jmp 387,   -- 386
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 387
      .jmp 457,   -- 388
      .jmp 390,   -- 389
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 395,   -- 390
      .assign "w" (.var "dir"),   -- 391
      .assign "r" (.lit 0),   -- 392
      .jmp 457,   -- 393
      .jmp 395,   -- 394
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 419,   -- 395
      .choose "m" (.lit 3),   -- 396
      .br (.ne (.var "m") (.sym "NULL" 0)) 418,   -- 397
      .load "x" (Ref.at "mcov" (.var "m")),   -- 398
      .br (.ne (.var "x") (.sym "NULL" 0)) 402,   -- 399
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 400
      .jmp 402,   -- 401
      .assign "c" (.var "x"),   -- 402
      .br (.ne (.var "c") (.sym "NULL" 0)) 416,   -- 403
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 404
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 405
      .br (.ne (.var "sn") (.var "ov")) 410,   -- 406
      .assign "ov" (.var "sn"),   -- 407
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 408
      .jmp 406,   -- 409
      .br (.eq (.var "ov") (.lit 1)) 413,   -- 410
      .prim "vnode_release(dir)",   -- 411
      .jmp 413,   -- 412
      .assign "dir" (.var "c"),   -- 413
      .choose "m" (.lit 3),   -- 414
      .jmp 417,   -- 415
      .assign "m" (.sym "NULL" 0),   -- 416
      .jmp 397,   -- 417
      .jmp 419,   -- 418
      .choose "w" (.lit 4),   -- 419
      .br (.ne (.var "w") (.lit 0)) 424,   -- 420
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 421
      .assign "r" (.lit 0),   -- 422
      .jmp 425,   -- 423
      .assign "r" (.lit 1),   -- 424
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 425
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 426
      .br (.ne (.var "sn") (.var "ov")) 431,   -- 427
      .assign "ov" (.var "sn"),   -- 428
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 429
      .jmp 427,   -- 430
      .br (.eq (.var "ov") (.lit 1)) 434,   -- 431
      .prim "vnode_release(dir)",   -- 432
      .jmp 434,   -- 433
      .br (.ne (.var "r") (.lit 0)) 437,   -- 434
      .jmp 457,   -- 435
      .jmp 437,   -- 436
      .choose "m" (.lit 3),   -- 437
      .br (.ne (.var "m") (.sym "NULL" 0)) 457,   -- 438
      .load "x" (Ref.at "mroot" (.var "m")),   -- 439
      .br (.ne (.var "x") (.sym "NULL" 0)) 443,   -- 440
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 441
      .jmp 443,   -- 442
      .assign "c" (.var "x"),   -- 443
      .br (.ne (.var "c") (.sym "NULL" 0)) 456,   -- 444
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 445
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 446
      .br (.ne (.var "sn") (.var "ov")) 451,   -- 447
      .assign "ov" (.var "sn"),   -- 448
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 449
      .jmp 447,   -- 450
      .br (.eq (.var "ov") (.lit 1)) 454,   -- 451
      .prim "vnode_release(w)",   -- 452
      .jmp 454,   -- 453
      .assign "w" (.var "c"),   -- 454
      .jmp 456,   -- 455
      .jmp 457,   -- 456
      .br (.ne (.var "r") (.lit 0)) 460,   -- 457
      .jmp 479,   -- 458
      .jmp 460,   -- 459
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 477,   -- 460
      .choose "nd" (.lit 2),   -- 461
      .br (.ne (.var "nd") (.lit 0)) 475,   -- 462
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 463
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 464
      .br (.ne (.var "sn") (.var "ov")) 469,   -- 465
      .assign "ov" (.var "sn"),   -- 466
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 467
      .jmp 465,   -- 468
      .br (.eq (.var "ov") (.lit 1)) 472,   -- 469
      .prim "vnode_release(w)",   -- 470
      .jmp 472,   -- 471
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 472
      .jmp 479,   -- 473
      .jmp 476,   -- 474
      .jmp 479,   -- 475
      .jmp 477,   -- 476
      .assign "cur" (.var "w"),   -- 477
      .jmp 342,   -- 478
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 479
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 480
      .br (.ne (.var "sn") (.var "ov")) 485,   -- 481
      .assign "ov" (.var "sn"),   -- 482
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 483
      .jmp 481,   -- 484
      .br (.eq (.var "ov") (.lit 1)) 488,   -- 485
      .prim "vnode_release(root)",   -- 486
      .jmp 488,   -- 487
      .jmp 490,   -- 488
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 489
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 490
      .assign "t_" (.lit 0),   -- 491
      .br (.eq (.var "r") (.lit 0)) 495,   -- 492
      .assign "hv" (.var "w"),   -- 493
      .jmp 495,   -- 494
      .assign "h_" (.lit 0),   -- 495
      .assign "h_" (.lit 0),   -- 496
      .jmp 813,   -- 497
      .assign "g_" (.lit 0),   -- 498
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 502,   -- 499
      .assign "cr" (.lit 0),   -- 500
      .jmp 600,   -- 501
      .assign "op" (.lit 7),   -- 502
      .br (.eq (.var "hf") (.lit 0)) 514,   -- 503
      .choose "mf" (.lit 3),   -- 504
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 505
      .load "e" (Ref.at "fext" (.var "mf")),   -- 506
      .br (.ne (.var "e") (.lit 0)) 513,   -- 507
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 508
      .br (.eq (.var "ok") (.var "e")) 512,   -- 509
      .assign "hf" (.var "mf"),   -- 510
      .jmp 512,   -- 511
      .jmp 513,   -- 512
      .jmp 514,   -- 513
      .assign "h_" (.lit 0),   -- 514
      .assign "h_" (.lit 0),   -- 515
      .assign "h_" (.lit 0),   -- 516
      .assign "op" (.lit 6),   -- 517
      .br (.ne (.var "hf") (.lit 0)) 523,   -- 518
      .assign "f" (.var "hf"),   -- 519
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 520
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 521
      .jmp 523,   -- 522
      .assign "h_" (.lit 0),   -- 523
      .assign "h_" (.lit 0),   -- 524
      .assign "h_" (.lit 0),   -- 525
      .assign "cf" (.var "hf"),   -- 526
      .br (.eq (.var "cf") (.sym "NULL" 0)) 530,   -- 527
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 528
      .jmp 600,   -- 529
      .assign "cr" (.lit 0),   -- 530
      .assign "op" (.lit 9),   -- 531
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 540,   -- 532
      .assign "f" (.var "hf"),   -- 533
      .load "x" (Ref.at "fv" (.var "f")),   -- 534
      .br (.ne (.var "x") (.sym "NULL" 0)) 538,   -- 535
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 536
      .jmp 538,   -- 537
      .assign "hv" (.var "x"),   -- 538
      .jmp 540,   -- 539
      .assign "h_" (.lit 0),   -- 540
      .assign "h_" (.lit 0),   -- 541
      .assign "h_" (.lit 0),   -- 542
      .assign "cv" (.var "hv"),   -- 543
      .br (.eq (.var "cv") (.sym "NULL" 0)) 547,   -- 544
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 545
      .jmp 569,   -- 546
      .choose "d" (.lit 2),   -- 547
      .br (.eq (.var "d") (.lit 0)) 568,   -- 548
      .assign "op" (.lit 3),   -- 549
      .br (.ne (.var "hv") (.lit 0)) 563,   -- 550
      .assign "v" (.var "hv"),   -- 551
      .assign "hv" (.lit 0),   -- 552
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 553
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 554
      .br (.ne (.var "sn") (.var "ov")) 559,   -- 555
      .assign "ov" (.var "sn"),   -- 556
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 557
      .jmp 555,   -- 558
      .br (.eq (.var "ov") (.lit 1)) 562,   -- 559
      .prim "vnode_release(v)",   -- 560
      .jmp 562,   -- 561
      .jmp 563,   -- 562
      .assign "h_" (.lit 0),   -- 563
      .assign "h_" (.lit 0),   -- 564
      .assign "h_" (.lit 0),   -- 565
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 566
      .jmp 569,   -- 567
      .assign "g_" (.lit 0),   -- 568
      .assign "op" (.lit 8),   -- 569
      .br (.ne (.var "hf") (.lit 0)) 597,   -- 570
      .assign "f" (.var "hf"),   -- 571
      .assign "hf" (.lit 0),   -- 572
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 573
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 574
      .br (.ne (.var "sn") (.var "ov")) 579,   -- 575
      .assign "ov" (.var "sn"),   -- 576
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 577
      .jmp 575,   -- 578
      .br (.ne (.var "ov") (.lit 1)) 582,   -- 579
      .jmp 596,   -- 580
      .jmp 582,   -- 581
      .prim "file_release(f)",   -- 582
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 583
      .br (.ne (.var "x") (.sym "NULL" 0)) 595,   -- 584
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 585
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 586
      .br (.ne (.var "sn") (.var "ov")) 591,   -- 587
      .assign "ov" (.var "sn"),   -- 588
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 589
      .jmp 587,   -- 590
      .br (.eq (.var "ov") (.lit 1)) 594,   -- 591
      .prim "vnode_release(x)",   -- 592
      .jmp 594,   -- 593
      .jmp 595,   -- 594
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 595
      .jmp 597,   -- 596
      .assign "h_" (.lit 0),   -- 597
      .assign "h_" (.lit 0),   -- 598
      .assign "h_" (.lit 0),   -- 599
      .br (.eq (.var "cr") (.lit 0)) 813,   -- 600
      .assign "op" (.lit 13),   -- 601
      .assign "ls" (.var "hv"),   -- 602
      .assign "lk" (.lit 0),   -- 603
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 619,   -- 604
      .choose "root" (.lit 4),   -- 605
      .br (.ne (.var "root") (.lit 0)) 609,   -- 606
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 607
      .jmp 609,   -- 608
      .br (.ne (.var "root") (.sym "NULL" 0)) 618,   -- 609
      .br (.ne (.var "ls") (.sym "NULL" 0)) 614,   -- 610
      .assign "start" (.var "ls"),   -- 611
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 612
      .jmp 617,   -- 613
      .choose "start" (.lit 3),   -- 614
      .assign "start" (.add (.var "start") (.lit 1)),   -- 615
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 616
      .jmp 618,   -- 617
      .jmp 629,   -- 618
      .choose "m" (.lit 3),   -- 619
      .load "x" (Ref.at "mroot" (.var "m")),   -- 620
      .br (.ne (.var "x") (.sym "NULL" 0)) 624,   -- 621
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 622
      .jmp 624,   -- 623
      .assign "root" (.var "x"),   -- 624
      .br (.ne (.var "root") (.sym "NULL" 0)) 629,   -- 625
      .assign "start" (.var "root"),   -- 626
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 627
      .jmp 629,   -- 628
      .br (.ne (.var "root") (.sym "NULL" 0)) 792,   -- 629
      .assign "cur" (.var "start"),   -- 630
      .choose "wk" (.lit 2),   -- 631
      .br (.ne (.var "wk") (.lit 0)) 645,   -- 632
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 633
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 634
      .br (.ne (.var "sn") (.var "ov")) 639,   -- 635
      .assign "ov" (.var "sn"),   -- 636
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 637
      .jmp 635,   -- 638
      .br (.eq (.var "ov") (.lit 1)) 642,   -- 639
      .prim "vnode_release(cur)",   -- 640
      .jmp 642,   -- 641
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 642
      .assign "cur" (.var "root"),   -- 643
      .jmp 645,   -- 644
      .br .tt 782,   -- 645
      .choose "wk" (.lit 5),   -- 646
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 652,   -- 647
      .assign "w" (.var "cur"),   -- 648
      .assign "r" (.lit 0),   -- 649
      .jmp 782,   -- 650
      .jmp 652,   -- 651
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 665,   -- 652
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 653
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 654
      .br (.ne (.var "sn") (.var "ov")) 659,   -- 655
      .assign "ov" (.var "sn"),   -- 656
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 657
      .jmp 655,   -- 658
      .br (.eq (.var "ov") (.lit 1)) 662,   -- 659
      .prim "vnode_release(cur)",   -- 660
      .jmp 662,   -- 661
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 662
      .jmp 782,   -- 663
      .jmp 665,   -- 664
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 678,   -- 665
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 666
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 667
      .br (.ne (.var "sn") (.var "ov")) 672,   -- 668
      .assign "ov" (.var "sn"),   -- 669
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 670
      .jmp 668,   -- 671
      .br (.eq (.var "ov") (.lit 1)) 675,   -- 672
      .prim "vnode_release(cur)",   -- 673
      .jmp 675,   -- 674
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 675
      .jmp 782,   -- 676
      .jmp 678,   -- 677
      .assign "dir" (.var "cur"),   -- 678
      .choose "sk" (.lit 4),   -- 679
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 693,   -- 680
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 681
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 682
      .br (.ne (.var "sn") (.var "ov")) 687,   -- 683
      .assign "ov" (.var "sn"),   -- 684
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 685
      .jmp 683,   -- 686
      .br (.eq (.var "ov") (.lit 1)) 690,   -- 687
      .prim "vnode_release(dir)",   -- 688
      .jmp 690,   -- 689
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 690
      .jmp 760,   -- 691
      .jmp 693,   -- 692
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 698,   -- 693
      .assign "w" (.var "dir"),   -- 694
      .assign "r" (.lit 0),   -- 695
      .jmp 760,   -- 696
      .jmp 698,   -- 697
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 722,   -- 698
      .choose "m" (.lit 3),   -- 699
      .br (.ne (.var "m") (.sym "NULL" 0)) 721,   -- 700
      .load "x" (Ref.at "mcov" (.var "m")),   -- 701
      .br (.ne (.var "x") (.sym "NULL" 0)) 705,   -- 702
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 703
      .jmp 705,   -- 704
      .assign "c" (.var "x"),   -- 705
      .br (.ne (.var "c") (.sym "NULL" 0)) 719,   -- 706
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 707
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 708
      .br (.ne (.var "sn") (.var "ov")) 713,   -- 709
      .assign "ov" (.var "sn"),   -- 710
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 711
      .jmp 709,   -- 712
      .br (.eq (.var "ov") (.lit 1)) 716,   -- 713
      .prim "vnode_release(dir)",   -- 714
      .jmp 716,   -- 715
      .assign "dir" (.var "c"),   -- 716
      .choose "m" (.lit 3),   -- 717
      .jmp 720,   -- 718
      .assign "m" (.sym "NULL" 0),   -- 719
      .jmp 700,   -- 720
      .jmp 722,   -- 721
      .choose "w" (.lit 4),   -- 722
      .br (.ne (.var "w") (.lit 0)) 727,   -- 723
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 724
      .assign "r" (.lit 0),   -- 725
      .jmp 728,   -- 726
      .assign "r" (.lit 1),   -- 727
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 728
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 729
      .br (.ne (.var "sn") (.var "ov")) 734,   -- 730
      .assign "ov" (.var "sn"),   -- 731
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 732
      .jmp 730,   -- 733
      .br (.eq (.var "ov") (.lit 1)) 737,   -- 734
      .prim "vnode_release(dir)",   -- 735
      .jmp 737,   -- 736
      .br (.ne (.var "r") (.lit 0)) 740,   -- 737
      .jmp 760,   -- 738
      .jmp 740,   -- 739
      .choose "m" (.lit 3),   -- 740
      .br (.ne (.var "m") (.sym "NULL" 0)) 760,   -- 741
      .load "x" (Ref.at "mroot" (.var "m")),   -- 742
      .br (.ne (.var "x") (.sym "NULL" 0)) 746,   -- 743
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 744
      .jmp 746,   -- 745
      .assign "c" (.var "x"),   -- 746
      .br (.ne (.var "c") (.sym "NULL" 0)) 759,   -- 747
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 748
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 749
      .br (.ne (.var "sn") (.var "ov")) 754,   -- 750
      .assign "ov" (.var "sn"),   -- 751
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 752
      .jmp 750,   -- 753
      .br (.eq (.var "ov") (.lit 1)) 757,   -- 754
      .prim "vnode_release(w)",   -- 755
      .jmp 757,   -- 756
      .assign "w" (.var "c"),   -- 757
      .jmp 759,   -- 758
      .jmp 760,   -- 759
      .br (.ne (.var "r") (.lit 0)) 763,   -- 760
      .jmp 782,   -- 761
      .jmp 763,   -- 762
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 780,   -- 763
      .choose "nd" (.lit 2),   -- 764
      .br (.ne (.var "nd") (.lit 0)) 778,   -- 765
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 766
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 767
      .br (.ne (.var "sn") (.var "ov")) 772,   -- 768
      .assign "ov" (.var "sn"),   -- 769
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 770
      .jmp 768,   -- 771
      .br (.eq (.var "ov") (.lit 1)) 775,   -- 772
      .prim "vnode_release(w)",   -- 773
      .jmp 775,   -- 774
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 775
      .jmp 782,   -- 776
      .jmp 779,   -- 777
      .jmp 782,   -- 778
      .jmp 780,   -- 779
      .assign "cur" (.var "w"),   -- 780
      .jmp 645,   -- 781
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 782
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 783
      .br (.ne (.var "sn") (.var "ov")) 788,   -- 784
      .assign "ov" (.var "sn"),   -- 785
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 786
      .jmp 784,   -- 787
      .br (.eq (.var "ov") (.lit 1)) 791,   -- 788
      .prim "vnode_release(root)",   -- 789
      .jmp 791,   -- 790
      .jmp 793,   -- 791
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 792
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 793
      .br (.ne (.var "ls") (.sym "NULL" 0)) 807,   -- 794
      .assign "v" (.var "hv"),   -- 795
      .assign "hv" (.lit 0),   -- 796
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 797
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 798
      .br (.ne (.var "sn") (.var "ov")) 803,   -- 799
      .assign "ov" (.var "sn"),   -- 800
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 801
      .jmp 799,   -- 802
      .br (.eq (.var "ov") (.lit 1)) 806,   -- 803
      .prim "vnode_release(v)",   -- 804
      .jmp 806,   -- 805
      .jmp 807,   -- 806
      .br (.eq (.var "r") (.lit 0)) 810,   -- 807
      .assign "hv" (.var "w"),   -- 808
      .jmp 810,   -- 809
      .assign "h_" (.lit 0),   -- 810
      .assign "h_" (.lit 0),   -- 811
      .jmp 813,   -- 812
      .assign "cv" (.var "hv"),   -- 813
      .br (.ne (.var "cv") (.sym "NULL" 0)) 834,   -- 814
      .choose "cr" (.lit 18446744073709551616),   -- 815
      .assign "op" (.lit 3),   -- 816
      .br (.ne (.var "hv") (.lit 0)) 830,   -- 817
      .assign "v" (.var "hv"),   -- 818
      .assign "hv" (.lit 0),   -- 819
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 820
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 821
      .br (.ne (.var "sn") (.var "ov")) 826,   -- 822
      .assign "ov" (.var "sn"),   -- 823
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 824
      .jmp 822,   -- 825
      .br (.eq (.var "ov") (.lit 1)) 829,   -- 826
      .prim "vnode_release(v)",   -- 827
      .jmp 829,   -- 828
      .jmp 830,   -- 829
      .assign "h_" (.lit 0),   -- 830
      .assign "h_" (.lit 0),   -- 831
      .assign "h_" (.lit 0),   -- 832
      .jmp 834,   -- 833
      .jmp 3989,   -- 834
      .br (.eq (.var "kind") (.lit 1)) 1664,   -- 835
      .choose "cok" (.lit 2),   -- 836
      .br (.eq (.var "cok") (.lit 0)) 840,   -- 837
      .assign "cr" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 838
      .jmp 1663,   -- 839
      .choose "ce" (.lit 2),   -- 840
      .br (.ne (.var "ce") (.lit 0)) 1125,   -- 841
      .choose "a" (.lit 2),   -- 842
      .br (.eq (.var "a") (.lit 0)) 846,   -- 843
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 844
      .jmp 1124,   -- 845
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1047,   -- 846
      .assign "op" (.lit 13),   -- 847
      .assign "ls" (.var "hv"),   -- 848
      .assign "lk" (.lit 0),   -- 849
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 865,   -- 850
      .choose "root" (.lit 4),   -- 851
      .br (.ne (.var "root") (.lit 0)) 855,   -- 852
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 853
      .jmp 855,   -- 854
      .br (.ne (.var "root") (.sym "NULL" 0)) 864,   -- 855
      .br (.ne (.var "ls") (.sym "NULL" 0)) 860,   -- 856
      .assign "start" (.var "ls"),   -- 857
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 858
      .jmp 863,   -- 859
      .choose "start" (.lit 3),   -- 860
      .assign "start" (.add (.var "start") (.lit 1)),   -- 861
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 862
      .jmp 864,   -- 863
      .jmp 875,   -- 864
      .choose "m" (.lit 3),   -- 865
      .load "x" (Ref.at "mroot" (.var "m")),   -- 866
      .br (.ne (.var "x") (.sym "NULL" 0)) 870,   -- 867
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 868
      .jmp 870,   -- 869
      .assign "root" (.var "x"),   -- 870
      .br (.ne (.var "root") (.sym "NULL" 0)) 875,   -- 871
      .assign "start" (.var "root"),   -- 872
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 873
      .jmp 875,   -- 874
      .br (.ne (.var "root") (.sym "NULL" 0)) 1038,   -- 875
      .assign "cur" (.var "start"),   -- 876
      .choose "wk" (.lit 2),   -- 877
      .br (.ne (.var "wk") (.lit 0)) 891,   -- 878
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 879
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 880
      .br (.ne (.var "sn") (.var "ov")) 885,   -- 881
      .assign "ov" (.var "sn"),   -- 882
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 883
      .jmp 881,   -- 884
      .br (.eq (.var "ov") (.lit 1)) 888,   -- 885
      .prim "vnode_release(cur)",   -- 886
      .jmp 888,   -- 887
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 888
      .assign "cur" (.var "root"),   -- 889
      .jmp 891,   -- 890
      .br .tt 1028,   -- 891
      .choose "wk" (.lit 5),   -- 892
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 898,   -- 893
      .assign "w" (.var "cur"),   -- 894
      .assign "r" (.lit 0),   -- 895
      .jmp 1028,   -- 896
      .jmp 898,   -- 897
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 911,   -- 898
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 899
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 900
      .br (.ne (.var "sn") (.var "ov")) 905,   -- 901
      .assign "ov" (.var "sn"),   -- 902
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 903
      .jmp 901,   -- 904
      .br (.eq (.var "ov") (.lit 1)) 908,   -- 905
      .prim "vnode_release(cur)",   -- 906
      .jmp 908,   -- 907
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 908
      .jmp 1028,   -- 909
      .jmp 911,   -- 910
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 924,   -- 911
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 912
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 913
      .br (.ne (.var "sn") (.var "ov")) 918,   -- 914
      .assign "ov" (.var "sn"),   -- 915
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 916
      .jmp 914,   -- 917
      .br (.eq (.var "ov") (.lit 1)) 921,   -- 918
      .prim "vnode_release(cur)",   -- 919
      .jmp 921,   -- 920
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 921
      .jmp 1028,   -- 922
      .jmp 924,   -- 923
      .assign "dir" (.var "cur"),   -- 924
      .choose "sk" (.lit 4),   -- 925
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 939,   -- 926
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 927
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 928
      .br (.ne (.var "sn") (.var "ov")) 933,   -- 929
      .assign "ov" (.var "sn"),   -- 930
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 931
      .jmp 929,   -- 932
      .br (.eq (.var "ov") (.lit 1)) 936,   -- 933
      .prim "vnode_release(dir)",   -- 934
      .jmp 936,   -- 935
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 936
      .jmp 1006,   -- 937
      .jmp 939,   -- 938
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 944,   -- 939
      .assign "w" (.var "dir"),   -- 940
      .assign "r" (.lit 0),   -- 941
      .jmp 1006,   -- 942
      .jmp 944,   -- 943
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 968,   -- 944
      .choose "m" (.lit 3),   -- 945
      .br (.ne (.var "m") (.sym "NULL" 0)) 967,   -- 946
      .load "x" (Ref.at "mcov" (.var "m")),   -- 947
      .br (.ne (.var "x") (.sym "NULL" 0)) 951,   -- 948
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 949
      .jmp 951,   -- 950
      .assign "c" (.var "x"),   -- 951
      .br (.ne (.var "c") (.sym "NULL" 0)) 965,   -- 952
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 953
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 954
      .br (.ne (.var "sn") (.var "ov")) 959,   -- 955
      .assign "ov" (.var "sn"),   -- 956
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 957
      .jmp 955,   -- 958
      .br (.eq (.var "ov") (.lit 1)) 962,   -- 959
      .prim "vnode_release(dir)",   -- 960
      .jmp 962,   -- 961
      .assign "dir" (.var "c"),   -- 962
      .choose "m" (.lit 3),   -- 963
      .jmp 966,   -- 964
      .assign "m" (.sym "NULL" 0),   -- 965
      .jmp 946,   -- 966
      .jmp 968,   -- 967
      .choose "w" (.lit 4),   -- 968
      .br (.ne (.var "w") (.lit 0)) 973,   -- 969
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 970
      .assign "r" (.lit 0),   -- 971
      .jmp 974,   -- 972
      .assign "r" (.lit 1),   -- 973
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 974
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 975
      .br (.ne (.var "sn") (.var "ov")) 980,   -- 976
      .assign "ov" (.var "sn"),   -- 977
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 978
      .jmp 976,   -- 979
      .br (.eq (.var "ov") (.lit 1)) 983,   -- 980
      .prim "vnode_release(dir)",   -- 981
      .jmp 983,   -- 982
      .br (.ne (.var "r") (.lit 0)) 986,   -- 983
      .jmp 1006,   -- 984
      .jmp 986,   -- 985
      .choose "m" (.lit 3),   -- 986
      .br (.ne (.var "m") (.sym "NULL" 0)) 1006,   -- 987
      .load "x" (Ref.at "mroot" (.var "m")),   -- 988
      .br (.ne (.var "x") (.sym "NULL" 0)) 992,   -- 989
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 990
      .jmp 992,   -- 991
      .assign "c" (.var "x"),   -- 992
      .br (.ne (.var "c") (.sym "NULL" 0)) 1005,   -- 993
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 994
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 995
      .br (.ne (.var "sn") (.var "ov")) 1000,   -- 996
      .assign "ov" (.var "sn"),   -- 997
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 998
      .jmp 996,   -- 999
      .br (.eq (.var "ov") (.lit 1)) 1003,   -- 1000
      .prim "vnode_release(w)",   -- 1001
      .jmp 1003,   -- 1002
      .assign "w" (.var "c"),   -- 1003
      .jmp 1005,   -- 1004
      .jmp 1006,   -- 1005
      .br (.ne (.var "r") (.lit 0)) 1009,   -- 1006
      .jmp 1028,   -- 1007
      .jmp 1009,   -- 1008
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1026,   -- 1009
      .choose "nd" (.lit 2),   -- 1010
      .br (.ne (.var "nd") (.lit 0)) 1024,   -- 1011
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1012
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1013
      .br (.ne (.var "sn") (.var "ov")) 1018,   -- 1014
      .assign "ov" (.var "sn"),   -- 1015
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1016
      .jmp 1014,   -- 1017
      .br (.eq (.var "ov") (.lit 1)) 1021,   -- 1018
      .prim "vnode_release(w)",   -- 1019
      .jmp 1021,   -- 1020
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1021
      .jmp 1028,   -- 1022
      .jmp 1025,   -- 1023
      .jmp 1028,   -- 1024
      .jmp 1026,   -- 1025
      .assign "cur" (.var "w"),   -- 1026
      .jmp 891,   -- 1027
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1028
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1029
      .br (.ne (.var "sn") (.var "ov")) 1034,   -- 1030
      .assign "ov" (.var "sn"),   -- 1031
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1032
      .jmp 1030,   -- 1033
      .br (.eq (.var "ov") (.lit 1)) 1037,   -- 1034
      .prim "vnode_release(root)",   -- 1035
      .jmp 1037,   -- 1036
      .jmp 1039,   -- 1037
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1038
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1039
      .assign "t_" (.lit 0),   -- 1040
      .br (.eq (.var "r") (.lit 0)) 1044,   -- 1041
      .assign "hv" (.var "w"),   -- 1042
      .jmp 1044,   -- 1043
      .assign "h_" (.lit 0),   -- 1044
      .assign "h_" (.lit 0),   -- 1045
      .jmp 1124,   -- 1046
      .assign "op" (.lit 7),   -- 1047
      .br (.eq (.var "hf") (.lit 0)) 1059,   -- 1048
      .choose "mf" (.lit 3),   -- 1049
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1050
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1051
      .br (.ne (.var "e") (.lit 0)) 1058,   -- 1052
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1053
      .br (.eq (.var "ok") (.var "e")) 1057,   -- 1054
      .assign "hf" (.var "mf"),   -- 1055
      .jmp 1057,   -- 1056
      .jmp 1058,   -- 1057
      .jmp 1059,   -- 1058
      .assign "h_" (.lit 0),   -- 1059
      .assign "h_" (.lit 0),   -- 1060
      .assign "h_" (.lit 0),   -- 1061
      .assign "op" (.lit 6),   -- 1062
      .br (.ne (.var "hf") (.lit 0)) 1068,   -- 1063
      .assign "f" (.var "hf"),   -- 1064
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1065
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1066
      .jmp 1068,   -- 1067
      .assign "h_" (.lit 0),   -- 1068
      .assign "h_" (.lit 0),   -- 1069
      .assign "h_" (.lit 0),   -- 1070
      .assign "cf" (.var "hf"),   -- 1071
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1075,   -- 1072
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1073
      .jmp 1124,   -- 1074
      .assign "op" (.lit 9),   -- 1075
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1084,   -- 1076
      .assign "f" (.var "hf"),   -- 1077
      .load "x" (Ref.at "fv" (.var "f")),   -- 1078
      .br (.ne (.var "x") (.sym "NULL" 0)) 1082,   -- 1079
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1080
      .jmp 1082,   -- 1081
      .assign "hv" (.var "x"),   -- 1082
      .jmp 1084,   -- 1083
      .assign "h_" (.lit 0),   -- 1084
      .assign "h_" (.lit 0),   -- 1085
      .assign "h_" (.lit 0),   -- 1086
      .assign "cv" (.var "hv"),   -- 1087
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1091,   -- 1088
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1089
      .jmp 1093,   -- 1090
      .assign "cr" (.lit 0),   -- 1091
      .assign "g_" (.lit 0),   -- 1092
      .assign "op" (.lit 8),   -- 1093
      .br (.ne (.var "hf") (.lit 0)) 1121,   -- 1094
      .assign "f" (.var "hf"),   -- 1095
      .assign "hf" (.lit 0),   -- 1096
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1097
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1098
      .br (.ne (.var "sn") (.var "ov")) 1103,   -- 1099
      .assign "ov" (.var "sn"),   -- 1100
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1101
      .jmp 1099,   -- 1102
      .br (.ne (.var "ov") (.lit 1)) 1106,   -- 1103
      .jmp 1120,   -- 1104
      .jmp 1106,   -- 1105
      .prim "file_release(f)",   -- 1106
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1107
      .br (.ne (.var "x") (.sym "NULL" 0)) 1119,   -- 1108
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1109
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1110
      .br (.ne (.var "sn") (.var "ov")) 1115,   -- 1111
      .assign "ov" (.var "sn"),   -- 1112
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1113
      .jmp 1111,   -- 1114
      .br (.eq (.var "ov") (.lit 1)) 1118,   -- 1115
      .prim "vnode_release(x)",   -- 1116
      .jmp 1118,   -- 1117
      .jmp 1119,   -- 1118
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1119
      .jmp 1121,   -- 1120
      .assign "h_" (.lit 0),   -- 1121
      .assign "h_" (.lit 0),   -- 1122
      .assign "h_" (.lit 0),   -- 1123
      .jmp 1642,   -- 1124
      .choose "b" (.lit 2),   -- 1125
      .br (.ne (.var "b") (.lit 0)) 1327,   -- 1126
      .assign "op" (.lit 13),   -- 1127
      .assign "ls" (.var "hv"),   -- 1128
      .assign "lk" (.lit 0),   -- 1129
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1145,   -- 1130
      .choose "root" (.lit 4),   -- 1131
      .br (.ne (.var "root") (.lit 0)) 1135,   -- 1132
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1133
      .jmp 1135,   -- 1134
      .br (.ne (.var "root") (.sym "NULL" 0)) 1144,   -- 1135
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1140,   -- 1136
      .assign "start" (.var "ls"),   -- 1137
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1138
      .jmp 1143,   -- 1139
      .choose "start" (.lit 3),   -- 1140
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1141
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1142
      .jmp 1144,   -- 1143
      .jmp 1155,   -- 1144
      .choose "m" (.lit 3),   -- 1145
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1146
      .br (.ne (.var "x") (.sym "NULL" 0)) 1150,   -- 1147
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1148
      .jmp 1150,   -- 1149
      .assign "root" (.var "x"),   -- 1150
      .br (.ne (.var "root") (.sym "NULL" 0)) 1155,   -- 1151
      .assign "start" (.var "root"),   -- 1152
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1153
      .jmp 1155,   -- 1154
      .br (.ne (.var "root") (.sym "NULL" 0)) 1318,   -- 1155
      .assign "cur" (.var "start"),   -- 1156
      .choose "wk" (.lit 2),   -- 1157
      .br (.ne (.var "wk") (.lit 0)) 1171,   -- 1158
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1159
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1160
      .br (.ne (.var "sn") (.var "ov")) 1165,   -- 1161
      .assign "ov" (.var "sn"),   -- 1162
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1163
      .jmp 1161,   -- 1164
      .br (.eq (.var "ov") (.lit 1)) 1168,   -- 1165
      .prim "vnode_release(cur)",   -- 1166
      .jmp 1168,   -- 1167
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1168
      .assign "cur" (.var "root"),   -- 1169
      .jmp 1171,   -- 1170
      .br .tt 1308,   -- 1171
      .choose "wk" (.lit 5),   -- 1172
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1178,   -- 1173
      .assign "w" (.var "cur"),   -- 1174
      .assign "r" (.lit 0),   -- 1175
      .jmp 1308,   -- 1176
      .jmp 1178,   -- 1177
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1191,   -- 1178
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1179
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1180
      .br (.ne (.var "sn") (.var "ov")) 1185,   -- 1181
      .assign "ov" (.var "sn"),   -- 1182
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1183
      .jmp 1181,   -- 1184
      .br (.eq (.var "ov") (.lit 1)) 1188,   -- 1185
      .prim "vnode_release(cur)",   -- 1186
      .jmp 1188,   -- 1187
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1188
      .jmp 1308,   -- 1189
      .jmp 1191,   -- 1190
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1204,   -- 1191
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1192
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1193
      .br (.ne (.var "sn") (.var "ov")) 1198,   -- 1194
      .assign "ov" (.var "sn"),   -- 1195
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1196
      .jmp 1194,   -- 1197
      .br (.eq (.var "ov") (.lit 1)) 1201,   -- 1198
      .prim "vnode_release(cur)",   -- 1199
      .jmp 1201,   -- 1200
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1201
      .jmp 1308,   -- 1202
      .jmp 1204,   -- 1203
      .assign "dir" (.var "cur"),   -- 1204
      .choose "sk" (.lit 4),   -- 1205
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1219,   -- 1206
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1207
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1208
      .br (.ne (.var "sn") (.var "ov")) 1213,   -- 1209
      .assign "ov" (.var "sn"),   -- 1210
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1211
      .jmp 1209,   -- 1212
      .br (.eq (.var "ov") (.lit 1)) 1216,   -- 1213
      .prim "vnode_release(dir)",   -- 1214
      .jmp 1216,   -- 1215
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1216
      .jmp 1286,   -- 1217
      .jmp 1219,   -- 1218
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1224,   -- 1219
      .assign "w" (.var "dir"),   -- 1220
      .assign "r" (.lit 0),   -- 1221
      .jmp 1286,   -- 1222
      .jmp 1224,   -- 1223
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1248,   -- 1224
      .choose "m" (.lit 3),   -- 1225
      .br (.ne (.var "m") (.sym "NULL" 0)) 1247,   -- 1226
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1227
      .br (.ne (.var "x") (.sym "NULL" 0)) 1231,   -- 1228
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1229
      .jmp 1231,   -- 1230
      .assign "c" (.var "x"),   -- 1231
      .br (.ne (.var "c") (.sym "NULL" 0)) 1245,   -- 1232
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1233
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1234
      .br (.ne (.var "sn") (.var "ov")) 1239,   -- 1235
      .assign "ov" (.var "sn"),   -- 1236
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1237
      .jmp 1235,   -- 1238
      .br (.eq (.var "ov") (.lit 1)) 1242,   -- 1239
      .prim "vnode_release(dir)",   -- 1240
      .jmp 1242,   -- 1241
      .assign "dir" (.var "c"),   -- 1242
      .choose "m" (.lit 3),   -- 1243
      .jmp 1246,   -- 1244
      .assign "m" (.sym "NULL" 0),   -- 1245
      .jmp 1226,   -- 1246
      .jmp 1248,   -- 1247
      .choose "w" (.lit 4),   -- 1248
      .br (.ne (.var "w") (.lit 0)) 1253,   -- 1249
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1250
      .assign "r" (.lit 0),   -- 1251
      .jmp 1254,   -- 1252
      .assign "r" (.lit 1),   -- 1253
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1254
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1255
      .br (.ne (.var "sn") (.var "ov")) 1260,   -- 1256
      .assign "ov" (.var "sn"),   -- 1257
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1258
      .jmp 1256,   -- 1259
      .br (.eq (.var "ov") (.lit 1)) 1263,   -- 1260
      .prim "vnode_release(dir)",   -- 1261
      .jmp 1263,   -- 1262
      .br (.ne (.var "r") (.lit 0)) 1266,   -- 1263
      .jmp 1286,   -- 1264
      .jmp 1266,   -- 1265
      .choose "m" (.lit 3),   -- 1266
      .br (.ne (.var "m") (.sym "NULL" 0)) 1286,   -- 1267
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1268
      .br (.ne (.var "x") (.sym "NULL" 0)) 1272,   -- 1269
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1270
      .jmp 1272,   -- 1271
      .assign "c" (.var "x"),   -- 1272
      .br (.ne (.var "c") (.sym "NULL" 0)) 1285,   -- 1273
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1274
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1275
      .br (.ne (.var "sn") (.var "ov")) 1280,   -- 1276
      .assign "ov" (.var "sn"),   -- 1277
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1278
      .jmp 1276,   -- 1279
      .br (.eq (.var "ov") (.lit 1)) 1283,   -- 1280
      .prim "vnode_release(w)",   -- 1281
      .jmp 1283,   -- 1282
      .assign "w" (.var "c"),   -- 1283
      .jmp 1285,   -- 1284
      .jmp 1286,   -- 1285
      .br (.ne (.var "r") (.lit 0)) 1289,   -- 1286
      .jmp 1308,   -- 1287
      .jmp 1289,   -- 1288
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1306,   -- 1289
      .choose "nd" (.lit 2),   -- 1290
      .br (.ne (.var "nd") (.lit 0)) 1304,   -- 1291
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1292
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1293
      .br (.ne (.var "sn") (.var "ov")) 1298,   -- 1294
      .assign "ov" (.var "sn"),   -- 1295
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1296
      .jmp 1294,   -- 1297
      .br (.eq (.var "ov") (.lit 1)) 1301,   -- 1298
      .prim "vnode_release(w)",   -- 1299
      .jmp 1301,   -- 1300
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1301
      .jmp 1308,   -- 1302
      .jmp 1305,   -- 1303
      .jmp 1308,   -- 1304
      .jmp 1306,   -- 1305
      .assign "cur" (.var "w"),   -- 1306
      .jmp 1171,   -- 1307
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1308
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1309
      .br (.ne (.var "sn") (.var "ov")) 1314,   -- 1310
      .assign "ov" (.var "sn"),   -- 1311
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1312
      .jmp 1310,   -- 1313
      .br (.eq (.var "ov") (.lit 1)) 1317,   -- 1314
      .prim "vnode_release(root)",   -- 1315
      .jmp 1317,   -- 1316
      .jmp 1319,   -- 1317
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1318
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1319
      .assign "t_" (.lit 0),   -- 1320
      .br (.eq (.var "r") (.lit 0)) 1324,   -- 1321
      .assign "hv" (.var "w"),   -- 1322
      .jmp 1324,   -- 1323
      .assign "h_" (.lit 0),   -- 1324
      .assign "h_" (.lit 0),   -- 1325
      .jmp 1642,   -- 1326
      .assign "g_" (.lit 0),   -- 1327
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1331,   -- 1328
      .assign "cr" (.lit 0),   -- 1329
      .jmp 1429,   -- 1330
      .assign "op" (.lit 7),   -- 1331
      .br (.eq (.var "hf") (.lit 0)) 1343,   -- 1332
      .choose "mf" (.lit 3),   -- 1333
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1334
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1335
      .br (.ne (.var "e") (.lit 0)) 1342,   -- 1336
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1337
      .br (.eq (.var "ok") (.var "e")) 1341,   -- 1338
      .assign "hf" (.var "mf"),   -- 1339
      .jmp 1341,   -- 1340
      .jmp 1342,   -- 1341
      .jmp 1343,   -- 1342
      .assign "h_" (.lit 0),   -- 1343
      .assign "h_" (.lit 0),   -- 1344
      .assign "h_" (.lit 0),   -- 1345
      .assign "op" (.lit 6),   -- 1346
      .br (.ne (.var "hf") (.lit 0)) 1352,   -- 1347
      .assign "f" (.var "hf"),   -- 1348
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1349
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1350
      .jmp 1352,   -- 1351
      .assign "h_" (.lit 0),   -- 1352
      .assign "h_" (.lit 0),   -- 1353
      .assign "h_" (.lit 0),   -- 1354
      .assign "cf" (.var "hf"),   -- 1355
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1359,   -- 1356
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1357
      .jmp 1429,   -- 1358
      .assign "cr" (.lit 0),   -- 1359
      .assign "op" (.lit 9),   -- 1360
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1369,   -- 1361
      .assign "f" (.var "hf"),   -- 1362
      .load "x" (Ref.at "fv" (.var "f")),   -- 1363
      .br (.ne (.var "x") (.sym "NULL" 0)) 1367,   -- 1364
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1365
      .jmp 1367,   -- 1366
      .assign "hv" (.var "x"),   -- 1367
      .jmp 1369,   -- 1368
      .assign "h_" (.lit 0),   -- 1369
      .assign "h_" (.lit 0),   -- 1370
      .assign "h_" (.lit 0),   -- 1371
      .assign "cv" (.var "hv"),   -- 1372
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1376,   -- 1373
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1374
      .jmp 1398,   -- 1375
      .choose "d" (.lit 2),   -- 1376
      .br (.eq (.var "d") (.lit 0)) 1397,   -- 1377
      .assign "op" (.lit 3),   -- 1378
      .br (.ne (.var "hv") (.lit 0)) 1392,   -- 1379
      .assign "v" (.var "hv"),   -- 1380
      .assign "hv" (.lit 0),   -- 1381
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1382
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1383
      .br (.ne (.var "sn") (.var "ov")) 1388,   -- 1384
      .assign "ov" (.var "sn"),   -- 1385
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1386
      .jmp 1384,   -- 1387
      .br (.eq (.var "ov") (.lit 1)) 1391,   -- 1388
      .prim "vnode_release(v)",   -- 1389
      .jmp 1391,   -- 1390
      .jmp 1392,   -- 1391
      .assign "h_" (.lit 0),   -- 1392
      .assign "h_" (.lit 0),   -- 1393
      .assign "h_" (.lit 0),   -- 1394
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 1395
      .jmp 1398,   -- 1396
      .assign "g_" (.lit 0),   -- 1397
      .assign "op" (.lit 8),   -- 1398
      .br (.ne (.var "hf") (.lit 0)) 1426,   -- 1399
      .assign "f" (.var "hf"),   -- 1400
      .assign "hf" (.lit 0),   -- 1401
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1402
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1403
      .br (.ne (.var "sn") (.var "ov")) 1408,   -- 1404
      .assign "ov" (.var "sn"),   -- 1405
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1406
      .jmp 1404,   -- 1407
      .br (.ne (.var "ov") (.lit 1)) 1411,   -- 1408
      .jmp 1425,   -- 1409
      .jmp 1411,   -- 1410
      .prim "file_release(f)",   -- 1411
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1412
      .br (.ne (.var "x") (.sym "NULL" 0)) 1424,   -- 1413
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1414
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1415
      .br (.ne (.var "sn") (.var "ov")) 1420,   -- 1416
      .assign "ov" (.var "sn"),   -- 1417
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1418
      .jmp 1416,   -- 1419
      .br (.eq (.var "ov") (.lit 1)) 1423,   -- 1420
      .prim "vnode_release(x)",   -- 1421
      .jmp 1423,   -- 1422
      .jmp 1424,   -- 1423
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1424
      .jmp 1426,   -- 1425
      .assign "h_" (.lit 0),   -- 1426
      .assign "h_" (.lit 0),   -- 1427
      .assign "h_" (.lit 0),   -- 1428
      .br (.eq (.var "cr") (.lit 0)) 1642,   -- 1429
      .assign "op" (.lit 13),   -- 1430
      .assign "ls" (.var "hv"),   -- 1431
      .assign "lk" (.lit 0),   -- 1432
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1448,   -- 1433
      .choose "root" (.lit 4),   -- 1434
      .br (.ne (.var "root") (.lit 0)) 1438,   -- 1435
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1436
      .jmp 1438,   -- 1437
      .br (.ne (.var "root") (.sym "NULL" 0)) 1447,   -- 1438
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1443,   -- 1439
      .assign "start" (.var "ls"),   -- 1440
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1441
      .jmp 1446,   -- 1442
      .choose "start" (.lit 3),   -- 1443
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1444
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1445
      .jmp 1447,   -- 1446
      .jmp 1458,   -- 1447
      .choose "m" (.lit 3),   -- 1448
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1449
      .br (.ne (.var "x") (.sym "NULL" 0)) 1453,   -- 1450
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1451
      .jmp 1453,   -- 1452
      .assign "root" (.var "x"),   -- 1453
      .br (.ne (.var "root") (.sym "NULL" 0)) 1458,   -- 1454
      .assign "start" (.var "root"),   -- 1455
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1456
      .jmp 1458,   -- 1457
      .br (.ne (.var "root") (.sym "NULL" 0)) 1621,   -- 1458
      .assign "cur" (.var "start"),   -- 1459
      .choose "wk" (.lit 2),   -- 1460
      .br (.ne (.var "wk") (.lit 0)) 1474,   -- 1461
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1462
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1463
      .br (.ne (.var "sn") (.var "ov")) 1468,   -- 1464
      .assign "ov" (.var "sn"),   -- 1465
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1466
      .jmp 1464,   -- 1467
      .br (.eq (.var "ov") (.lit 1)) 1471,   -- 1468
      .prim "vnode_release(cur)",   -- 1469
      .jmp 1471,   -- 1470
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1471
      .assign "cur" (.var "root"),   -- 1472
      .jmp 1474,   -- 1473
      .br .tt 1611,   -- 1474
      .choose "wk" (.lit 5),   -- 1475
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1481,   -- 1476
      .assign "w" (.var "cur"),   -- 1477
      .assign "r" (.lit 0),   -- 1478
      .jmp 1611,   -- 1479
      .jmp 1481,   -- 1480
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1494,   -- 1481
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1482
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1483
      .br (.ne (.var "sn") (.var "ov")) 1488,   -- 1484
      .assign "ov" (.var "sn"),   -- 1485
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1486
      .jmp 1484,   -- 1487
      .br (.eq (.var "ov") (.lit 1)) 1491,   -- 1488
      .prim "vnode_release(cur)",   -- 1489
      .jmp 1491,   -- 1490
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1491
      .jmp 1611,   -- 1492
      .jmp 1494,   -- 1493
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1507,   -- 1494
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1495
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1496
      .br (.ne (.var "sn") (.var "ov")) 1501,   -- 1497
      .assign "ov" (.var "sn"),   -- 1498
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1499
      .jmp 1497,   -- 1500
      .br (.eq (.var "ov") (.lit 1)) 1504,   -- 1501
      .prim "vnode_release(cur)",   -- 1502
      .jmp 1504,   -- 1503
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1504
      .jmp 1611,   -- 1505
      .jmp 1507,   -- 1506
      .assign "dir" (.var "cur"),   -- 1507
      .choose "sk" (.lit 4),   -- 1508
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1522,   -- 1509
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1510
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1511
      .br (.ne (.var "sn") (.var "ov")) 1516,   -- 1512
      .assign "ov" (.var "sn"),   -- 1513
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1514
      .jmp 1512,   -- 1515
      .br (.eq (.var "ov") (.lit 1)) 1519,   -- 1516
      .prim "vnode_release(dir)",   -- 1517
      .jmp 1519,   -- 1518
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1519
      .jmp 1589,   -- 1520
      .jmp 1522,   -- 1521
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1527,   -- 1522
      .assign "w" (.var "dir"),   -- 1523
      .assign "r" (.lit 0),   -- 1524
      .jmp 1589,   -- 1525
      .jmp 1527,   -- 1526
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1551,   -- 1527
      .choose "m" (.lit 3),   -- 1528
      .br (.ne (.var "m") (.sym "NULL" 0)) 1550,   -- 1529
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1530
      .br (.ne (.var "x") (.sym "NULL" 0)) 1534,   -- 1531
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1532
      .jmp 1534,   -- 1533
      .assign "c" (.var "x"),   -- 1534
      .br (.ne (.var "c") (.sym "NULL" 0)) 1548,   -- 1535
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1536
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1537
      .br (.ne (.var "sn") (.var "ov")) 1542,   -- 1538
      .assign "ov" (.var "sn"),   -- 1539
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1540
      .jmp 1538,   -- 1541
      .br (.eq (.var "ov") (.lit 1)) 1545,   -- 1542
      .prim "vnode_release(dir)",   -- 1543
      .jmp 1545,   -- 1544
      .assign "dir" (.var "c"),   -- 1545
      .choose "m" (.lit 3),   -- 1546
      .jmp 1549,   -- 1547
      .assign "m" (.sym "NULL" 0),   -- 1548
      .jmp 1529,   -- 1549
      .jmp 1551,   -- 1550
      .choose "w" (.lit 4),   -- 1551
      .br (.ne (.var "w") (.lit 0)) 1556,   -- 1552
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1553
      .assign "r" (.lit 0),   -- 1554
      .jmp 1557,   -- 1555
      .assign "r" (.lit 1),   -- 1556
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1557
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1558
      .br (.ne (.var "sn") (.var "ov")) 1563,   -- 1559
      .assign "ov" (.var "sn"),   -- 1560
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1561
      .jmp 1559,   -- 1562
      .br (.eq (.var "ov") (.lit 1)) 1566,   -- 1563
      .prim "vnode_release(dir)",   -- 1564
      .jmp 1566,   -- 1565
      .br (.ne (.var "r") (.lit 0)) 1569,   -- 1566
      .jmp 1589,   -- 1567
      .jmp 1569,   -- 1568
      .choose "m" (.lit 3),   -- 1569
      .br (.ne (.var "m") (.sym "NULL" 0)) 1589,   -- 1570
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1571
      .br (.ne (.var "x") (.sym "NULL" 0)) 1575,   -- 1572
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1573
      .jmp 1575,   -- 1574
      .assign "c" (.var "x"),   -- 1575
      .br (.ne (.var "c") (.sym "NULL" 0)) 1588,   -- 1576
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1577
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1578
      .br (.ne (.var "sn") (.var "ov")) 1583,   -- 1579
      .assign "ov" (.var "sn"),   -- 1580
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1581
      .jmp 1579,   -- 1582
      .br (.eq (.var "ov") (.lit 1)) 1586,   -- 1583
      .prim "vnode_release(w)",   -- 1584
      .jmp 1586,   -- 1585
      .assign "w" (.var "c"),   -- 1586
      .jmp 1588,   -- 1587
      .jmp 1589,   -- 1588
      .br (.ne (.var "r") (.lit 0)) 1592,   -- 1589
      .jmp 1611,   -- 1590
      .jmp 1592,   -- 1591
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1609,   -- 1592
      .choose "nd" (.lit 2),   -- 1593
      .br (.ne (.var "nd") (.lit 0)) 1607,   -- 1594
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1595
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1596
      .br (.ne (.var "sn") (.var "ov")) 1601,   -- 1597
      .assign "ov" (.var "sn"),   -- 1598
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1599
      .jmp 1597,   -- 1600
      .br (.eq (.var "ov") (.lit 1)) 1604,   -- 1601
      .prim "vnode_release(w)",   -- 1602
      .jmp 1604,   -- 1603
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1604
      .jmp 1611,   -- 1605
      .jmp 1608,   -- 1606
      .jmp 1611,   -- 1607
      .jmp 1609,   -- 1608
      .assign "cur" (.var "w"),   -- 1609
      .jmp 1474,   -- 1610
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1611
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1612
      .br (.ne (.var "sn") (.var "ov")) 1617,   -- 1613
      .assign "ov" (.var "sn"),   -- 1614
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1615
      .jmp 1613,   -- 1616
      .br (.eq (.var "ov") (.lit 1)) 1620,   -- 1617
      .prim "vnode_release(root)",   -- 1618
      .jmp 1620,   -- 1619
      .jmp 1622,   -- 1620
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1621
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1622
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1636,   -- 1623
      .assign "v" (.var "hv"),   -- 1624
      .assign "hv" (.lit 0),   -- 1625
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1626
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1627
      .br (.ne (.var "sn") (.var "ov")) 1632,   -- 1628
      .assign "ov" (.var "sn"),   -- 1629
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1630
      .jmp 1628,   -- 1631
      .br (.eq (.var "ov") (.lit 1)) 1635,   -- 1632
      .prim "vnode_release(v)",   -- 1633
      .jmp 1635,   -- 1634
      .jmp 1636,   -- 1635
      .br (.eq (.var "r") (.lit 0)) 1639,   -- 1636
      .assign "hv" (.var "w"),   -- 1637
      .jmp 1639,   -- 1638
      .assign "h_" (.lit 0),   -- 1639
      .assign "h_" (.lit 0),   -- 1640
      .jmp 1642,   -- 1641
      .assign "cv" (.var "hv"),   -- 1642
      .br (.ne (.var "cv") (.sym "NULL" 0)) 1663,   -- 1643
      .choose "cr" (.lit 18446744073709551616),   -- 1644
      .assign "op" (.lit 3),   -- 1645
      .br (.ne (.var "hv") (.lit 0)) 1659,   -- 1646
      .assign "v" (.var "hv"),   -- 1647
      .assign "hv" (.lit 0),   -- 1648
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1649
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1650
      .br (.ne (.var "sn") (.var "ov")) 1655,   -- 1651
      .assign "ov" (.var "sn"),   -- 1652
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1653
      .jmp 1651,   -- 1654
      .br (.eq (.var "ov") (.lit 1)) 1658,   -- 1655
      .prim "vnode_release(v)",   -- 1656
      .jmp 1658,   -- 1657
      .jmp 1659,   -- 1658
      .assign "h_" (.lit 0),   -- 1659
      .assign "h_" (.lit 0),   -- 1660
      .assign "h_" (.lit 0),   -- 1661
      .jmp 1663,   -- 1662
      .jmp 3989,   -- 1663
      .br (.eq (.var "kind") (.lit 2)) 2591,   -- 1664
      .choose "ce" (.lit 2),   -- 1665
      .br (.ne (.var "ce") (.lit 0)) 1767,   -- 1666
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1670,   -- 1667
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1668
      .jmp 1766,   -- 1669
      .assign "op" (.lit 7),   -- 1670
      .br (.eq (.var "hf") (.lit 0)) 1682,   -- 1671
      .choose "mf" (.lit 3),   -- 1672
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1673
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1674
      .br (.ne (.var "e") (.lit 0)) 1681,   -- 1675
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1676
      .br (.eq (.var "ok") (.var "e")) 1680,   -- 1677
      .assign "hf" (.var "mf"),   -- 1678
      .jmp 1680,   -- 1679
      .jmp 1681,   -- 1680
      .jmp 1682,   -- 1681
      .assign "h_" (.lit 0),   -- 1682
      .assign "h_" (.lit 0),   -- 1683
      .assign "h_" (.lit 0),   -- 1684
      .assign "op" (.lit 6),   -- 1685
      .br (.ne (.var "hf") (.lit 0)) 1691,   -- 1686
      .assign "f" (.var "hf"),   -- 1687
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1688
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1689
      .jmp 1691,   -- 1690
      .assign "h_" (.lit 0),   -- 1691
      .assign "h_" (.lit 0),   -- 1692
      .assign "h_" (.lit 0),   -- 1693
      .assign "cf" (.var "hf"),   -- 1694
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1698,   -- 1695
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1696
      .jmp 1766,   -- 1697
      .assign "op" (.lit 9),   -- 1698
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1707,   -- 1699
      .assign "f" (.var "hf"),   -- 1700
      .load "x" (Ref.at "fv" (.var "f")),   -- 1701
      .br (.ne (.var "x") (.sym "NULL" 0)) 1705,   -- 1702
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1703
      .jmp 1705,   -- 1704
      .assign "hv" (.var "x"),   -- 1705
      .jmp 1707,   -- 1706
      .assign "h_" (.lit 0),   -- 1707
      .assign "h_" (.lit 0),   -- 1708
      .assign "h_" (.lit 0),   -- 1709
      .assign "cv" (.var "hv"),   -- 1710
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1714,   -- 1711
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1712
      .jmp 1735,   -- 1713
      .choose "cr" (.lit 18446744073709551616),   -- 1714
      .br (.eq (.var "cr") (.sym "ERR(EINVAL)" 18446744073709551594)) 1718,   -- 1715
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1716
      .jmp 1718,   -- 1717
      .assign "op" (.lit 3),   -- 1718
      .br (.ne (.var "hv") (.lit 0)) 1732,   -- 1719
      .assign "v" (.var "hv"),   -- 1720
      .assign "hv" (.lit 0),   -- 1721
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1722
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1723
      .br (.ne (.var "sn") (.var "ov")) 1728,   -- 1724
      .assign "ov" (.var "sn"),   -- 1725
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1726
      .jmp 1724,   -- 1727
      .br (.eq (.var "ov") (.lit 1)) 1731,   -- 1728
      .prim "vnode_release(v)",   -- 1729
      .jmp 1731,   -- 1730
      .jmp 1732,   -- 1731
      .assign "h_" (.lit 0),   -- 1732
      .assign "h_" (.lit 0),   -- 1733
      .assign "h_" (.lit 0),   -- 1734
      .assign "op" (.lit 8),   -- 1735
      .br (.ne (.var "hf") (.lit 0)) 1763,   -- 1736
      .assign "f" (.var "hf"),   -- 1737
      .assign "hf" (.lit 0),   -- 1738
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1739
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1740
      .br (.ne (.var "sn") (.var "ov")) 1745,   -- 1741
      .assign "ov" (.var "sn"),   -- 1742
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1743
      .jmp 1741,   -- 1744
      .br (.ne (.var "ov") (.lit 1)) 1748,   -- 1745
      .jmp 1762,   -- 1746
      .jmp 1748,   -- 1747
      .prim "file_release(f)",   -- 1748
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1749
      .br (.ne (.var "x") (.sym "NULL" 0)) 1761,   -- 1750
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1751
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1752
      .br (.ne (.var "sn") (.var "ov")) 1757,   -- 1753
      .assign "ov" (.var "sn"),   -- 1754
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1755
      .jmp 1753,   -- 1756
      .br (.eq (.var "ov") (.lit 1)) 1760,   -- 1757
      .prim "vnode_release(x)",   -- 1758
      .jmp 1760,   -- 1759
      .jmp 1761,   -- 1760
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1761
      .jmp 1763,   -- 1762
      .assign "h_" (.lit 0),   -- 1763
      .assign "h_" (.lit 0),   -- 1764
      .assign "h_" (.lit 0),   -- 1765
      .jmp 2590,   -- 1766
      .choose "ce" (.lit 2),   -- 1767
      .br (.ne (.var "ce") (.lit 0)) 2052,   -- 1768
      .choose "a" (.lit 2),   -- 1769
      .br (.eq (.var "a") (.lit 0)) 1773,   -- 1770
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1771
      .jmp 2051,   -- 1772
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1974,   -- 1773
      .assign "op" (.lit 13),   -- 1774
      .assign "ls" (.var "hv"),   -- 1775
      .assign "lk" (.lit 0),   -- 1776
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1792,   -- 1777
      .choose "root" (.lit 4),   -- 1778
      .br (.ne (.var "root") (.lit 0)) 1782,   -- 1779
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1780
      .jmp 1782,   -- 1781
      .br (.ne (.var "root") (.sym "NULL" 0)) 1791,   -- 1782
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1787,   -- 1783
      .assign "start" (.var "ls"),   -- 1784
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1785
      .jmp 1790,   -- 1786
      .choose "start" (.lit 3),   -- 1787
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1788
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1789
      .jmp 1791,   -- 1790
      .jmp 1802,   -- 1791
      .choose "m" (.lit 3),   -- 1792
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1793
      .br (.ne (.var "x") (.sym "NULL" 0)) 1797,   -- 1794
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1795
      .jmp 1797,   -- 1796
      .assign "root" (.var "x"),   -- 1797
      .br (.ne (.var "root") (.sym "NULL" 0)) 1802,   -- 1798
      .assign "start" (.var "root"),   -- 1799
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1800
      .jmp 1802,   -- 1801
      .br (.ne (.var "root") (.sym "NULL" 0)) 1965,   -- 1802
      .assign "cur" (.var "start"),   -- 1803
      .choose "wk" (.lit 2),   -- 1804
      .br (.ne (.var "wk") (.lit 0)) 1818,   -- 1805
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1806
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1807
      .br (.ne (.var "sn") (.var "ov")) 1812,   -- 1808
      .assign "ov" (.var "sn"),   -- 1809
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1810
      .jmp 1808,   -- 1811
      .br (.eq (.var "ov") (.lit 1)) 1815,   -- 1812
      .prim "vnode_release(cur)",   -- 1813
      .jmp 1815,   -- 1814
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1815
      .assign "cur" (.var "root"),   -- 1816
      .jmp 1818,   -- 1817
      .br .tt 1955,   -- 1818
      .choose "wk" (.lit 5),   -- 1819
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1825,   -- 1820
      .assign "w" (.var "cur"),   -- 1821
      .assign "r" (.lit 0),   -- 1822
      .jmp 1955,   -- 1823
      .jmp 1825,   -- 1824
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1838,   -- 1825
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1826
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1827
      .br (.ne (.var "sn") (.var "ov")) 1832,   -- 1828
      .assign "ov" (.var "sn"),   -- 1829
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1830
      .jmp 1828,   -- 1831
      .br (.eq (.var "ov") (.lit 1)) 1835,   -- 1832
      .prim "vnode_release(cur)",   -- 1833
      .jmp 1835,   -- 1834
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1835
      .jmp 1955,   -- 1836
      .jmp 1838,   -- 1837
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1851,   -- 1838
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1839
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1840
      .br (.ne (.var "sn") (.var "ov")) 1845,   -- 1841
      .assign "ov" (.var "sn"),   -- 1842
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1843
      .jmp 1841,   -- 1844
      .br (.eq (.var "ov") (.lit 1)) 1848,   -- 1845
      .prim "vnode_release(cur)",   -- 1846
      .jmp 1848,   -- 1847
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1848
      .jmp 1955,   -- 1849
      .jmp 1851,   -- 1850
      .assign "dir" (.var "cur"),   -- 1851
      .choose "sk" (.lit 4),   -- 1852
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1866,   -- 1853
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1854
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1855
      .br (.ne (.var "sn") (.var "ov")) 1860,   -- 1856
      .assign "ov" (.var "sn"),   -- 1857
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1858
      .jmp 1856,   -- 1859
      .br (.eq (.var "ov") (.lit 1)) 1863,   -- 1860
      .prim "vnode_release(dir)",   -- 1861
      .jmp 1863,   -- 1862
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1863
      .jmp 1933,   -- 1864
      .jmp 1866,   -- 1865
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1871,   -- 1866
      .assign "w" (.var "dir"),   -- 1867
      .assign "r" (.lit 0),   -- 1868
      .jmp 1933,   -- 1869
      .jmp 1871,   -- 1870
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1895,   -- 1871
      .choose "m" (.lit 3),   -- 1872
      .br (.ne (.var "m") (.sym "NULL" 0)) 1894,   -- 1873
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1874
      .br (.ne (.var "x") (.sym "NULL" 0)) 1878,   -- 1875
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1876
      .jmp 1878,   -- 1877
      .assign "c" (.var "x"),   -- 1878
      .br (.ne (.var "c") (.sym "NULL" 0)) 1892,   -- 1879
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1880
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1881
      .br (.ne (.var "sn") (.var "ov")) 1886,   -- 1882
      .assign "ov" (.var "sn"),   -- 1883
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1884
      .jmp 1882,   -- 1885
      .br (.eq (.var "ov") (.lit 1)) 1889,   -- 1886
      .prim "vnode_release(dir)",   -- 1887
      .jmp 1889,   -- 1888
      .assign "dir" (.var "c"),   -- 1889
      .choose "m" (.lit 3),   -- 1890
      .jmp 1893,   -- 1891
      .assign "m" (.sym "NULL" 0),   -- 1892
      .jmp 1873,   -- 1893
      .jmp 1895,   -- 1894
      .choose "w" (.lit 4),   -- 1895
      .br (.ne (.var "w") (.lit 0)) 1900,   -- 1896
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1897
      .assign "r" (.lit 0),   -- 1898
      .jmp 1901,   -- 1899
      .assign "r" (.lit 1),   -- 1900
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1901
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1902
      .br (.ne (.var "sn") (.var "ov")) 1907,   -- 1903
      .assign "ov" (.var "sn"),   -- 1904
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1905
      .jmp 1903,   -- 1906
      .br (.eq (.var "ov") (.lit 1)) 1910,   -- 1907
      .prim "vnode_release(dir)",   -- 1908
      .jmp 1910,   -- 1909
      .br (.ne (.var "r") (.lit 0)) 1913,   -- 1910
      .jmp 1933,   -- 1911
      .jmp 1913,   -- 1912
      .choose "m" (.lit 3),   -- 1913
      .br (.ne (.var "m") (.sym "NULL" 0)) 1933,   -- 1914
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1915
      .br (.ne (.var "x") (.sym "NULL" 0)) 1919,   -- 1916
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1917
      .jmp 1919,   -- 1918
      .assign "c" (.var "x"),   -- 1919
      .br (.ne (.var "c") (.sym "NULL" 0)) 1932,   -- 1920
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1921
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1922
      .br (.ne (.var "sn") (.var "ov")) 1927,   -- 1923
      .assign "ov" (.var "sn"),   -- 1924
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1925
      .jmp 1923,   -- 1926
      .br (.eq (.var "ov") (.lit 1)) 1930,   -- 1927
      .prim "vnode_release(w)",   -- 1928
      .jmp 1930,   -- 1929
      .assign "w" (.var "c"),   -- 1930
      .jmp 1932,   -- 1931
      .jmp 1933,   -- 1932
      .br (.ne (.var "r") (.lit 0)) 1936,   -- 1933
      .jmp 1955,   -- 1934
      .jmp 1936,   -- 1935
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1953,   -- 1936
      .choose "nd" (.lit 2),   -- 1937
      .br (.ne (.var "nd") (.lit 0)) 1951,   -- 1938
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1939
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1940
      .br (.ne (.var "sn") (.var "ov")) 1945,   -- 1941
      .assign "ov" (.var "sn"),   -- 1942
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1943
      .jmp 1941,   -- 1944
      .br (.eq (.var "ov") (.lit 1)) 1948,   -- 1945
      .prim "vnode_release(w)",   -- 1946
      .jmp 1948,   -- 1947
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1948
      .jmp 1955,   -- 1949
      .jmp 1952,   -- 1950
      .jmp 1955,   -- 1951
      .jmp 1953,   -- 1952
      .assign "cur" (.var "w"),   -- 1953
      .jmp 1818,   -- 1954
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1955
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1956
      .br (.ne (.var "sn") (.var "ov")) 1961,   -- 1957
      .assign "ov" (.var "sn"),   -- 1958
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1959
      .jmp 1957,   -- 1960
      .br (.eq (.var "ov") (.lit 1)) 1964,   -- 1961
      .prim "vnode_release(root)",   -- 1962
      .jmp 1964,   -- 1963
      .jmp 1966,   -- 1964
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1965
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1966
      .assign "t_" (.lit 0),   -- 1967
      .br (.eq (.var "r") (.lit 0)) 1971,   -- 1968
      .assign "hv" (.var "w"),   -- 1969
      .jmp 1971,   -- 1970
      .assign "h_" (.lit 0),   -- 1971
      .assign "h_" (.lit 0),   -- 1972
      .jmp 2051,   -- 1973
      .assign "op" (.lit 7),   -- 1974
      .br (.eq (.var "hf") (.lit 0)) 1986,   -- 1975
      .choose "mf" (.lit 3),   -- 1976
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1977
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1978
      .br (.ne (.var "e") (.lit 0)) 1985,   -- 1979
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1980
      .br (.eq (.var "ok") (.var "e")) 1984,   -- 1981
      .assign "hf" (.var "mf"),   -- 1982
      .jmp 1984,   -- 1983
      .jmp 1985,   -- 1984
      .jmp 1986,   -- 1985
      .assign "h_" (.lit 0),   -- 1986
      .assign "h_" (.lit 0),   -- 1987
      .assign "h_" (.lit 0),   -- 1988
      .assign "op" (.lit 6),   -- 1989
      .br (.ne (.var "hf") (.lit 0)) 1995,   -- 1990
      .assign "f" (.var "hf"),   -- 1991
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1992
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1993
      .jmp 1995,   -- 1994
      .assign "h_" (.lit 0),   -- 1995
      .assign "h_" (.lit 0),   -- 1996
      .assign "h_" (.lit 0),   -- 1997
      .assign "cf" (.var "hf"),   -- 1998
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2002,   -- 1999
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2000
      .jmp 2051,   -- 2001
      .assign "op" (.lit 9),   -- 2002
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2011,   -- 2003
      .assign "f" (.var "hf"),   -- 2004
      .load "x" (Ref.at "fv" (.var "f")),   -- 2005
      .br (.ne (.var "x") (.sym "NULL" 0)) 2009,   -- 2006
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2007
      .jmp 2009,   -- 2008
      .assign "hv" (.var "x"),   -- 2009
      .jmp 2011,   -- 2010
      .assign "h_" (.lit 0),   -- 2011
      .assign "h_" (.lit 0),   -- 2012
      .assign "h_" (.lit 0),   -- 2013
      .assign "cv" (.var "hv"),   -- 2014
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2018,   -- 2015
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2016
      .jmp 2020,   -- 2017
      .assign "cr" (.lit 0),   -- 2018
      .assign "g_" (.lit 0),   -- 2019
      .assign "op" (.lit 8),   -- 2020
      .br (.ne (.var "hf") (.lit 0)) 2048,   -- 2021
      .assign "f" (.var "hf"),   -- 2022
      .assign "hf" (.lit 0),   -- 2023
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2024
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2025
      .br (.ne (.var "sn") (.var "ov")) 2030,   -- 2026
      .assign "ov" (.var "sn"),   -- 2027
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2028
      .jmp 2026,   -- 2029
      .br (.ne (.var "ov") (.lit 1)) 2033,   -- 2030
      .jmp 2047,   -- 2031
      .jmp 2033,   -- 2032
      .prim "file_release(f)",   -- 2033
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2034
      .br (.ne (.var "x") (.sym "NULL" 0)) 2046,   -- 2035
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2036
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2037
      .br (.ne (.var "sn") (.var "ov")) 2042,   -- 2038
      .assign "ov" (.var "sn"),   -- 2039
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2040
      .jmp 2038,   -- 2041
      .br (.eq (.var "ov") (.lit 1)) 2045,   -- 2042
      .prim "vnode_release(x)",   -- 2043
      .jmp 2045,   -- 2044
      .jmp 2046,   -- 2045
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2046
      .jmp 2048,   -- 2047
      .assign "h_" (.lit 0),   -- 2048
      .assign "h_" (.lit 0),   -- 2049
      .assign "h_" (.lit 0),   -- 2050
      .jmp 2569,   -- 2051
      .choose "b" (.lit 2),   -- 2052
      .br (.ne (.var "b") (.lit 0)) 2254,   -- 2053
      .assign "op" (.lit 13),   -- 2054
      .assign "ls" (.var "hv"),   -- 2055
      .assign "lk" (.lit 0),   -- 2056
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2072,   -- 2057
      .choose "root" (.lit 4),   -- 2058
      .br (.ne (.var "root") (.lit 0)) 2062,   -- 2059
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2060
      .jmp 2062,   -- 2061
      .br (.ne (.var "root") (.sym "NULL" 0)) 2071,   -- 2062
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2067,   -- 2063
      .assign "start" (.var "ls"),   -- 2064
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2065
      .jmp 2070,   -- 2066
      .choose "start" (.lit 3),   -- 2067
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2068
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2069
      .jmp 2071,   -- 2070
      .jmp 2082,   -- 2071
      .choose "m" (.lit 3),   -- 2072
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2073
      .br (.ne (.var "x") (.sym "NULL" 0)) 2077,   -- 2074
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2075
      .jmp 2077,   -- 2076
      .assign "root" (.var "x"),   -- 2077
      .br (.ne (.var "root") (.sym "NULL" 0)) 2082,   -- 2078
      .assign "start" (.var "root"),   -- 2079
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2080
      .jmp 2082,   -- 2081
      .br (.ne (.var "root") (.sym "NULL" 0)) 2245,   -- 2082
      .assign "cur" (.var "start"),   -- 2083
      .choose "wk" (.lit 2),   -- 2084
      .br (.ne (.var "wk") (.lit 0)) 2098,   -- 2085
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2086
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2087
      .br (.ne (.var "sn") (.var "ov")) 2092,   -- 2088
      .assign "ov" (.var "sn"),   -- 2089
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2090
      .jmp 2088,   -- 2091
      .br (.eq (.var "ov") (.lit 1)) 2095,   -- 2092
      .prim "vnode_release(cur)",   -- 2093
      .jmp 2095,   -- 2094
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2095
      .assign "cur" (.var "root"),   -- 2096
      .jmp 2098,   -- 2097
      .br .tt 2235,   -- 2098
      .choose "wk" (.lit 5),   -- 2099
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2105,   -- 2100
      .assign "w" (.var "cur"),   -- 2101
      .assign "r" (.lit 0),   -- 2102
      .jmp 2235,   -- 2103
      .jmp 2105,   -- 2104
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2118,   -- 2105
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2106
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2107
      .br (.ne (.var "sn") (.var "ov")) 2112,   -- 2108
      .assign "ov" (.var "sn"),   -- 2109
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2110
      .jmp 2108,   -- 2111
      .br (.eq (.var "ov") (.lit 1)) 2115,   -- 2112
      .prim "vnode_release(cur)",   -- 2113
      .jmp 2115,   -- 2114
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2115
      .jmp 2235,   -- 2116
      .jmp 2118,   -- 2117
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2131,   -- 2118
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2119
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2120
      .br (.ne (.var "sn") (.var "ov")) 2125,   -- 2121
      .assign "ov" (.var "sn"),   -- 2122
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2123
      .jmp 2121,   -- 2124
      .br (.eq (.var "ov") (.lit 1)) 2128,   -- 2125
      .prim "vnode_release(cur)",   -- 2126
      .jmp 2128,   -- 2127
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2128
      .jmp 2235,   -- 2129
      .jmp 2131,   -- 2130
      .assign "dir" (.var "cur"),   -- 2131
      .choose "sk" (.lit 4),   -- 2132
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2146,   -- 2133
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2134
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2135
      .br (.ne (.var "sn") (.var "ov")) 2140,   -- 2136
      .assign "ov" (.var "sn"),   -- 2137
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2138
      .jmp 2136,   -- 2139
      .br (.eq (.var "ov") (.lit 1)) 2143,   -- 2140
      .prim "vnode_release(dir)",   -- 2141
      .jmp 2143,   -- 2142
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2143
      .jmp 2213,   -- 2144
      .jmp 2146,   -- 2145
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2151,   -- 2146
      .assign "w" (.var "dir"),   -- 2147
      .assign "r" (.lit 0),   -- 2148
      .jmp 2213,   -- 2149
      .jmp 2151,   -- 2150
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2175,   -- 2151
      .choose "m" (.lit 3),   -- 2152
      .br (.ne (.var "m") (.sym "NULL" 0)) 2174,   -- 2153
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2154
      .br (.ne (.var "x") (.sym "NULL" 0)) 2158,   -- 2155
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2156
      .jmp 2158,   -- 2157
      .assign "c" (.var "x"),   -- 2158
      .br (.ne (.var "c") (.sym "NULL" 0)) 2172,   -- 2159
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2160
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2161
      .br (.ne (.var "sn") (.var "ov")) 2166,   -- 2162
      .assign "ov" (.var "sn"),   -- 2163
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2164
      .jmp 2162,   -- 2165
      .br (.eq (.var "ov") (.lit 1)) 2169,   -- 2166
      .prim "vnode_release(dir)",   -- 2167
      .jmp 2169,   -- 2168
      .assign "dir" (.var "c"),   -- 2169
      .choose "m" (.lit 3),   -- 2170
      .jmp 2173,   -- 2171
      .assign "m" (.sym "NULL" 0),   -- 2172
      .jmp 2153,   -- 2173
      .jmp 2175,   -- 2174
      .choose "w" (.lit 4),   -- 2175
      .br (.ne (.var "w") (.lit 0)) 2180,   -- 2176
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2177
      .assign "r" (.lit 0),   -- 2178
      .jmp 2181,   -- 2179
      .assign "r" (.lit 1),   -- 2180
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2181
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2182
      .br (.ne (.var "sn") (.var "ov")) 2187,   -- 2183
      .assign "ov" (.var "sn"),   -- 2184
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2185
      .jmp 2183,   -- 2186
      .br (.eq (.var "ov") (.lit 1)) 2190,   -- 2187
      .prim "vnode_release(dir)",   -- 2188
      .jmp 2190,   -- 2189
      .br (.ne (.var "r") (.lit 0)) 2193,   -- 2190
      .jmp 2213,   -- 2191
      .jmp 2193,   -- 2192
      .choose "m" (.lit 3),   -- 2193
      .br (.ne (.var "m") (.sym "NULL" 0)) 2213,   -- 2194
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2195
      .br (.ne (.var "x") (.sym "NULL" 0)) 2199,   -- 2196
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2197
      .jmp 2199,   -- 2198
      .assign "c" (.var "x"),   -- 2199
      .br (.ne (.var "c") (.sym "NULL" 0)) 2212,   -- 2200
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2201
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2202
      .br (.ne (.var "sn") (.var "ov")) 2207,   -- 2203
      .assign "ov" (.var "sn"),   -- 2204
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2205
      .jmp 2203,   -- 2206
      .br (.eq (.var "ov") (.lit 1)) 2210,   -- 2207
      .prim "vnode_release(w)",   -- 2208
      .jmp 2210,   -- 2209
      .assign "w" (.var "c"),   -- 2210
      .jmp 2212,   -- 2211
      .jmp 2213,   -- 2212
      .br (.ne (.var "r") (.lit 0)) 2216,   -- 2213
      .jmp 2235,   -- 2214
      .jmp 2216,   -- 2215
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 2233,   -- 2216
      .choose "nd" (.lit 2),   -- 2217
      .br (.ne (.var "nd") (.lit 0)) 2231,   -- 2218
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2219
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2220
      .br (.ne (.var "sn") (.var "ov")) 2225,   -- 2221
      .assign "ov" (.var "sn"),   -- 2222
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2223
      .jmp 2221,   -- 2224
      .br (.eq (.var "ov") (.lit 1)) 2228,   -- 2225
      .prim "vnode_release(w)",   -- 2226
      .jmp 2228,   -- 2227
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2228
      .jmp 2235,   -- 2229
      .jmp 2232,   -- 2230
      .jmp 2235,   -- 2231
      .jmp 2233,   -- 2232
      .assign "cur" (.var "w"),   -- 2233
      .jmp 2098,   -- 2234
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2235
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2236
      .br (.ne (.var "sn") (.var "ov")) 2241,   -- 2237
      .assign "ov" (.var "sn"),   -- 2238
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2239
      .jmp 2237,   -- 2240
      .br (.eq (.var "ov") (.lit 1)) 2244,   -- 2241
      .prim "vnode_release(root)",   -- 2242
      .jmp 2244,   -- 2243
      .jmp 2246,   -- 2244
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2245
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2246
      .assign "t_" (.lit 0),   -- 2247
      .br (.eq (.var "r") (.lit 0)) 2251,   -- 2248
      .assign "hv" (.var "w"),   -- 2249
      .jmp 2251,   -- 2250
      .assign "h_" (.lit 0),   -- 2251
      .assign "h_" (.lit 0),   -- 2252
      .jmp 2569,   -- 2253
      .assign "g_" (.lit 0),   -- 2254
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 2258,   -- 2255
      .assign "cr" (.lit 0),   -- 2256
      .jmp 2356,   -- 2257
      .assign "op" (.lit 7),   -- 2258
      .br (.eq (.var "hf") (.lit 0)) 2270,   -- 2259
      .choose "mf" (.lit 3),   -- 2260
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 2261
      .load "e" (Ref.at "fext" (.var "mf")),   -- 2262
      .br (.ne (.var "e") (.lit 0)) 2269,   -- 2263
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2264
      .br (.eq (.var "ok") (.var "e")) 2268,   -- 2265
      .assign "hf" (.var "mf"),   -- 2266
      .jmp 2268,   -- 2267
      .jmp 2269,   -- 2268
      .jmp 2270,   -- 2269
      .assign "h_" (.lit 0),   -- 2270
      .assign "h_" (.lit 0),   -- 2271
      .assign "h_" (.lit 0),   -- 2272
      .assign "op" (.lit 6),   -- 2273
      .br (.ne (.var "hf") (.lit 0)) 2279,   -- 2274
      .assign "f" (.var "hf"),   -- 2275
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 2276
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2277
      .jmp 2279,   -- 2278
      .assign "h_" (.lit 0),   -- 2279
      .assign "h_" (.lit 0),   -- 2280
      .assign "h_" (.lit 0),   -- 2281
      .assign "cf" (.var "hf"),   -- 2282
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2286,   -- 2283
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2284
      .jmp 2356,   -- 2285
      .assign "cr" (.lit 0),   -- 2286
      .assign "op" (.lit 9),   -- 2287
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2296,   -- 2288
      .assign "f" (.var "hf"),   -- 2289
      .load "x" (Ref.at "fv" (.var "f")),   -- 2290
      .br (.ne (.var "x") (.sym "NULL" 0)) 2294,   -- 2291
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2292
      .jmp 2294,   -- 2293
      .assign "hv" (.var "x"),   -- 2294
      .jmp 2296,   -- 2295
      .assign "h_" (.lit 0),   -- 2296
      .assign "h_" (.lit 0),   -- 2297
      .assign "h_" (.lit 0),   -- 2298
      .assign "cv" (.var "hv"),   -- 2299
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2303,   -- 2300
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2301
      .jmp 2325,   -- 2302
      .choose "d" (.lit 2),   -- 2303
      .br (.eq (.var "d") (.lit 0)) 2324,   -- 2304
      .assign "op" (.lit 3),   -- 2305
      .br (.ne (.var "hv") (.lit 0)) 2319,   -- 2306
      .assign "v" (.var "hv"),   -- 2307
      .assign "hv" (.lit 0),   -- 2308
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2309
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2310
      .br (.ne (.var "sn") (.var "ov")) 2315,   -- 2311
      .assign "ov" (.var "sn"),   -- 2312
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2313
      .jmp 2311,   -- 2314
      .br (.eq (.var "ov") (.lit 1)) 2318,   -- 2315
      .prim "vnode_release(v)",   -- 2316
      .jmp 2318,   -- 2317
      .jmp 2319,   -- 2318
      .assign "h_" (.lit 0),   -- 2319
      .assign "h_" (.lit 0),   -- 2320
      .assign "h_" (.lit 0),   -- 2321
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2322
      .jmp 2325,   -- 2323
      .assign "g_" (.lit 0),   -- 2324
      .assign "op" (.lit 8),   -- 2325
      .br (.ne (.var "hf") (.lit 0)) 2353,   -- 2326
      .assign "f" (.var "hf"),   -- 2327
      .assign "hf" (.lit 0),   -- 2328
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2329
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2330
      .br (.ne (.var "sn") (.var "ov")) 2335,   -- 2331
      .assign "ov" (.var "sn"),   -- 2332
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2333
      .jmp 2331,   -- 2334
      .br (.ne (.var "ov") (.lit 1)) 2338,   -- 2335
      .jmp 2352,   -- 2336
      .jmp 2338,   -- 2337
      .prim "file_release(f)",   -- 2338
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2339
      .br (.ne (.var "x") (.sym "NULL" 0)) 2351,   -- 2340
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2341
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2342
      .br (.ne (.var "sn") (.var "ov")) 2347,   -- 2343
      .assign "ov" (.var "sn"),   -- 2344
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2345
      .jmp 2343,   -- 2346
      .br (.eq (.var "ov") (.lit 1)) 2350,   -- 2347
      .prim "vnode_release(x)",   -- 2348
      .jmp 2350,   -- 2349
      .jmp 2351,   -- 2350
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2351
      .jmp 2353,   -- 2352
      .assign "h_" (.lit 0),   -- 2353
      .assign "h_" (.lit 0),   -- 2354
      .assign "h_" (.lit 0),   -- 2355
      .br (.eq (.var "cr") (.lit 0)) 2569,   -- 2356
      .assign "op" (.lit 13),   -- 2357
      .assign "ls" (.var "hv"),   -- 2358
      .assign "lk" (.lit 0),   -- 2359
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2375,   -- 2360
      .choose "root" (.lit 4),   -- 2361
      .br (.ne (.var "root") (.lit 0)) 2365,   -- 2362
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2363
      .jmp 2365,   -- 2364
      .br (.ne (.var "root") (.sym "NULL" 0)) 2374,   -- 2365
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2370,   -- 2366
      .assign "start" (.var "ls"),   -- 2367
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2368
      .jmp 2373,   -- 2369
      .choose "start" (.lit 3),   -- 2370
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2371
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2372
      .jmp 2374,   -- 2373
      .jmp 2385,   -- 2374
      .choose "m" (.lit 3),   -- 2375
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2376
      .br (.ne (.var "x") (.sym "NULL" 0)) 2380,   -- 2377
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2378
      .jmp 2380,   -- 2379
      .assign "root" (.var "x"),   -- 2380
      .br (.ne (.var "root") (.sym "NULL" 0)) 2385,   -- 2381
      .assign "start" (.var "root"),   -- 2382
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2383
      .jmp 2385,   -- 2384
      .br (.ne (.var "root") (.sym "NULL" 0)) 2548,   -- 2385
      .assign "cur" (.var "start"),   -- 2386
      .choose "wk" (.lit 2),   -- 2387
      .br (.ne (.var "wk") (.lit 0)) 2401,   -- 2388
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2389
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2390
      .br (.ne (.var "sn") (.var "ov")) 2395,   -- 2391
      .assign "ov" (.var "sn"),   -- 2392
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2393
      .jmp 2391,   -- 2394
      .br (.eq (.var "ov") (.lit 1)) 2398,   -- 2395
      .prim "vnode_release(cur)",   -- 2396
      .jmp 2398,   -- 2397
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2398
      .assign "cur" (.var "root"),   -- 2399
      .jmp 2401,   -- 2400
      .br .tt 2538,   -- 2401
      .choose "wk" (.lit 5),   -- 2402
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2408,   -- 2403
      .assign "w" (.var "cur"),   -- 2404
      .assign "r" (.lit 0),   -- 2405
      .jmp 2538,   -- 2406
      .jmp 2408,   -- 2407
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2421,   -- 2408
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2409
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2410
      .br (.ne (.var "sn") (.var "ov")) 2415,   -- 2411
      .assign "ov" (.var "sn"),   -- 2412
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2413
      .jmp 2411,   -- 2414
      .br (.eq (.var "ov") (.lit 1)) 2418,   -- 2415
      .prim "vnode_release(cur)",   -- 2416
      .jmp 2418,   -- 2417
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2418
      .jmp 2538,   -- 2419
      .jmp 2421,   -- 2420
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2434,   -- 2421
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2422
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2423
      .br (.ne (.var "sn") (.var "ov")) 2428,   -- 2424
      .assign "ov" (.var "sn"),   -- 2425
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2426
      .jmp 2424,   -- 2427
      .br (.eq (.var "ov") (.lit 1)) 2431,   -- 2428
      .prim "vnode_release(cur)",   -- 2429
      .jmp 2431,   -- 2430
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2431
      .jmp 2538,   -- 2432
      .jmp 2434,   -- 2433
      .assign "dir" (.var "cur"),   -- 2434
      .choose "sk" (.lit 4),   -- 2435
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2449,   -- 2436
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2437
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2438
      .br (.ne (.var "sn") (.var "ov")) 2443,   -- 2439
      .assign "ov" (.var "sn"),   -- 2440
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2441
      .jmp 2439,   -- 2442
      .br (.eq (.var "ov") (.lit 1)) 2446,   -- 2443
      .prim "vnode_release(dir)",   -- 2444
      .jmp 2446,   -- 2445
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2446
      .jmp 2516,   -- 2447
      .jmp 2449,   -- 2448
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2454,   -- 2449
      .assign "w" (.var "dir"),   -- 2450
      .assign "r" (.lit 0),   -- 2451
      .jmp 2516,   -- 2452
      .jmp 2454,   -- 2453
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2478,   -- 2454
      .choose "m" (.lit 3),   -- 2455
      .br (.ne (.var "m") (.sym "NULL" 0)) 2477,   -- 2456
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2457
      .br (.ne (.var "x") (.sym "NULL" 0)) 2461,   -- 2458
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2459
      .jmp 2461,   -- 2460
      .assign "c" (.var "x"),   -- 2461
      .br (.ne (.var "c") (.sym "NULL" 0)) 2475,   -- 2462
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2463
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2464
      .br (.ne (.var "sn") (.var "ov")) 2469,   -- 2465
      .assign "ov" (.var "sn"),   -- 2466
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2467
      .jmp 2465,   -- 2468
      .br (.eq (.var "ov") (.lit 1)) 2472,   -- 2469
      .prim "vnode_release(dir)",   -- 2470
      .jmp 2472,   -- 2471
      .assign "dir" (.var "c"),   -- 2472
      .choose "m" (.lit 3),   -- 2473
      .jmp 2476,   -- 2474
      .assign "m" (.sym "NULL" 0),   -- 2475
      .jmp 2456,   -- 2476
      .jmp 2478,   -- 2477
      .choose "w" (.lit 4),   -- 2478
      .br (.ne (.var "w") (.lit 0)) 2483,   -- 2479
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2480
      .assign "r" (.lit 0),   -- 2481
      .jmp 2484,   -- 2482
      .assign "r" (.lit 1),   -- 2483
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2484
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2485
      .br (.ne (.var "sn") (.var "ov")) 2490,   -- 2486
      .assign "ov" (.var "sn"),   -- 2487
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2488
      .jmp 2486,   -- 2489
      .br (.eq (.var "ov") (.lit 1)) 2493,   -- 2490
      .prim "vnode_release(dir)",   -- 2491
      .jmp 2493,   -- 2492
      .br (.ne (.var "r") (.lit 0)) 2496,   -- 2493
      .jmp 2516,   -- 2494
      .jmp 2496,   -- 2495
      .choose "m" (.lit 3),   -- 2496
      .br (.ne (.var "m") (.sym "NULL" 0)) 2516,   -- 2497
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2498
      .br (.ne (.var "x") (.sym "NULL" 0)) 2502,   -- 2499
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2500
      .jmp 2502,   -- 2501
      .assign "c" (.var "x"),   -- 2502
      .br (.ne (.var "c") (.sym "NULL" 0)) 2515,   -- 2503
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2504
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2505
      .br (.ne (.var "sn") (.var "ov")) 2510,   -- 2506
      .assign "ov" (.var "sn"),   -- 2507
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2508
      .jmp 2506,   -- 2509
      .br (.eq (.var "ov") (.lit 1)) 2513,   -- 2510
      .prim "vnode_release(w)",   -- 2511
      .jmp 2513,   -- 2512
      .assign "w" (.var "c"),   -- 2513
      .jmp 2515,   -- 2514
      .jmp 2516,   -- 2515
      .br (.ne (.var "r") (.lit 0)) 2519,   -- 2516
      .jmp 2538,   -- 2517
      .jmp 2519,   -- 2518
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 2536,   -- 2519
      .choose "nd" (.lit 2),   -- 2520
      .br (.ne (.var "nd") (.lit 0)) 2534,   -- 2521
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2522
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2523
      .br (.ne (.var "sn") (.var "ov")) 2528,   -- 2524
      .assign "ov" (.var "sn"),   -- 2525
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2526
      .jmp 2524,   -- 2527
      .br (.eq (.var "ov") (.lit 1)) 2531,   -- 2528
      .prim "vnode_release(w)",   -- 2529
      .jmp 2531,   -- 2530
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2531
      .jmp 2538,   -- 2532
      .jmp 2535,   -- 2533
      .jmp 2538,   -- 2534
      .jmp 2536,   -- 2535
      .assign "cur" (.var "w"),   -- 2536
      .jmp 2401,   -- 2537
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2538
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2539
      .br (.ne (.var "sn") (.var "ov")) 2544,   -- 2540
      .assign "ov" (.var "sn"),   -- 2541
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2542
      .jmp 2540,   -- 2543
      .br (.eq (.var "ov") (.lit 1)) 2547,   -- 2544
      .prim "vnode_release(root)",   -- 2545
      .jmp 2547,   -- 2546
      .jmp 2549,   -- 2547
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2548
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2549
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2563,   -- 2550
      .assign "v" (.var "hv"),   -- 2551
      .assign "hv" (.lit 0),   -- 2552
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2553
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2554
      .br (.ne (.var "sn") (.var "ov")) 2559,   -- 2555
      .assign "ov" (.var "sn"),   -- 2556
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2557
      .jmp 2555,   -- 2558
      .br (.eq (.var "ov") (.lit 1)) 2562,   -- 2559
      .prim "vnode_release(v)",   -- 2560
      .jmp 2562,   -- 2561
      .jmp 2563,   -- 2562
      .br (.eq (.var "r") (.lit 0)) 2566,   -- 2563
      .assign "hv" (.var "w"),   -- 2564
      .jmp 2566,   -- 2565
      .assign "h_" (.lit 0),   -- 2566
      .assign "h_" (.lit 0),   -- 2567
      .jmp 2569,   -- 2568
      .assign "cv" (.var "hv"),   -- 2569
      .br (.ne (.var "cv") (.sym "NULL" 0)) 2590,   -- 2570
      .choose "cr" (.lit 18446744073709551616),   -- 2571
      .assign "op" (.lit 3),   -- 2572
      .br (.ne (.var "hv") (.lit 0)) 2586,   -- 2573
      .assign "v" (.var "hv"),   -- 2574
      .assign "hv" (.lit 0),   -- 2575
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2576
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2577
      .br (.ne (.var "sn") (.var "ov")) 2582,   -- 2578
      .assign "ov" (.var "sn"),   -- 2579
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2580
      .jmp 2578,   -- 2581
      .br (.eq (.var "ov") (.lit 1)) 2585,   -- 2582
      .prim "vnode_release(v)",   -- 2583
      .jmp 2585,   -- 2584
      .jmp 2586,   -- 2585
      .assign "h_" (.lit 0),   -- 2586
      .assign "h_" (.lit 0),   -- 2587
      .assign "h_" (.lit 0),   -- 2588
      .jmp 2590,   -- 2589
      .jmp 3989,   -- 2590
      .br (.eq (.var "kind") (.lit 3)) 2879,   -- 2591
      .choose "fs" (.lit 2),   -- 2592
      .br (.eq (.var "fs") (.sym "NULL" 0)) 2596,   -- 2593
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 2594
      .jmp 2878,   -- 2595
      .assign "op" (.lit 13),   -- 2596
      .assign "ls" (.var "hv"),   -- 2597
      .assign "lk" (.lit 0),   -- 2598
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2614,   -- 2599
      .choose "root" (.lit 4),   -- 2600
      .br (.ne (.var "root") (.lit 0)) 2604,   -- 2601
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2602
      .jmp 2604,   -- 2603
      .br (.ne (.var "root") (.sym "NULL" 0)) 2613,   -- 2604
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2609,   -- 2605
      .assign "start" (.var "ls"),   -- 2606
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2607
      .jmp 2612,   -- 2608
      .choose "start" (.lit 3),   -- 2609
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2610
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2611
      .jmp 2613,   -- 2612
      .jmp 2624,   -- 2613
      .choose "m" (.lit 3),   -- 2614
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2615
      .br (.ne (.var "x") (.sym "NULL" 0)) 2619,   -- 2616
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2617
      .jmp 2619,   -- 2618
      .assign "root" (.var "x"),   -- 2619
      .br (.ne (.var "root") (.sym "NULL" 0)) 2624,   -- 2620
      .assign "start" (.var "root"),   -- 2621
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2622
      .jmp 2624,   -- 2623
      .br (.ne (.var "root") (.sym "NULL" 0)) 2787,   -- 2624
      .assign "cur" (.var "start"),   -- 2625
      .choose "wk" (.lit 2),   -- 2626
      .br (.ne (.var "wk") (.lit 0)) 2640,   -- 2627
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2628
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2629
      .br (.ne (.var "sn") (.var "ov")) 2634,   -- 2630
      .assign "ov" (.var "sn"),   -- 2631
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2632
      .jmp 2630,   -- 2633
      .br (.eq (.var "ov") (.lit 1)) 2637,   -- 2634
      .prim "vnode_release(cur)",   -- 2635
      .jmp 2637,   -- 2636
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2637
      .assign "cur" (.var "root"),   -- 2638
      .jmp 2640,   -- 2639
      .br .tt 2777,   -- 2640
      .choose "wk" (.lit 5),   -- 2641
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2647,   -- 2642
      .assign "w" (.var "cur"),   -- 2643
      .assign "r" (.lit 0),   -- 2644
      .jmp 2777,   -- 2645
      .jmp 2647,   -- 2646
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2660,   -- 2647
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2648
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2649
      .br (.ne (.var "sn") (.var "ov")) 2654,   -- 2650
      .assign "ov" (.var "sn"),   -- 2651
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2652
      .jmp 2650,   -- 2653
      .br (.eq (.var "ov") (.lit 1)) 2657,   -- 2654
      .prim "vnode_release(cur)",   -- 2655
      .jmp 2657,   -- 2656
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2657
      .jmp 2777,   -- 2658
      .jmp 2660,   -- 2659
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2673,   -- 2660
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2661
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2662
      .br (.ne (.var "sn") (.var "ov")) 2667,   -- 2663
      .assign "ov" (.var "sn"),   -- 2664
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2665
      .jmp 2663,   -- 2666
      .br (.eq (.var "ov") (.lit 1)) 2670,   -- 2667
      .prim "vnode_release(cur)",   -- 2668
      .jmp 2670,   -- 2669
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2670
      .jmp 2777,   -- 2671
      .jmp 2673,   -- 2672
      .assign "dir" (.var "cur"),   -- 2673
      .choose "sk" (.lit 4),   -- 2674
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2688,   -- 2675
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2676
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2677
      .br (.ne (.var "sn") (.var "ov")) 2682,   -- 2678
      .assign "ov" (.var "sn"),   -- 2679
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2680
      .jmp 2678,   -- 2681
      .br (.eq (.var "ov") (.lit 1)) 2685,   -- 2682
      .prim "vnode_release(dir)",   -- 2683
      .jmp 2685,   -- 2684
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2685
      .jmp 2755,   -- 2686
      .jmp 2688,   -- 2687
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2693,   -- 2688
      .assign "w" (.var "dir"),   -- 2689
      .assign "r" (.lit 0),   -- 2690
      .jmp 2755,   -- 2691
      .jmp 2693,   -- 2692
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2717,   -- 2693
      .choose "m" (.lit 3),   -- 2694
      .br (.ne (.var "m") (.sym "NULL" 0)) 2716,   -- 2695
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2696
      .br (.ne (.var "x") (.sym "NULL" 0)) 2700,   -- 2697
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2698
      .jmp 2700,   -- 2699
      .assign "c" (.var "x"),   -- 2700
      .br (.ne (.var "c") (.sym "NULL" 0)) 2714,   -- 2701
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2702
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2703
      .br (.ne (.var "sn") (.var "ov")) 2708,   -- 2704
      .assign "ov" (.var "sn"),   -- 2705
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2706
      .jmp 2704,   -- 2707
      .br (.eq (.var "ov") (.lit 1)) 2711,   -- 2708
      .prim "vnode_release(dir)",   -- 2709
      .jmp 2711,   -- 2710
      .assign "dir" (.var "c"),   -- 2711
      .choose "m" (.lit 3),   -- 2712
      .jmp 2715,   -- 2713
      .assign "m" (.sym "NULL" 0),   -- 2714
      .jmp 2695,   -- 2715
      .jmp 2717,   -- 2716
      .choose "w" (.lit 4),   -- 2717
      .br (.ne (.var "w") (.lit 0)) 2722,   -- 2718
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2719
      .assign "r" (.lit 0),   -- 2720
      .jmp 2723,   -- 2721
      .assign "r" (.lit 1),   -- 2722
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2723
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2724
      .br (.ne (.var "sn") (.var "ov")) 2729,   -- 2725
      .assign "ov" (.var "sn"),   -- 2726
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2727
      .jmp 2725,   -- 2728
      .br (.eq (.var "ov") (.lit 1)) 2732,   -- 2729
      .prim "vnode_release(dir)",   -- 2730
      .jmp 2732,   -- 2731
      .br (.ne (.var "r") (.lit 0)) 2735,   -- 2732
      .jmp 2755,   -- 2733
      .jmp 2735,   -- 2734
      .choose "m" (.lit 3),   -- 2735
      .br (.ne (.var "m") (.sym "NULL" 0)) 2755,   -- 2736
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2737
      .br (.ne (.var "x") (.sym "NULL" 0)) 2741,   -- 2738
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2739
      .jmp 2741,   -- 2740
      .assign "c" (.var "x"),   -- 2741
      .br (.ne (.var "c") (.sym "NULL" 0)) 2754,   -- 2742
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2743
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2744
      .br (.ne (.var "sn") (.var "ov")) 2749,   -- 2745
      .assign "ov" (.var "sn"),   -- 2746
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2747
      .jmp 2745,   -- 2748
      .br (.eq (.var "ov") (.lit 1)) 2752,   -- 2749
      .prim "vnode_release(w)",   -- 2750
      .jmp 2752,   -- 2751
      .assign "w" (.var "c"),   -- 2752
      .jmp 2754,   -- 2753
      .jmp 2755,   -- 2754
      .br (.ne (.var "r") (.lit 0)) 2758,   -- 2755
      .jmp 2777,   -- 2756
      .jmp 2758,   -- 2757
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 2775,   -- 2758
      .choose "nd" (.lit 2),   -- 2759
      .br (.ne (.var "nd") (.lit 0)) 2773,   -- 2760
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2761
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2762
      .br (.ne (.var "sn") (.var "ov")) 2767,   -- 2763
      .assign "ov" (.var "sn"),   -- 2764
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2765
      .jmp 2763,   -- 2766
      .br (.eq (.var "ov") (.lit 1)) 2770,   -- 2767
      .prim "vnode_release(w)",   -- 2768
      .jmp 2770,   -- 2769
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2770
      .jmp 2777,   -- 2771
      .jmp 2774,   -- 2772
      .jmp 2777,   -- 2773
      .jmp 2775,   -- 2774
      .assign "cur" (.var "w"),   -- 2775
      .jmp 2640,   -- 2776
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2777
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2778
      .br (.ne (.var "sn") (.var "ov")) 2783,   -- 2779
      .assign "ov" (.var "sn"),   -- 2780
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2781
      .jmp 2779,   -- 2782
      .br (.eq (.var "ov") (.lit 1)) 2786,   -- 2783
      .prim "vnode_release(root)",   -- 2784
      .jmp 2786,   -- 2785
      .jmp 2788,   -- 2786
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2787
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2788
      .assign "t_" (.lit 0),   -- 2789
      .br (.eq (.var "r") (.lit 0)) 2793,   -- 2790
      .assign "hv" (.var "w"),   -- 2791
      .jmp 2793,   -- 2792
      .assign "h_" (.lit 0),   -- 2793
      .assign "h_" (.lit 0),   -- 2794
      .assign "cv" (.var "hv"),   -- 2795
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 2878,   -- 2796
      .choose "cok" (.lit 2),   -- 2797
      .br (.eq (.var "cok") (.lit 0)) 2818,   -- 2798
      .assign "op" (.lit 3),   -- 2799
      .br (.ne (.var "hv") (.lit 0)) 2813,   -- 2800
      .assign "v" (.var "hv"),   -- 2801
      .assign "hv" (.lit 0),   -- 2802
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2803
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2804
      .br (.ne (.var "sn") (.var "ov")) 2809,   -- 2805
      .assign "ov" (.var "sn"),   -- 2806
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2807
      .jmp 2805,   -- 2808
      .br (.eq (.var "ov") (.lit 1)) 2812,   -- 2809
      .prim "vnode_release(v)",   -- 2810
      .jmp 2812,   -- 2811
      .jmp 2813,   -- 2812
      .assign "h_" (.lit 0),   -- 2813
      .assign "h_" (.lit 0),   -- 2814
      .assign "h_" (.lit 0),   -- 2815
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2816
      .jmp 2877,   -- 2817
      .assign "op" (.lit 1),   -- 2818
      .br (.ne (.var "hv") (.lit 0)) 2824,   -- 2819
      .assign "v" (.var "hv"),   -- 2820
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 2821
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 2822
      .jmp 2824,   -- 2823
      .assign "h_" (.lit 0),   -- 2824
      .assign "h_" (.lit 0),   -- 2825
      .assign "h_" (.lit 0),   -- 2826
      .assign "op" (.lit 3),   -- 2827
      .br (.ne (.var "hv") (.lit 0)) 2841,   -- 2828
      .assign "v" (.var "hv"),   -- 2829
      .assign "hv" (.lit 0),   -- 2830
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2831
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2832
      .br (.ne (.var "sn") (.var "ov")) 2837,   -- 2833
      .assign "ov" (.var "sn"),   -- 2834
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2835
      .jmp 2833,   -- 2836
      .br (.eq (.var "ov") (.lit 1)) 2840,   -- 2837
      .prim "vnode_release(v)",   -- 2838
      .jmp 2840,   -- 2839
      .jmp 2841,   -- 2840
      .assign "h_" (.lit 0),   -- 2841
      .assign "h_" (.lit 0),   -- 2842
      .assign "h_" (.lit 0),   -- 2843
      .assign "op" (.lit 2),   -- 2844
      .br (.eq (.var "hv") (.lit 0)) 2856,   -- 2845
      .choose "mv" (.lit 3),   -- 2846
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 2847
      .load "e" (Ref.at "ext" (.var "mv")),   -- 2848
      .br (.ne (.var "e") (.lit 0)) 2855,   -- 2849
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2850
      .br (.eq (.var "ok") (.var "e")) 2854,   -- 2851
      .assign "hv" (.var "mv"),   -- 2852
      .jmp 2854,   -- 2853
      .jmp 2855,   -- 2854
      .jmp 2856,   -- 2855
      .assign "h_" (.lit 0),   -- 2856
      .assign "h_" (.lit 0),   -- 2857
      .assign "h_" (.lit 0),   -- 2858
      .assign "op" (.lit 3),   -- 2859
      .br (.ne (.var "hv") (.lit 0)) 2873,   -- 2860
      .assign "v" (.var "hv"),   -- 2861
      .assign "hv" (.lit 0),   -- 2862
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2863
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2864
      .br (.ne (.var "sn") (.var "ov")) 2869,   -- 2865
      .assign "ov" (.var "sn"),   -- 2866
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2867
      .jmp 2865,   -- 2868
      .br (.eq (.var "ov") (.lit 1)) 2872,   -- 2869
      .prim "vnode_release(v)",   -- 2870
      .jmp 2872,   -- 2871
      .jmp 2873,   -- 2872
      .assign "h_" (.lit 0),   -- 2873
      .assign "h_" (.lit 0),   -- 2874
      .assign "h_" (.lit 0),   -- 2875
      .assign "cr" (.lit 0),   -- 2876
      .jmp 2878,   -- 2877
      .jmp 3989,   -- 2878
      .br (.eq (.var "kind") (.lit 4)) 3930,   -- 2879
      .prim "(void)mode",   -- 2880
      .choose "t" (.lit 2),   -- 2881
      .br (.eq (.var "t") (.sym "NULL" 0)) 2885,   -- 2882
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 2883
      .jmp 3929,   -- 2884
      .choose "ce" (.lit 2),   -- 2885
      .br (.ne (.var "ce") (.lit 0)) 3170,   -- 2886
      .choose "a" (.lit 2),   -- 2887
      .br (.eq (.var "a") (.lit 0)) 2891,   -- 2888
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 2889
      .jmp 3169,   -- 2890
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 3092,   -- 2891
      .assign "op" (.lit 13),   -- 2892
      .assign "ls" (.var "hv"),   -- 2893
      .assign "lk" (.lit 0),   -- 2894
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2910,   -- 2895
      .choose "root" (.lit 4),   -- 2896
      .br (.ne (.var "root") (.lit 0)) 2900,   -- 2897
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2898
      .jmp 2900,   -- 2899
      .br (.ne (.var "root") (.sym "NULL" 0)) 2909,   -- 2900
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2905,   -- 2901
      .assign "start" (.var "ls"),   -- 2902
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2903
      .jmp 2908,   -- 2904
      .choose "start" (.lit 3),   -- 2905
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2906
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2907
      .jmp 2909,   -- 2908
      .jmp 2920,   -- 2909
      .choose "m" (.lit 3),   -- 2910
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2911
      .br (.ne (.var "x") (.sym "NULL" 0)) 2915,   -- 2912
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2913
      .jmp 2915,   -- 2914
      .assign "root" (.var "x"),   -- 2915
      .br (.ne (.var "root") (.sym "NULL" 0)) 2920,   -- 2916
      .assign "start" (.var "root"),   -- 2917
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2918
      .jmp 2920,   -- 2919
      .br (.ne (.var "root") (.sym "NULL" 0)) 3083,   -- 2920
      .assign "cur" (.var "start"),   -- 2921
      .choose "wk" (.lit 2),   -- 2922
      .br (.ne (.var "wk") (.lit 0)) 2936,   -- 2923
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2924
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2925
      .br (.ne (.var "sn") (.var "ov")) 2930,   -- 2926
      .assign "ov" (.var "sn"),   -- 2927
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2928
      .jmp 2926,   -- 2929
      .br (.eq (.var "ov") (.lit 1)) 2933,   -- 2930
      .prim "vnode_release(cur)",   -- 2931
      .jmp 2933,   -- 2932
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2933
      .assign "cur" (.var "root"),   -- 2934
      .jmp 2936,   -- 2935
      .br .tt 3073,   -- 2936
      .choose "wk" (.lit 5),   -- 2937
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2943,   -- 2938
      .assign "w" (.var "cur"),   -- 2939
      .assign "r" (.lit 0),   -- 2940
      .jmp 3073,   -- 2941
      .jmp 2943,   -- 2942
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2956,   -- 2943
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2944
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2945
      .br (.ne (.var "sn") (.var "ov")) 2950,   -- 2946
      .assign "ov" (.var "sn"),   -- 2947
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2948
      .jmp 2946,   -- 2949
      .br (.eq (.var "ov") (.lit 1)) 2953,   -- 2950
      .prim "vnode_release(cur)",   -- 2951
      .jmp 2953,   -- 2952
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2953
      .jmp 3073,   -- 2954
      .jmp 2956,   -- 2955
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2969,   -- 2956
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2957
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2958
      .br (.ne (.var "sn") (.var "ov")) 2963,   -- 2959
      .assign "ov" (.var "sn"),   -- 2960
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2961
      .jmp 2959,   -- 2962
      .br (.eq (.var "ov") (.lit 1)) 2966,   -- 2963
      .prim "vnode_release(cur)",   -- 2964
      .jmp 2966,   -- 2965
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2966
      .jmp 3073,   -- 2967
      .jmp 2969,   -- 2968
      .assign "dir" (.var "cur"),   -- 2969
      .choose "sk" (.lit 4),   -- 2970
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2984,   -- 2971
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2972
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2973
      .br (.ne (.var "sn") (.var "ov")) 2978,   -- 2974
      .assign "ov" (.var "sn"),   -- 2975
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2976
      .jmp 2974,   -- 2977
      .br (.eq (.var "ov") (.lit 1)) 2981,   -- 2978
      .prim "vnode_release(dir)",   -- 2979
      .jmp 2981,   -- 2980
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2981
      .jmp 3051,   -- 2982
      .jmp 2984,   -- 2983
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2989,   -- 2984
      .assign "w" (.var "dir"),   -- 2985
      .assign "r" (.lit 0),   -- 2986
      .jmp 3051,   -- 2987
      .jmp 2989,   -- 2988
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3013,   -- 2989
      .choose "m" (.lit 3),   -- 2990
      .br (.ne (.var "m") (.sym "NULL" 0)) 3012,   -- 2991
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2992
      .br (.ne (.var "x") (.sym "NULL" 0)) 2996,   -- 2993
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2994
      .jmp 2996,   -- 2995
      .assign "c" (.var "x"),   -- 2996
      .br (.ne (.var "c") (.sym "NULL" 0)) 3010,   -- 2997
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2998
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2999
      .br (.ne (.var "sn") (.var "ov")) 3004,   -- 3000
      .assign "ov" (.var "sn"),   -- 3001
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3002
      .jmp 3000,   -- 3003
      .br (.eq (.var "ov") (.lit 1)) 3007,   -- 3004
      .prim "vnode_release(dir)",   -- 3005
      .jmp 3007,   -- 3006
      .assign "dir" (.var "c"),   -- 3007
      .choose "m" (.lit 3),   -- 3008
      .jmp 3011,   -- 3009
      .assign "m" (.sym "NULL" 0),   -- 3010
      .jmp 2991,   -- 3011
      .jmp 3013,   -- 3012
      .choose "w" (.lit 4),   -- 3013
      .br (.ne (.var "w") (.lit 0)) 3018,   -- 3014
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3015
      .assign "r" (.lit 0),   -- 3016
      .jmp 3019,   -- 3017
      .assign "r" (.lit 1),   -- 3018
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3019
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3020
      .br (.ne (.var "sn") (.var "ov")) 3025,   -- 3021
      .assign "ov" (.var "sn"),   -- 3022
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3023
      .jmp 3021,   -- 3024
      .br (.eq (.var "ov") (.lit 1)) 3028,   -- 3025
      .prim "vnode_release(dir)",   -- 3026
      .jmp 3028,   -- 3027
      .br (.ne (.var "r") (.lit 0)) 3031,   -- 3028
      .jmp 3051,   -- 3029
      .jmp 3031,   -- 3030
      .choose "m" (.lit 3),   -- 3031
      .br (.ne (.var "m") (.sym "NULL" 0)) 3051,   -- 3032
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3033
      .br (.ne (.var "x") (.sym "NULL" 0)) 3037,   -- 3034
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3035
      .jmp 3037,   -- 3036
      .assign "c" (.var "x"),   -- 3037
      .br (.ne (.var "c") (.sym "NULL" 0)) 3050,   -- 3038
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3039
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3040
      .br (.ne (.var "sn") (.var "ov")) 3045,   -- 3041
      .assign "ov" (.var "sn"),   -- 3042
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3043
      .jmp 3041,   -- 3044
      .br (.eq (.var "ov") (.lit 1)) 3048,   -- 3045
      .prim "vnode_release(w)",   -- 3046
      .jmp 3048,   -- 3047
      .assign "w" (.var "c"),   -- 3048
      .jmp 3050,   -- 3049
      .jmp 3051,   -- 3050
      .br (.ne (.var "r") (.lit 0)) 3054,   -- 3051
      .jmp 3073,   -- 3052
      .jmp 3054,   -- 3053
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 3071,   -- 3054
      .choose "nd" (.lit 2),   -- 3055
      .br (.ne (.var "nd") (.lit 0)) 3069,   -- 3056
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3057
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3058
      .br (.ne (.var "sn") (.var "ov")) 3063,   -- 3059
      .assign "ov" (.var "sn"),   -- 3060
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3061
      .jmp 3059,   -- 3062
      .br (.eq (.var "ov") (.lit 1)) 3066,   -- 3063
      .prim "vnode_release(w)",   -- 3064
      .jmp 3066,   -- 3065
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3066
      .jmp 3073,   -- 3067
      .jmp 3070,   -- 3068
      .jmp 3073,   -- 3069
      .jmp 3071,   -- 3070
      .assign "cur" (.var "w"),   -- 3071
      .jmp 2936,   -- 3072
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3073
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3074
      .br (.ne (.var "sn") (.var "ov")) 3079,   -- 3075
      .assign "ov" (.var "sn"),   -- 3076
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3077
      .jmp 3075,   -- 3078
      .br (.eq (.var "ov") (.lit 1)) 3082,   -- 3079
      .prim "vnode_release(root)",   -- 3080
      .jmp 3082,   -- 3081
      .jmp 3084,   -- 3082
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3083
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3084
      .assign "t_" (.lit 0),   -- 3085
      .br (.eq (.var "r") (.lit 0)) 3089,   -- 3086
      .assign "hv" (.var "w"),   -- 3087
      .jmp 3089,   -- 3088
      .assign "h_" (.lit 0),   -- 3089
      .assign "h_" (.lit 0),   -- 3090
      .jmp 3169,   -- 3091
      .assign "op" (.lit 7),   -- 3092
      .br (.eq (.var "hf") (.lit 0)) 3104,   -- 3093
      .choose "mf" (.lit 3),   -- 3094
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 3095
      .load "e" (Ref.at "fext" (.var "mf")),   -- 3096
      .br (.ne (.var "e") (.lit 0)) 3103,   -- 3097
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3098
      .br (.eq (.var "ok") (.var "e")) 3102,   -- 3099
      .assign "hf" (.var "mf"),   -- 3100
      .jmp 3102,   -- 3101
      .jmp 3103,   -- 3102
      .jmp 3104,   -- 3103
      .assign "h_" (.lit 0),   -- 3104
      .assign "h_" (.lit 0),   -- 3105
      .assign "h_" (.lit 0),   -- 3106
      .assign "op" (.lit 6),   -- 3107
      .br (.ne (.var "hf") (.lit 0)) 3113,   -- 3108
      .assign "f" (.var "hf"),   -- 3109
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 3110
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 3111
      .jmp 3113,   -- 3112
      .assign "h_" (.lit 0),   -- 3113
      .assign "h_" (.lit 0),   -- 3114
      .assign "h_" (.lit 0),   -- 3115
      .assign "cf" (.var "hf"),   -- 3116
      .br (.eq (.var "cf") (.sym "NULL" 0)) 3120,   -- 3117
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3118
      .jmp 3169,   -- 3119
      .assign "op" (.lit 9),   -- 3120
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 3129,   -- 3121
      .assign "f" (.var "hf"),   -- 3122
      .load "x" (Ref.at "fv" (.var "f")),   -- 3123
      .br (.ne (.var "x") (.sym "NULL" 0)) 3127,   -- 3124
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3125
      .jmp 3127,   -- 3126
      .assign "hv" (.var "x"),   -- 3127
      .jmp 3129,   -- 3128
      .assign "h_" (.lit 0),   -- 3129
      .assign "h_" (.lit 0),   -- 3130
      .assign "h_" (.lit 0),   -- 3131
      .assign "cv" (.var "hv"),   -- 3132
      .br (.eq (.var "cv") (.sym "NULL" 0)) 3136,   -- 3133
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3134
      .jmp 3138,   -- 3135
      .assign "cr" (.lit 0),   -- 3136
      .assign "g_" (.lit 0),   -- 3137
      .assign "op" (.lit 8),   -- 3138
      .br (.ne (.var "hf") (.lit 0)) 3166,   -- 3139
      .assign "f" (.var "hf"),   -- 3140
      .assign "hf" (.lit 0),   -- 3141
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3142
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3143
      .br (.ne (.var "sn") (.var "ov")) 3148,   -- 3144
      .assign "ov" (.var "sn"),   -- 3145
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3146
      .jmp 3144,   -- 3147
      .br (.ne (.var "ov") (.lit 1)) 3151,   -- 3148
      .jmp 3165,   -- 3149
      .jmp 3151,   -- 3150
      .prim "file_release(f)",   -- 3151
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3152
      .br (.ne (.var "x") (.sym "NULL" 0)) 3164,   -- 3153
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3154
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3155
      .br (.ne (.var "sn") (.var "ov")) 3160,   -- 3156
      .assign "ov" (.var "sn"),   -- 3157
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3158
      .jmp 3156,   -- 3159
      .br (.eq (.var "ov") (.lit 1)) 3163,   -- 3160
      .prim "vnode_release(x)",   -- 3161
      .jmp 3163,   -- 3162
      .jmp 3164,   -- 3163
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3164
      .jmp 3166,   -- 3165
      .assign "h_" (.lit 0),   -- 3166
      .assign "h_" (.lit 0),   -- 3167
      .assign "h_" (.lit 0),   -- 3168
      .jmp 3687,   -- 3169
      .choose "b" (.lit 2),   -- 3170
      .br (.ne (.var "b") (.lit 0)) 3372,   -- 3171
      .assign "op" (.lit 13),   -- 3172
      .assign "ls" (.var "hv"),   -- 3173
      .assign "lk" (.lit 0),   -- 3174
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3190,   -- 3175
      .choose "root" (.lit 4),   -- 3176
      .br (.ne (.var "root") (.lit 0)) 3180,   -- 3177
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3178
      .jmp 3180,   -- 3179
      .br (.ne (.var "root") (.sym "NULL" 0)) 3189,   -- 3180
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3185,   -- 3181
      .assign "start" (.var "ls"),   -- 3182
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3183
      .jmp 3188,   -- 3184
      .choose "start" (.lit 3),   -- 3185
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3186
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3187
      .jmp 3189,   -- 3188
      .jmp 3200,   -- 3189
      .choose "m" (.lit 3),   -- 3190
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3191
      .br (.ne (.var "x") (.sym "NULL" 0)) 3195,   -- 3192
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3193
      .jmp 3195,   -- 3194
      .assign "root" (.var "x"),   -- 3195
      .br (.ne (.var "root") (.sym "NULL" 0)) 3200,   -- 3196
      .assign "start" (.var "root"),   -- 3197
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3198
      .jmp 3200,   -- 3199
      .br (.ne (.var "root") (.sym "NULL" 0)) 3363,   -- 3200
      .assign "cur" (.var "start"),   -- 3201
      .choose "wk" (.lit 2),   -- 3202
      .br (.ne (.var "wk") (.lit 0)) 3216,   -- 3203
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3204
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3205
      .br (.ne (.var "sn") (.var "ov")) 3210,   -- 3206
      .assign "ov" (.var "sn"),   -- 3207
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3208
      .jmp 3206,   -- 3209
      .br (.eq (.var "ov") (.lit 1)) 3213,   -- 3210
      .prim "vnode_release(cur)",   -- 3211
      .jmp 3213,   -- 3212
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3213
      .assign "cur" (.var "root"),   -- 3214
      .jmp 3216,   -- 3215
      .br .tt 3353,   -- 3216
      .choose "wk" (.lit 5),   -- 3217
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3223,   -- 3218
      .assign "w" (.var "cur"),   -- 3219
      .assign "r" (.lit 0),   -- 3220
      .jmp 3353,   -- 3221
      .jmp 3223,   -- 3222
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 3236,   -- 3223
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3224
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3225
      .br (.ne (.var "sn") (.var "ov")) 3230,   -- 3226
      .assign "ov" (.var "sn"),   -- 3227
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3228
      .jmp 3226,   -- 3229
      .br (.eq (.var "ov") (.lit 1)) 3233,   -- 3230
      .prim "vnode_release(cur)",   -- 3231
      .jmp 3233,   -- 3232
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3233
      .jmp 3353,   -- 3234
      .jmp 3236,   -- 3235
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3249,   -- 3236
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3237
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3238
      .br (.ne (.var "sn") (.var "ov")) 3243,   -- 3239
      .assign "ov" (.var "sn"),   -- 3240
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3241
      .jmp 3239,   -- 3242
      .br (.eq (.var "ov") (.lit 1)) 3246,   -- 3243
      .prim "vnode_release(cur)",   -- 3244
      .jmp 3246,   -- 3245
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3246
      .jmp 3353,   -- 3247
      .jmp 3249,   -- 3248
      .assign "dir" (.var "cur"),   -- 3249
      .choose "sk" (.lit 4),   -- 3250
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3264,   -- 3251
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3252
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3253
      .br (.ne (.var "sn") (.var "ov")) 3258,   -- 3254
      .assign "ov" (.var "sn"),   -- 3255
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3256
      .jmp 3254,   -- 3257
      .br (.eq (.var "ov") (.lit 1)) 3261,   -- 3258
      .prim "vnode_release(dir)",   -- 3259
      .jmp 3261,   -- 3260
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3261
      .jmp 3331,   -- 3262
      .jmp 3264,   -- 3263
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3269,   -- 3264
      .assign "w" (.var "dir"),   -- 3265
      .assign "r" (.lit 0),   -- 3266
      .jmp 3331,   -- 3267
      .jmp 3269,   -- 3268
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3293,   -- 3269
      .choose "m" (.lit 3),   -- 3270
      .br (.ne (.var "m") (.sym "NULL" 0)) 3292,   -- 3271
      .load "x" (Ref.at "mcov" (.var "m")),   -- 3272
      .br (.ne (.var "x") (.sym "NULL" 0)) 3276,   -- 3273
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3274
      .jmp 3276,   -- 3275
      .assign "c" (.var "x"),   -- 3276
      .br (.ne (.var "c") (.sym "NULL" 0)) 3290,   -- 3277
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3278
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3279
      .br (.ne (.var "sn") (.var "ov")) 3284,   -- 3280
      .assign "ov" (.var "sn"),   -- 3281
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3282
      .jmp 3280,   -- 3283
      .br (.eq (.var "ov") (.lit 1)) 3287,   -- 3284
      .prim "vnode_release(dir)",   -- 3285
      .jmp 3287,   -- 3286
      .assign "dir" (.var "c"),   -- 3287
      .choose "m" (.lit 3),   -- 3288
      .jmp 3291,   -- 3289
      .assign "m" (.sym "NULL" 0),   -- 3290
      .jmp 3271,   -- 3291
      .jmp 3293,   -- 3292
      .choose "w" (.lit 4),   -- 3293
      .br (.ne (.var "w") (.lit 0)) 3298,   -- 3294
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3295
      .assign "r" (.lit 0),   -- 3296
      .jmp 3299,   -- 3297
      .assign "r" (.lit 1),   -- 3298
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3299
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3300
      .br (.ne (.var "sn") (.var "ov")) 3305,   -- 3301
      .assign "ov" (.var "sn"),   -- 3302
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3303
      .jmp 3301,   -- 3304
      .br (.eq (.var "ov") (.lit 1)) 3308,   -- 3305
      .prim "vnode_release(dir)",   -- 3306
      .jmp 3308,   -- 3307
      .br (.ne (.var "r") (.lit 0)) 3311,   -- 3308
      .jmp 3331,   -- 3309
      .jmp 3311,   -- 3310
      .choose "m" (.lit 3),   -- 3311
      .br (.ne (.var "m") (.sym "NULL" 0)) 3331,   -- 3312
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3313
      .br (.ne (.var "x") (.sym "NULL" 0)) 3317,   -- 3314
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3315
      .jmp 3317,   -- 3316
      .assign "c" (.var "x"),   -- 3317
      .br (.ne (.var "c") (.sym "NULL" 0)) 3330,   -- 3318
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3319
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3320
      .br (.ne (.var "sn") (.var "ov")) 3325,   -- 3321
      .assign "ov" (.var "sn"),   -- 3322
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3323
      .jmp 3321,   -- 3324
      .br (.eq (.var "ov") (.lit 1)) 3328,   -- 3325
      .prim "vnode_release(w)",   -- 3326
      .jmp 3328,   -- 3327
      .assign "w" (.var "c"),   -- 3328
      .jmp 3330,   -- 3329
      .jmp 3331,   -- 3330
      .br (.ne (.var "r") (.lit 0)) 3334,   -- 3331
      .jmp 3353,   -- 3332
      .jmp 3334,   -- 3333
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 3351,   -- 3334
      .choose "nd" (.lit 2),   -- 3335
      .br (.ne (.var "nd") (.lit 0)) 3349,   -- 3336
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3337
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3338
      .br (.ne (.var "sn") (.var "ov")) 3343,   -- 3339
      .assign "ov" (.var "sn"),   -- 3340
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3341
      .jmp 3339,   -- 3342
      .br (.eq (.var "ov") (.lit 1)) 3346,   -- 3343
      .prim "vnode_release(w)",   -- 3344
      .jmp 3346,   -- 3345
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3346
      .jmp 3353,   -- 3347
      .jmp 3350,   -- 3348
      .jmp 3353,   -- 3349
      .jmp 3351,   -- 3350
      .assign "cur" (.var "w"),   -- 3351
      .jmp 3216,   -- 3352
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3353
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3354
      .br (.ne (.var "sn") (.var "ov")) 3359,   -- 3355
      .assign "ov" (.var "sn"),   -- 3356
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3357
      .jmp 3355,   -- 3358
      .br (.eq (.var "ov") (.lit 1)) 3362,   -- 3359
      .prim "vnode_release(root)",   -- 3360
      .jmp 3362,   -- 3361
      .jmp 3364,   -- 3362
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3363
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3364
      .assign "t_" (.lit 0),   -- 3365
      .br (.eq (.var "r") (.lit 0)) 3369,   -- 3366
      .assign "hv" (.var "w"),   -- 3367
      .jmp 3369,   -- 3368
      .assign "h_" (.lit 0),   -- 3369
      .assign "h_" (.lit 0),   -- 3370
      .jmp 3687,   -- 3371
      .assign "g_" (.lit 0),   -- 3372
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 3376,   -- 3373
      .assign "cr" (.lit 0),   -- 3374
      .jmp 3474,   -- 3375
      .assign "op" (.lit 7),   -- 3376
      .br (.eq (.var "hf") (.lit 0)) 3388,   -- 3377
      .choose "mf" (.lit 3),   -- 3378
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 3379
      .load "e" (Ref.at "fext" (.var "mf")),   -- 3380
      .br (.ne (.var "e") (.lit 0)) 3387,   -- 3381
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3382
      .br (.eq (.var "ok") (.var "e")) 3386,   -- 3383
      .assign "hf" (.var "mf"),   -- 3384
      .jmp 3386,   -- 3385
      .jmp 3387,   -- 3386
      .jmp 3388,   -- 3387
      .assign "h_" (.lit 0),   -- 3388
      .assign "h_" (.lit 0),   -- 3389
      .assign "h_" (.lit 0),   -- 3390
      .assign "op" (.lit 6),   -- 3391
      .br (.ne (.var "hf") (.lit 0)) 3397,   -- 3392
      .assign "f" (.var "hf"),   -- 3393
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 3394
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 3395
      .jmp 3397,   -- 3396
      .assign "h_" (.lit 0),   -- 3397
      .assign "h_" (.lit 0),   -- 3398
      .assign "h_" (.lit 0),   -- 3399
      .assign "cf" (.var "hf"),   -- 3400
      .br (.eq (.var "cf") (.sym "NULL" 0)) 3404,   -- 3401
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 3402
      .jmp 3474,   -- 3403
      .assign "cr" (.lit 0),   -- 3404
      .assign "op" (.lit 9),   -- 3405
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 3414,   -- 3406
      .assign "f" (.var "hf"),   -- 3407
      .load "x" (Ref.at "fv" (.var "f")),   -- 3408
      .br (.ne (.var "x") (.sym "NULL" 0)) 3412,   -- 3409
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3410
      .jmp 3412,   -- 3411
      .assign "hv" (.var "x"),   -- 3412
      .jmp 3414,   -- 3413
      .assign "h_" (.lit 0),   -- 3414
      .assign "h_" (.lit 0),   -- 3415
      .assign "h_" (.lit 0),   -- 3416
      .assign "cv" (.var "hv"),   -- 3417
      .br (.eq (.var "cv") (.sym "NULL" 0)) 3421,   -- 3418
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3419
      .jmp 3443,   -- 3420
      .choose "d" (.lit 2),   -- 3421
      .br (.eq (.var "d") (.lit 0)) 3442,   -- 3422
      .assign "op" (.lit 3),   -- 3423
      .br (.ne (.var "hv") (.lit 0)) 3437,   -- 3424
      .assign "v" (.var "hv"),   -- 3425
      .assign "hv" (.lit 0),   -- 3426
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3427
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3428
      .br (.ne (.var "sn") (.var "ov")) 3433,   -- 3429
      .assign "ov" (.var "sn"),   -- 3430
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3431
      .jmp 3429,   -- 3432
      .br (.eq (.var "ov") (.lit 1)) 3436,   -- 3433
      .prim "vnode_release(v)",   -- 3434
      .jmp 3436,   -- 3435
      .jmp 3437,   -- 3436
      .assign "h_" (.lit 0),   -- 3437
      .assign "h_" (.lit 0),   -- 3438
      .assign "h_" (.lit 0),   -- 3439
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3440
      .jmp 3443,   -- 3441
      .assign "g_" (.lit 0),   -- 3442
      .assign "op" (.lit 8),   -- 3443
      .br (.ne (.var "hf") (.lit 0)) 3471,   -- 3444
      .assign "f" (.var "hf"),   -- 3445
      .assign "hf" (.lit 0),   -- 3446
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3447
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3448
      .br (.ne (.var "sn") (.var "ov")) 3453,   -- 3449
      .assign "ov" (.var "sn"),   -- 3450
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3451
      .jmp 3449,   -- 3452
      .br (.ne (.var "ov") (.lit 1)) 3456,   -- 3453
      .jmp 3470,   -- 3454
      .jmp 3456,   -- 3455
      .prim "file_release(f)",   -- 3456
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3457
      .br (.ne (.var "x") (.sym "NULL" 0)) 3469,   -- 3458
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3459
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3460
      .br (.ne (.var "sn") (.var "ov")) 3465,   -- 3461
      .assign "ov" (.var "sn"),   -- 3462
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3463
      .jmp 3461,   -- 3464
      .br (.eq (.var "ov") (.lit 1)) 3468,   -- 3465
      .prim "vnode_release(x)",   -- 3466
      .jmp 3468,   -- 3467
      .jmp 3469,   -- 3468
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3469
      .jmp 3471,   -- 3470
      .assign "h_" (.lit 0),   -- 3471
      .assign "h_" (.lit 0),   -- 3472
      .assign "h_" (.lit 0),   -- 3473
      .br (.eq (.var "cr") (.lit 0)) 3687,   -- 3474
      .assign "op" (.lit 13),   -- 3475
      .assign "ls" (.var "hv"),   -- 3476
      .assign "lk" (.lit 0),   -- 3477
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 3493,   -- 3478
      .choose "root" (.lit 4),   -- 3479
      .br (.ne (.var "root") (.lit 0)) 3483,   -- 3480
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3481
      .jmp 3483,   -- 3482
      .br (.ne (.var "root") (.sym "NULL" 0)) 3492,   -- 3483
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3488,   -- 3484
      .assign "start" (.var "ls"),   -- 3485
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3486
      .jmp 3491,   -- 3487
      .choose "start" (.lit 3),   -- 3488
      .assign "start" (.add (.var "start") (.lit 1)),   -- 3489
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3490
      .jmp 3492,   -- 3491
      .jmp 3503,   -- 3492
      .choose "m" (.lit 3),   -- 3493
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3494
      .br (.ne (.var "x") (.sym "NULL" 0)) 3498,   -- 3495
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3496
      .jmp 3498,   -- 3497
      .assign "root" (.var "x"),   -- 3498
      .br (.ne (.var "root") (.sym "NULL" 0)) 3503,   -- 3499
      .assign "start" (.var "root"),   -- 3500
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 3501
      .jmp 3503,   -- 3502
      .br (.ne (.var "root") (.sym "NULL" 0)) 3666,   -- 3503
      .assign "cur" (.var "start"),   -- 3504
      .choose "wk" (.lit 2),   -- 3505
      .br (.ne (.var "wk") (.lit 0)) 3519,   -- 3506
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3507
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3508
      .br (.ne (.var "sn") (.var "ov")) 3513,   -- 3509
      .assign "ov" (.var "sn"),   -- 3510
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3511
      .jmp 3509,   -- 3512
      .br (.eq (.var "ov") (.lit 1)) 3516,   -- 3513
      .prim "vnode_release(cur)",   -- 3514
      .jmp 3516,   -- 3515
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 3516
      .assign "cur" (.var "root"),   -- 3517
      .jmp 3519,   -- 3518
      .br .tt 3656,   -- 3519
      .choose "wk" (.lit 5),   -- 3520
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 3526,   -- 3521
      .assign "w" (.var "cur"),   -- 3522
      .assign "r" (.lit 0),   -- 3523
      .jmp 3656,   -- 3524
      .jmp 3526,   -- 3525
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 3539,   -- 3526
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3527
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3528
      .br (.ne (.var "sn") (.var "ov")) 3533,   -- 3529
      .assign "ov" (.var "sn"),   -- 3530
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3531
      .jmp 3529,   -- 3532
      .br (.eq (.var "ov") (.lit 1)) 3536,   -- 3533
      .prim "vnode_release(cur)",   -- 3534
      .jmp 3536,   -- 3535
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 3536
      .jmp 3656,   -- 3537
      .jmp 3539,   -- 3538
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 3552,   -- 3539
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 3540
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3541
      .br (.ne (.var "sn") (.var "ov")) 3546,   -- 3542
      .assign "ov" (.var "sn"),   -- 3543
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3544
      .jmp 3542,   -- 3545
      .br (.eq (.var "ov") (.lit 1)) 3549,   -- 3546
      .prim "vnode_release(cur)",   -- 3547
      .jmp 3549,   -- 3548
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3549
      .jmp 3656,   -- 3550
      .jmp 3552,   -- 3551
      .assign "dir" (.var "cur"),   -- 3552
      .choose "sk" (.lit 4),   -- 3553
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 3567,   -- 3554
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3555
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3556
      .br (.ne (.var "sn") (.var "ov")) 3561,   -- 3557
      .assign "ov" (.var "sn"),   -- 3558
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3559
      .jmp 3557,   -- 3560
      .br (.eq (.var "ov") (.lit 1)) 3564,   -- 3561
      .prim "vnode_release(dir)",   -- 3562
      .jmp 3564,   -- 3563
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3564
      .jmp 3634,   -- 3565
      .jmp 3567,   -- 3566
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 3572,   -- 3567
      .assign "w" (.var "dir"),   -- 3568
      .assign "r" (.lit 0),   -- 3569
      .jmp 3634,   -- 3570
      .jmp 3572,   -- 3571
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 3596,   -- 3572
      .choose "m" (.lit 3),   -- 3573
      .br (.ne (.var "m") (.sym "NULL" 0)) 3595,   -- 3574
      .load "x" (Ref.at "mcov" (.var "m")),   -- 3575
      .br (.ne (.var "x") (.sym "NULL" 0)) 3579,   -- 3576
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3577
      .jmp 3579,   -- 3578
      .assign "c" (.var "x"),   -- 3579
      .br (.ne (.var "c") (.sym "NULL" 0)) 3593,   -- 3580
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3581
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3582
      .br (.ne (.var "sn") (.var "ov")) 3587,   -- 3583
      .assign "ov" (.var "sn"),   -- 3584
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3585
      .jmp 3583,   -- 3586
      .br (.eq (.var "ov") (.lit 1)) 3590,   -- 3587
      .prim "vnode_release(dir)",   -- 3588
      .jmp 3590,   -- 3589
      .assign "dir" (.var "c"),   -- 3590
      .choose "m" (.lit 3),   -- 3591
      .jmp 3594,   -- 3592
      .assign "m" (.sym "NULL" 0),   -- 3593
      .jmp 3574,   -- 3594
      .jmp 3596,   -- 3595
      .choose "w" (.lit 4),   -- 3596
      .br (.ne (.var "w") (.lit 0)) 3601,   -- 3597
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 3598
      .assign "r" (.lit 0),   -- 3599
      .jmp 3602,   -- 3600
      .assign "r" (.lit 1),   -- 3601
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 3602
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3603
      .br (.ne (.var "sn") (.var "ov")) 3608,   -- 3604
      .assign "ov" (.var "sn"),   -- 3605
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3606
      .jmp 3604,   -- 3607
      .br (.eq (.var "ov") (.lit 1)) 3611,   -- 3608
      .prim "vnode_release(dir)",   -- 3609
      .jmp 3611,   -- 3610
      .br (.ne (.var "r") (.lit 0)) 3614,   -- 3611
      .jmp 3634,   -- 3612
      .jmp 3614,   -- 3613
      .choose "m" (.lit 3),   -- 3614
      .br (.ne (.var "m") (.sym "NULL" 0)) 3634,   -- 3615
      .load "x" (Ref.at "mroot" (.var "m")),   -- 3616
      .br (.ne (.var "x") (.sym "NULL" 0)) 3620,   -- 3617
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 3618
      .jmp 3620,   -- 3619
      .assign "c" (.var "x"),   -- 3620
      .br (.ne (.var "c") (.sym "NULL" 0)) 3633,   -- 3621
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3622
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3623
      .br (.ne (.var "sn") (.var "ov")) 3628,   -- 3624
      .assign "ov" (.var "sn"),   -- 3625
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3626
      .jmp 3624,   -- 3627
      .br (.eq (.var "ov") (.lit 1)) 3631,   -- 3628
      .prim "vnode_release(w)",   -- 3629
      .jmp 3631,   -- 3630
      .assign "w" (.var "c"),   -- 3631
      .jmp 3633,   -- 3632
      .jmp 3634,   -- 3633
      .br (.ne (.var "r") (.lit 0)) 3637,   -- 3634
      .jmp 3656,   -- 3635
      .jmp 3637,   -- 3636
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 3654,   -- 3637
      .choose "nd" (.lit 2),   -- 3638
      .br (.ne (.var "nd") (.lit 0)) 3652,   -- 3639
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 3640
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3641
      .br (.ne (.var "sn") (.var "ov")) 3646,   -- 3642
      .assign "ov" (.var "sn"),   -- 3643
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3644
      .jmp 3642,   -- 3645
      .br (.eq (.var "ov") (.lit 1)) 3649,   -- 3646
      .prim "vnode_release(w)",   -- 3647
      .jmp 3649,   -- 3648
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 3649
      .jmp 3656,   -- 3650
      .jmp 3653,   -- 3651
      .jmp 3656,   -- 3652
      .jmp 3654,   -- 3653
      .assign "cur" (.var "w"),   -- 3654
      .jmp 3519,   -- 3655
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3656
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3657
      .br (.ne (.var "sn") (.var "ov")) 3662,   -- 3658
      .assign "ov" (.var "sn"),   -- 3659
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3660
      .jmp 3658,   -- 3661
      .br (.eq (.var "ov") (.lit 1)) 3665,   -- 3662
      .prim "vnode_release(root)",   -- 3663
      .jmp 3665,   -- 3664
      .jmp 3667,   -- 3665
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3666
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 3667
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3681,   -- 3668
      .assign "v" (.var "hv"),   -- 3669
      .assign "hv" (.lit 0),   -- 3670
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3671
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3672
      .br (.ne (.var "sn") (.var "ov")) 3677,   -- 3673
      .assign "ov" (.var "sn"),   -- 3674
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3675
      .jmp 3673,   -- 3676
      .br (.eq (.var "ov") (.lit 1)) 3680,   -- 3677
      .prim "vnode_release(v)",   -- 3678
      .jmp 3680,   -- 3679
      .jmp 3681,   -- 3680
      .br (.eq (.var "r") (.lit 0)) 3684,   -- 3681
      .assign "hv" (.var "w"),   -- 3682
      .jmp 3684,   -- 3683
      .assign "h_" (.lit 0),   -- 3684
      .assign "h_" (.lit 0),   -- 3685
      .jmp 3687,   -- 3686
      .assign "cv" (.var "hv"),   -- 3687
      .br (.ne (.var "cv") (.sym "NULL" 0)) 3923,   -- 3688
      .choose "cok" (.lit 2),   -- 3689
      .br (.ne (.var "cok") (.lit 0)) 3710,   -- 3690
      .assign "op" (.lit 3),   -- 3691
      .br (.ne (.var "hv") (.lit 0)) 3705,   -- 3692
      .assign "v" (.var "hv"),   -- 3693
      .assign "hv" (.lit 0),   -- 3694
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3695
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3696
      .br (.ne (.var "sn") (.var "ov")) 3701,   -- 3697
      .assign "ov" (.var "sn"),   -- 3698
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3699
      .jmp 3697,   -- 3700
      .br (.eq (.var "ov") (.lit 1)) 3704,   -- 3701
      .prim "vnode_release(v)",   -- 3702
      .jmp 3704,   -- 3703
      .jmp 3705,   -- 3704
      .assign "h_" (.lit 0),   -- 3705
      .assign "h_" (.lit 0),   -- 3706
      .assign "h_" (.lit 0),   -- 3707
      .assign "cr" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 3708
      .jmp 3922,   -- 3709
      .choose "cok" (.lit 2),   -- 3710
      .br (.ne (.var "cok") (.lit 0)) 3731,   -- 3711
      .assign "op" (.lit 3),   -- 3712
      .br (.ne (.var "hv") (.lit 0)) 3726,   -- 3713
      .assign "v" (.var "hv"),   -- 3714
      .assign "hv" (.lit 0),   -- 3715
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3716
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3717
      .br (.ne (.var "sn") (.var "ov")) 3722,   -- 3718
      .assign "ov" (.var "sn"),   -- 3719
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3720
      .jmp 3718,   -- 3721
      .br (.eq (.var "ov") (.lit 1)) 3725,   -- 3722
      .prim "vnode_release(v)",   -- 3723
      .jmp 3725,   -- 3724
      .jmp 3726,   -- 3725
      .assign "h_" (.lit 0),   -- 3726
      .assign "h_" (.lit 0),   -- 3727
      .assign "h_" (.lit 0),   -- 3728
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 3729
      .jmp 3922,   -- 3730
      .choose "cok" (.lit 2),   -- 3731
      .br (.ne (.var "cok") (.lit 0)) 3752,   -- 3732
      .assign "op" (.lit 3),   -- 3733
      .br (.ne (.var "hv") (.lit 0)) 3747,   -- 3734
      .assign "v" (.var "hv"),   -- 3735
      .assign "hv" (.lit 0),   -- 3736
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3737
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3738
      .br (.ne (.var "sn") (.var "ov")) 3743,   -- 3739
      .assign "ov" (.var "sn"),   -- 3740
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3741
      .jmp 3739,   -- 3742
      .br (.eq (.var "ov") (.lit 1)) 3746,   -- 3743
      .prim "vnode_release(v)",   -- 3744
      .jmp 3746,   -- 3745
      .jmp 3747,   -- 3746
      .assign "h_" (.lit 0),   -- 3747
      .assign "h_" (.lit 0),   -- 3748
      .assign "h_" (.lit 0),   -- 3749
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 3750
      .jmp 3922,   -- 3751
      .choose "cok" (.lit 2),   -- 3752
      .br (.ne (.var "cok") (.lit 0)) 3773,   -- 3753
      .assign "op" (.lit 3),   -- 3754
      .br (.ne (.var "hv") (.lit 0)) 3768,   -- 3755
      .assign "v" (.var "hv"),   -- 3756
      .assign "hv" (.lit 0),   -- 3757
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3758
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3759
      .br (.ne (.var "sn") (.var "ov")) 3764,   -- 3760
      .assign "ov" (.var "sn"),   -- 3761
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3762
      .jmp 3760,   -- 3763
      .br (.eq (.var "ov") (.lit 1)) 3767,   -- 3764
      .prim "vnode_release(v)",   -- 3765
      .jmp 3767,   -- 3766
      .jmp 3768,   -- 3767
      .assign "h_" (.lit 0),   -- 3768
      .assign "h_" (.lit 0),   -- 3769
      .assign "h_" (.lit 0),   -- 3770
      .assign "cr" (.sym "ERR(EISDIR)" 18446744073709551595),   -- 3771
      .jmp 3922,   -- 3772
      .assign "cf" (.sym "NULL" 0),   -- 3773
      .assign "op" (.lit 4),   -- 3774
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 3821,   -- 3775
      .assign "v" (.var "hv"),   -- 3776
      .choose "nf" (.lit 4),   -- 3777
      .br (.ne (.var "nf") (.lit 0)) 3785,   -- 3778
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 3779
      .br (.eq (.var "ok") (.lit 0)) 3783,   -- 3780
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 3781
      .jmp 3784,   -- 3782
      .assign "nf" (.lit 0),   -- 3783
      .jmp 3785,   -- 3784
      .br (.eq (.var "nf") (.sym "NULL" 0)) 3788,   -- 3785
      .jmp 3817,   -- 3786
      .jmp 3788,   -- 3787
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 3788
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 3789
      .choose "r" (.lit 2),   -- 3790
      .br (.ne (.var "r") (.lit 0)) 3817,   -- 3791
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 3792
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3793
      .br (.ne (.var "sn") (.var "ov")) 3798,   -- 3794
      .assign "ov" (.var "sn"),   -- 3795
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3796
      .jmp 3794,   -- 3797
      .br (.ne (.var "ov") (.lit 1)) 3801,   -- 3798
      .jmp 3815,   -- 3799
      .jmp 3801,   -- 3800
      .prim "file_release(nf)",   -- 3801
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 3802
      .br (.ne (.var "x") (.sym "NULL" 0)) 3814,   -- 3803
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3804
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3805
      .br (.ne (.var "sn") (.var "ov")) 3810,   -- 3806
      .assign "ov" (.var "sn"),   -- 3807
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3808
      .jmp 3806,   -- 3809
      .br (.eq (.var "ov") (.lit 1)) 3813,   -- 3810
      .prim "vnode_release(x)",   -- 3811
      .jmp 3813,   -- 3812
      .jmp 3814,   -- 3813
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 3814
      .jmp 3817,   -- 3815
      .jmp 3817,   -- 3816
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 3820,   -- 3817
      .assign "hf" (.var "nf"),   -- 3818
      .jmp 3820,   -- 3819
      .jmp 3821,   -- 3820
      .assign "h_" (.lit 0),   -- 3821
      .assign "h_" (.lit 0),   -- 3822
      .assign "h_" (.lit 0),   -- 3823
      .assign "cf" (.var "hf"),   -- 3824
      .assign "cr" (.mul (.sym "ERR(ENFILE)" 18446744073709551593) (.sub (.lit 1) (.var "hf"))),   -- 3825
      .assign "op" (.lit 3),   -- 3826
      .br (.ne (.var "hv") (.lit 0)) 3840,   -- 3827
      .assign "v" (.var "hv"),   -- 3828
      .assign "hv" (.lit 0),   -- 3829
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3830
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3831
      .br (.ne (.var "sn") (.var "ov")) 3836,   -- 3832
      .assign "ov" (.var "sn"),   -- 3833
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3834
      .jmp 3832,   -- 3835
      .br (.eq (.var "ov") (.lit 1)) 3839,   -- 3836
      .prim "vnode_release(v)",   -- 3837
      .jmp 3839,   -- 3838
      .jmp 3840,   -- 3839
      .assign "h_" (.lit 0),   -- 3840
      .assign "h_" (.lit 0),   -- 3841
      .assign "h_" (.lit 0),   -- 3842
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 3922,   -- 3843
      .choose "ci" (.lit 2),   -- 3844
      .br (.eq (.var "ci") (.lit 0)) 3887,   -- 3845
      .assign "op" (.lit 6),   -- 3846
      .br (.ne (.var "hf") (.lit 0)) 3852,   -- 3847
      .assign "f" (.var "hf"),   -- 3848
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 3849
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 3850
      .jmp 3852,   -- 3851
      .assign "h_" (.lit 0),   -- 3852
      .assign "h_" (.lit 0),   -- 3853
      .assign "h_" (.lit 0),   -- 3854
      .assign "op" (.lit 8),   -- 3855
      .br (.ne (.var "hf") (.lit 0)) 3883,   -- 3856
      .assign "f" (.var "hf"),   -- 3857
      .assign "hf" (.lit 0),   -- 3858
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3859
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3860
      .br (.ne (.var "sn") (.var "ov")) 3865,   -- 3861
      .assign "ov" (.var "sn"),   -- 3862
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3863
      .jmp 3861,   -- 3864
      .br (.ne (.var "ov") (.lit 1)) 3868,   -- 3865
      .jmp 3882,   -- 3866
      .jmp 3868,   -- 3867
      .prim "file_release(f)",   -- 3868
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3869
      .br (.ne (.var "x") (.sym "NULL" 0)) 3881,   -- 3870
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3871
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3872
      .br (.ne (.var "sn") (.var "ov")) 3877,   -- 3873
      .assign "ov" (.var "sn"),   -- 3874
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3875
      .jmp 3873,   -- 3876
      .br (.eq (.var "ov") (.lit 1)) 3880,   -- 3877
      .prim "vnode_release(x)",   -- 3878
      .jmp 3880,   -- 3879
      .jmp 3881,   -- 3880
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3881
      .jmp 3883,   -- 3882
      .assign "h_" (.lit 0),   -- 3883
      .assign "h_" (.lit 0),   -- 3884
      .assign "h_" (.lit 0),   -- 3885
      .jmp 3887,   -- 3886
      .assign "cr" (.mul (.var "ci") (.sym "ERR(EMFILE)" 18446744073709551592)),   -- 3887
      .br (.lt (.sym "ERR_FIRST - 1" 18446744073709547520) (.var "cr")) 3921,   -- 3888
      .assign "op" (.lit 8),   -- 3889
      .br (.ne (.var "hf") (.lit 0)) 3917,   -- 3890
      .assign "f" (.var "hf"),   -- 3891
      .assign "hf" (.lit 0),   -- 3892
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 3893
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3894
      .br (.ne (.var "sn") (.var "ov")) 3899,   -- 3895
      .assign "ov" (.var "sn"),   -- 3896
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3897
      .jmp 3895,   -- 3898
      .br (.ne (.var "ov") (.lit 1)) 3902,   -- 3899
      .jmp 3916,   -- 3900
      .jmp 3902,   -- 3901
      .prim "file_release(f)",   -- 3902
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 3903
      .br (.ne (.var "x") (.sym "NULL" 0)) 3915,   -- 3904
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 3905
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3906
      .br (.ne (.var "sn") (.var "ov")) 3911,   -- 3907
      .assign "ov" (.var "sn"),   -- 3908
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3909
      .jmp 3907,   -- 3910
      .br (.eq (.var "ov") (.lit 1)) 3914,   -- 3911
      .prim "vnode_release(x)",   -- 3912
      .jmp 3914,   -- 3913
      .jmp 3915,   -- 3914
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 3915
      .jmp 3917,   -- 3916
      .assign "h_" (.lit 0),   -- 3917
      .assign "h_" (.lit 0),   -- 3918
      .assign "h_" (.lit 0),   -- 3919
      .jmp 3921,   -- 3920
      .jmp 3922,   -- 3921
      .jmp 3929,   -- 3922
      .br (.eq (.var "cr") (.sym "ERR(ENOENT)" 18446744073709551614)) 3929,   -- 3923
      .choose "cok" (.lit 2),   -- 3924
      .br (.ne (.var "cok") (.lit 0)) 3928,   -- 3925
      .assign "cr" (.sym "ERR(EROFS)" 18446744073709551586),   -- 3926
      .jmp 3928,   -- 3927
      .jmp 3929,   -- 3928
      .jmp 3989,   -- 3929
      .store (Ref.scalar "len") (.lit 0),   -- 3930
      .choose "fs" (.lit 2),   -- 3931
      .br (.eq (.var "fs") (.sym "NULL" 0)) 3935,   -- 3932
      .assign "cr" (.sym "ERR(EPERM)" 18446744073709551615),   -- 3933
      .jmp 3989,   -- 3934
      .assign "lim" (.sym "SCRATCH_LEN" 512),   -- 3935
      .br (.lt (.var "lim") (.var "n")) 3939,   -- 3936
      .assign "k" (.var "lim"),   -- 3937
      .jmp 3940,   -- 3938
      .assign "k" (.var "n"),   -- 3939
      .assign "n" (.var "k"),   -- 3940
      .assign "op" (.lit 2),   -- 3941
      .br (.eq (.var "hv") (.lit 0)) 3953,   -- 3942
      .choose "mv" (.lit 3),   -- 3943
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 3944
      .load "e" (Ref.at "ext" (.var "mv")),   -- 3945
      .br (.ne (.var "e") (.lit 0)) 3952,   -- 3946
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 3947
      .br (.eq (.var "ok") (.var "e")) 3951,   -- 3948
      .assign "hv" (.var "mv"),   -- 3949
      .jmp 3951,   -- 3950
      .jmp 3952,   -- 3951
      .jmp 3953,   -- 3952
      .assign "h_" (.lit 0),   -- 3953
      .assign "h_" (.lit 0),   -- 3954
      .assign "h_" (.lit 0),   -- 3955
      .assign "op" (.lit 1),   -- 3956
      .br (.ne (.var "hv") (.lit 0)) 3962,   -- 3957
      .assign "v" (.var "hv"),   -- 3958
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 3959
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 3960
      .jmp 3962,   -- 3961
      .assign "h_" (.lit 0),   -- 3962
      .assign "h_" (.lit 0),   -- 3963
      .assign "h_" (.lit 0),   -- 3964
      .assign "cwd" (.var "hv"),   -- 3965
      .choose "cp" (.lit 18446744073709551616),   -- 3966
      .assign "cr" (.var "cp"),   -- 3967
      .assign "op" (.lit 3),   -- 3968
      .br (.ne (.var "hv") (.lit 0)) 3982,   -- 3969
      .assign "v" (.var "hv"),   -- 3970
      .assign "hv" (.lit 0),   -- 3971
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3972
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3973
      .br (.ne (.var "sn") (.var "ov")) 3978,   -- 3974
      .assign "ov" (.var "sn"),   -- 3975
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3976
      .jmp 3974,   -- 3977
      .br (.eq (.var "ov") (.lit 1)) 3981,   -- 3978
      .prim "vnode_release(v)",   -- 3979
      .jmp 3981,   -- 3980
      .jmp 3982,   -- 3981
      .assign "h_" (.lit 0),   -- 3982
      .assign "h_" (.lit 0),   -- 3983
      .assign "h_" (.lit 0),   -- 3984
      .br (.lt (.var "cr") (.sym "ERR_FIRST" 18446744073709547521)) 3989,   -- 3985
      .store (Ref.scalar "len") (.var "cr"),   -- 3986
      .assign "cr" (.lit 0),   -- 3987
      .jmp 3989,   -- 3988
      .jmp 3990,   -- 3989
      .choose "again" (.lit 2),   -- 3990
      .jmp 2,   -- 3991
      .choose "op" (.lit 14),   -- 3992
      .br (.eq (.var "op") (.lit 0)) 4003,   -- 3993
      .br (.eq (.var "hv") (.lit 0)) 4002,   -- 3994
      .choose "mv" (.lit 3),   -- 3995
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 3996
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 3997
      .br (.eq (.var "ok") (.lit 0)) 4001,   -- 3998
      .assign "hv" (.var "mv"),   -- 3999
      .jmp 4001,   -- 4000
      .jmp 4002,   -- 4001
      .jmp 4430,   -- 4002
      .br (.eq (.var "op") (.lit 1)) 4010,   -- 4003
      .br (.ne (.var "hv") (.lit 0)) 4009,   -- 4004
      .assign "v" (.var "hv"),   -- 4005
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 4006
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 4007
      .jmp 4009,   -- 4008
      .jmp 4430,   -- 4009
      .br (.eq (.var "op") (.lit 2)) 4023,   -- 4010
      .br (.eq (.var "hv") (.lit 0)) 4022,   -- 4011
      .choose "mv" (.lit 3),   -- 4012
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 4013
      .load "e" (Ref.at "ext" (.var "mv")),   -- 4014
      .br (.ne (.var "e") (.lit 0)) 4021,   -- 4015
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 4016
      .br (.eq (.var "ok") (.var "e")) 4020,   -- 4017
      .assign "hv" (.var "mv"),   -- 4018
      .jmp 4020,   -- 4019
      .jmp 4021,   -- 4020
      .jmp 4022,   -- 4021
      .jmp 4430,   -- 4022
      .br (.eq (.var "op") (.lit 3)) 4038,   -- 4023
      .br (.ne (.var "hv") (.lit 0)) 4037,   -- 4024
      .assign "v" (.var "hv"),   -- 4025
      .assign "hv" (.lit 0),   -- 4026
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4027
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4028
      .br (.ne (.var "sn") (.var "ov")) 4033,   -- 4029
      .assign "ov" (.var "sn"),   -- 4030
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4031
      .jmp 4029,   -- 4032
      .br (.eq (.var "ov") (.lit 1)) 4036,   -- 4033
      .prim "vnode_release(v)",   -- 4034
      .jmp 4036,   -- 4035
      .jmp 4037,   -- 4036
      .jmp 4430,   -- 4037
      .br (.eq (.var "op") (.lit 4)) 4086,   -- 4038
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 4085,   -- 4039
      .assign "v" (.var "hv"),   -- 4040
      .choose "nf" (.lit 4),   -- 4041
      .br (.ne (.var "nf") (.lit 0)) 4049,   -- 4042
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 4043
      .br (.eq (.var "ok") (.lit 0)) 4047,   -- 4044
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 4045
      .jmp 4048,   -- 4046
      .assign "nf" (.lit 0),   -- 4047
      .jmp 4049,   -- 4048
      .br (.eq (.var "nf") (.sym "NULL" 0)) 4052,   -- 4049
      .jmp 4081,   -- 4050
      .jmp 4052,   -- 4051
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 4052
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 4053
      .choose "r" (.lit 2),   -- 4054
      .br (.ne (.var "r") (.lit 0)) 4081,   -- 4055
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 4056
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4057
      .br (.ne (.var "sn") (.var "ov")) 4062,   -- 4058
      .assign "ov" (.var "sn"),   -- 4059
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4060
      .jmp 4058,   -- 4061
      .br (.ne (.var "ov") (.lit 1)) 4065,   -- 4062
      .jmp 4079,   -- 4063
      .jmp 4065,   -- 4064
      .prim "file_release(nf)",   -- 4065
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 4066
      .br (.ne (.var "x") (.sym "NULL" 0)) 4078,   -- 4067
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 4068
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4069
      .br (.ne (.var "sn") (.var "ov")) 4074,   -- 4070
      .assign "ov" (.var "sn"),   -- 4071
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4072
      .jmp 4070,   -- 4073
      .br (.eq (.var "ov") (.lit 1)) 4077,   -- 4074
      .prim "vnode_release(x)",   -- 4075
      .jmp 4077,   -- 4076
      .jmp 4078,   -- 4077
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 4078
      .jmp 4081,   -- 4079
      .jmp 4081,   -- 4080
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 4084,   -- 4081
      .assign "hf" (.var "nf"),   -- 4082
      .jmp 4084,   -- 4083
      .jmp 4085,   -- 4084
      .jmp 4430,   -- 4085
      .br (.eq (.var "op") (.lit 5)) 4099,   -- 4086
      .br (.eq (.var "hf") (.lit 0)) 4098,   -- 4087
      .choose "nf" (.lit 4),   -- 4088
      .br (.ne (.var "nf") (.lit 0)) 4096,   -- 4089
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 4090
      .br (.eq (.var "ok") (.lit 0)) 4094,   -- 4091
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 4092
      .jmp 4095,   -- 4093
      .assign "nf" (.lit 0),   -- 4094
      .jmp 4096,   -- 4095
      .assign "hf" (.var "nf"),   -- 4096
      .jmp 4098,   -- 4097
      .jmp 4430,   -- 4098
      .br (.eq (.var "op") (.lit 6)) 4106,   -- 4099
      .br (.ne (.var "hf") (.lit 0)) 4105,   -- 4100
      .assign "f" (.var "hf"),   -- 4101
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 4102
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 4103
      .jmp 4105,   -- 4104
      .jmp 4430,   -- 4105
      .br (.eq (.var "op") (.lit 7)) 4119,   -- 4106
      .br (.eq (.var "hf") (.lit 0)) 4118,   -- 4107
      .choose "mf" (.lit 3),   -- 4108
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 4109
      .load "e" (Ref.at "fext" (.var "mf")),   -- 4110
      .br (.ne (.var "e") (.lit 0)) 4117,   -- 4111
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 4112
      .br (.eq (.var "ok") (.var "e")) 4116,   -- 4113
      .assign "hf" (.var "mf"),   -- 4114
      .jmp 4116,   -- 4115
      .jmp 4117,   -- 4116
      .jmp 4118,   -- 4117
      .jmp 4430,   -- 4118
      .br (.eq (.var "op") (.lit 8)) 4148,   -- 4119
      .br (.ne (.var "hf") (.lit 0)) 4147,   -- 4120
      .assign "f" (.var "hf"),   -- 4121
      .assign "hf" (.lit 0),   -- 4122
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 4123
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4124
      .br (.ne (.var "sn") (.var "ov")) 4129,   -- 4125
      .assign "ov" (.var "sn"),   -- 4126
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4127
      .jmp 4125,   -- 4128
      .br (.ne (.var "ov") (.lit 1)) 4132,   -- 4129
      .jmp 4146,   -- 4130
      .jmp 4132,   -- 4131
      .prim "file_release(f)",   -- 4132
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 4133
      .br (.ne (.var "x") (.sym "NULL" 0)) 4145,   -- 4134
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 4135
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4136
      .br (.ne (.var "sn") (.var "ov")) 4141,   -- 4137
      .assign "ov" (.var "sn"),   -- 4138
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4139
      .jmp 4137,   -- 4140
      .br (.eq (.var "ov") (.lit 1)) 4144,   -- 4141
      .prim "vnode_release(x)",   -- 4142
      .jmp 4144,   -- 4143
      .jmp 4145,   -- 4144
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 4145
      .jmp 4147,   -- 4146
      .jmp 4430,   -- 4147
      .br (.eq (.var "op") (.lit 9)) 4158,   -- 4148
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 4157,   -- 4149
      .assign "f" (.var "hf"),   -- 4150
      .load "x" (Ref.at "fv" (.var "f")),   -- 4151
      .br (.ne (.var "x") (.sym "NULL" 0)) 4155,   -- 4152
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4153
      .jmp 4155,   -- 4154
      .assign "hv" (.var "x"),   -- 4155
      .jmp 4157,   -- 4156
      .jmp 4430,   -- 4157
      .br (.eq (.var "op") (.lit 10)) 4203,   -- 4158
      .assign "at" (.var "hv"),   -- 4159
      .choose "nm" (.lit 3),   -- 4160
      .br (.ne (.var "nm") (.lit 0)) 4167,   -- 4161
      .cas "ok" (Ref.at "mlive" (.var "nm")) (.lit 0) (.lit 1),   -- 4162
      .br (.ne (.var "ok") (.lit 0)) 4166,   -- 4163
      .assign "nm" (.lit 0),   -- 4164
      .jmp 4166,   -- 4165
      .jmp 4167,   -- 4166
      .br (.eq (.var "nm") (.sym "NULL" 0)) 4170,   -- 4167
      .jmp 4202,   -- 4168
      .jmp 4170,   -- 4169
      .br (.ne (.var "at") (.sym "NULL" 0)) 4173,   -- 4170
      .fetchAdd "_" (Ref.at "vcnt" (.var "at")) (.lit 1),   -- 4171
      .jmp 4173,   -- 4172
      .choose "root" (.lit 4),   -- 4173
      .br (.ne (.var "root") (.lit 0)) 4180,   -- 4174
      .cas "ok" (Ref.at "vcnt" (.var "root")) (.lit 0) (.lit 1),   -- 4175
      .br (.ne (.var "ok") (.lit 0)) 4179,   -- 4176
      .assign "root" (.lit 0),   -- 4177
      .jmp 4179,   -- 4178
      .jmp 4180,   -- 4179
      .br (.eq (.var "root") (.lit 0)) 4183,   -- 4180
      .assign "r" (.lit 1),   -- 4181
      .jmp 4184,   -- 4182
      .assign "r" (.lit 0),   -- 4183
      .br (.ne (.var "r") (.lit 0)) 4200,   -- 4184
      .br (.ne (.var "at") (.sym "NULL" 0)) 4196,   -- 4185
      .load "ov" (Ref.at "vcnt" (.var "at")),   -- 4186
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4187
      .br (.ne (.var "sn") (.var "ov")) 4192,   -- 4188
      .assign "ov" (.var "sn"),   -- 4189
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4190
      .jmp 4188,   -- 4191
      .br (.eq (.var "ov") (.lit 1)) 4195,   -- 4192
      .prim "vnode_release(at)",   -- 4193
      .jmp 4195,   -- 4194
      .jmp 4196,   -- 4195
      .xchg "_" (Ref.at "mlive" (.var "nm")) (.lit 0),   -- 4196
      .assign "nm" (.sym "NULL" 0),   -- 4197
      .jmp 4202,   -- 4198
      .jmp 4200,   -- 4199
      .xchg "_" (Ref.at "mcov" (.var "nm")) (.var "at"),   -- 4200
      .xchg "_" (Ref.at "mroot" (.var "nm")) (.var "root"),   -- 4201
      .jmp 4430,   -- 4202
      .br (.eq (.var "op") (.lit 11)) 4213,   -- 4203
      .br (.eq (.var "hv") (.lit 0)) 4212,   -- 4204
      .choose "m" (.lit 3),   -- 4205
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4206
      .br (.ne (.var "x") (.sym "NULL" 0)) 4210,   -- 4207
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4208
      .jmp 4210,   -- 4209
      .assign "hv" (.var "x"),   -- 4210
      .jmp 4212,   -- 4211
      .jmp 4430,   -- 4212
      .br (.eq (.var "op") (.lit 12)) 4223,   -- 4213
      .br (.eq (.var "hv") (.lit 0)) 4222,   -- 4214
      .choose "m" (.lit 3),   -- 4215
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4216
      .br (.ne (.var "x") (.sym "NULL" 0)) 4220,   -- 4217
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4218
      .jmp 4220,   -- 4219
      .assign "hv" (.var "x"),   -- 4220
      .jmp 4222,   -- 4221
      .jmp 4430,   -- 4222
      .assign "ls" (.var "hv"),   -- 4223
      .choose "lk" (.lit 2),   -- 4224
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 4240,   -- 4225
      .choose "root" (.lit 4),   -- 4226
      .br (.ne (.var "root") (.lit 0)) 4230,   -- 4227
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4228
      .jmp 4230,   -- 4229
      .br (.ne (.var "root") (.sym "NULL" 0)) 4239,   -- 4230
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4235,   -- 4231
      .assign "start" (.var "ls"),   -- 4232
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4233
      .jmp 4238,   -- 4234
      .choose "start" (.lit 3),   -- 4235
      .assign "start" (.add (.var "start") (.lit 1)),   -- 4236
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4237
      .jmp 4239,   -- 4238
      .jmp 4250,   -- 4239
      .choose "m" (.lit 3),   -- 4240
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4241
      .br (.ne (.var "x") (.sym "NULL" 0)) 4245,   -- 4242
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4243
      .jmp 4245,   -- 4244
      .assign "root" (.var "x"),   -- 4245
      .br (.ne (.var "root") (.sym "NULL" 0)) 4250,   -- 4246
      .assign "start" (.var "root"),   -- 4247
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 4248
      .jmp 4250,   -- 4249
      .br (.ne (.var "root") (.sym "NULL" 0)) 4413,   -- 4250
      .assign "cur" (.var "start"),   -- 4251
      .choose "wk" (.lit 2),   -- 4252
      .br (.ne (.var "wk") (.lit 0)) 4266,   -- 4253
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4254
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4255
      .br (.ne (.var "sn") (.var "ov")) 4260,   -- 4256
      .assign "ov" (.var "sn"),   -- 4257
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4258
      .jmp 4256,   -- 4259
      .br (.eq (.var "ov") (.lit 1)) 4263,   -- 4260
      .prim "vnode_release(cur)",   -- 4261
      .jmp 4263,   -- 4262
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 4263
      .assign "cur" (.var "root"),   -- 4264
      .jmp 4266,   -- 4265
      .br .tt 4403,   -- 4266
      .choose "wk" (.lit 5),   -- 4267
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 4273,   -- 4268
      .assign "w" (.var "cur"),   -- 4269
      .assign "r" (.lit 0),   -- 4270
      .jmp 4403,   -- 4271
      .jmp 4273,   -- 4272
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 4286,   -- 4273
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4274
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4275
      .br (.ne (.var "sn") (.var "ov")) 4280,   -- 4276
      .assign "ov" (.var "sn"),   -- 4277
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4278
      .jmp 4276,   -- 4279
      .br (.eq (.var "ov") (.lit 1)) 4283,   -- 4280
      .prim "vnode_release(cur)",   -- 4281
      .jmp 4283,   -- 4282
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 4283
      .jmp 4403,   -- 4284
      .jmp 4286,   -- 4285
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 4299,   -- 4286
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 4287
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4288
      .br (.ne (.var "sn") (.var "ov")) 4293,   -- 4289
      .assign "ov" (.var "sn"),   -- 4290
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4291
      .jmp 4289,   -- 4292
      .br (.eq (.var "ov") (.lit 1)) 4296,   -- 4293
      .prim "vnode_release(cur)",   -- 4294
      .jmp 4296,   -- 4295
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4296
      .jmp 4403,   -- 4297
      .jmp 4299,   -- 4298
      .assign "dir" (.var "cur"),   -- 4299
      .choose "sk" (.lit 4),   -- 4300
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 4314,   -- 4301
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4302
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4303
      .br (.ne (.var "sn") (.var "ov")) 4308,   -- 4304
      .assign "ov" (.var "sn"),   -- 4305
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4306
      .jmp 4304,   -- 4307
      .br (.eq (.var "ov") (.lit 1)) 4311,   -- 4308
      .prim "vnode_release(dir)",   -- 4309
      .jmp 4311,   -- 4310
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4311
      .jmp 4381,   -- 4312
      .jmp 4314,   -- 4313
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 4319,   -- 4314
      .assign "w" (.var "dir"),   -- 4315
      .assign "r" (.lit 0),   -- 4316
      .jmp 4381,   -- 4317
      .jmp 4319,   -- 4318
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 4343,   -- 4319
      .choose "m" (.lit 3),   -- 4320
      .br (.ne (.var "m") (.sym "NULL" 0)) 4342,   -- 4321
      .load "x" (Ref.at "mcov" (.var "m")),   -- 4322
      .br (.ne (.var "x") (.sym "NULL" 0)) 4326,   -- 4323
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4324
      .jmp 4326,   -- 4325
      .assign "c" (.var "x"),   -- 4326
      .br (.ne (.var "c") (.sym "NULL" 0)) 4340,   -- 4327
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4328
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4329
      .br (.ne (.var "sn") (.var "ov")) 4334,   -- 4330
      .assign "ov" (.var "sn"),   -- 4331
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4332
      .jmp 4330,   -- 4333
      .br (.eq (.var "ov") (.lit 1)) 4337,   -- 4334
      .prim "vnode_release(dir)",   -- 4335
      .jmp 4337,   -- 4336
      .assign "dir" (.var "c"),   -- 4337
      .choose "m" (.lit 3),   -- 4338
      .jmp 4341,   -- 4339
      .assign "m" (.sym "NULL" 0),   -- 4340
      .jmp 4321,   -- 4341
      .jmp 4343,   -- 4342
      .choose "w" (.lit 4),   -- 4343
      .br (.ne (.var "w") (.lit 0)) 4348,   -- 4344
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 4345
      .assign "r" (.lit 0),   -- 4346
      .jmp 4349,   -- 4347
      .assign "r" (.lit 1),   -- 4348
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 4349
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4350
      .br (.ne (.var "sn") (.var "ov")) 4355,   -- 4351
      .assign "ov" (.var "sn"),   -- 4352
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4353
      .jmp 4351,   -- 4354
      .br (.eq (.var "ov") (.lit 1)) 4358,   -- 4355
      .prim "vnode_release(dir)",   -- 4356
      .jmp 4358,   -- 4357
      .br (.ne (.var "r") (.lit 0)) 4361,   -- 4358
      .jmp 4381,   -- 4359
      .jmp 4361,   -- 4360
      .choose "m" (.lit 3),   -- 4361
      .br (.ne (.var "m") (.sym "NULL" 0)) 4381,   -- 4362
      .load "x" (Ref.at "mroot" (.var "m")),   -- 4363
      .br (.ne (.var "x") (.sym "NULL" 0)) 4367,   -- 4364
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 4365
      .jmp 4367,   -- 4366
      .assign "c" (.var "x"),   -- 4367
      .br (.ne (.var "c") (.sym "NULL" 0)) 4380,   -- 4368
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4369
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4370
      .br (.ne (.var "sn") (.var "ov")) 4375,   -- 4371
      .assign "ov" (.var "sn"),   -- 4372
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4373
      .jmp 4371,   -- 4374
      .br (.eq (.var "ov") (.lit 1)) 4378,   -- 4375
      .prim "vnode_release(w)",   -- 4376
      .jmp 4378,   -- 4377
      .assign "w" (.var "c"),   -- 4378
      .jmp 4380,   -- 4379
      .jmp 4381,   -- 4380
      .br (.ne (.var "r") (.lit 0)) 4384,   -- 4381
      .jmp 4403,   -- 4382
      .jmp 4384,   -- 4383
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 4401,   -- 4384
      .choose "nd" (.lit 2),   -- 4385
      .br (.ne (.var "nd") (.lit 0)) 4399,   -- 4386
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 4387
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4388
      .br (.ne (.var "sn") (.var "ov")) 4393,   -- 4389
      .assign "ov" (.var "sn"),   -- 4390
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4391
      .jmp 4389,   -- 4392
      .br (.eq (.var "ov") (.lit 1)) 4396,   -- 4393
      .prim "vnode_release(w)",   -- 4394
      .jmp 4396,   -- 4395
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 4396
      .jmp 4403,   -- 4397
      .jmp 4400,   -- 4398
      .jmp 4403,   -- 4399
      .jmp 4401,   -- 4400
      .assign "cur" (.var "w"),   -- 4401
      .jmp 4266,   -- 4402
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 4403
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4404
      .br (.ne (.var "sn") (.var "ov")) 4409,   -- 4405
      .assign "ov" (.var "sn"),   -- 4406
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4407
      .jmp 4405,   -- 4408
      .br (.eq (.var "ov") (.lit 1)) 4412,   -- 4409
      .prim "vnode_release(root)",   -- 4410
      .jmp 4412,   -- 4411
      .jmp 4414,   -- 4412
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 4413
      .br (.ne (.var "ls") (.sym "NULL" 0)) 4427,   -- 4414
      .assign "v" (.var "hv"),   -- 4415
      .assign "hv" (.lit 0),   -- 4416
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 4417
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4418
      .br (.ne (.var "sn") (.var "ov")) 4423,   -- 4419
      .assign "ov" (.var "sn"),   -- 4420
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 4421
      .jmp 4419,   -- 4422
      .br (.eq (.var "ov") (.lit 1)) 4426,   -- 4423
      .prim "vnode_release(v)",   -- 4424
      .jmp 4426,   -- 4425
      .jmp 4427,   -- 4426
      .br (.eq (.var "r") (.lit 0)) 4430,   -- 4427
      .assign "hv" (.var "w"),   -- 4428
      .jmp 4430,   -- 4429
      .jmp 0   -- 4430
    ]
-- END prog

def progN : Nat := 4431

set_option maxRecDepth 400000 in
theorem prog_eq : prog = progL := by decide +kernel

theorem progL_length : progL.length = progN := by decide +kernel

/-- Where vnode.lean's program stands while the joined one is at each
of its instructions. -/
-- BEGIN phi
def phiT : List Nat :=
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 232, 233, 234, 235, 236, 237, 238,
   239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256,
   257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274,
   275, 276, 277, 278, 279, 280, 282, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292,
   293, 295, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310,
   311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328,
   329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346,
   347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364,
   365, 366, 367, 368, 370, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382,
   383, 384, 385, 386, 387, 388, 389, 390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400,
   401, 402, 403, 404, 405, 406, 410, 408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418,
   419, 420, 421, 422, 423, 423, 436, 437, 438, 439, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122,
   123, 124, 125, 126, 127, 439, 0, 1, 109, 110, 111, 112, 113, 114, 439, 0, 1, 1, 1, 1, 1, 158,
   159, 160, 161, 162, 163, 164, 165, 166, 439, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133,
   134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151,
   152, 153, 154, 155, 156, 439, 0, 1, 1, 1, 1, 232, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258,
   259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276,
   277, 278, 279, 280, 282, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 295,
   295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310, 311, 312,
   313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328, 329, 330,
   331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348,
   349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366,
   367, 368, 370, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384,
   385, 386, 387, 388, 389, 390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402,
   403, 404, 405, 406, 410, 408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420,
   421, 422, 423, 423, 436, 437, 438, 439, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 125, 126, 127, 439, 0, 1, 109, 110, 111, 112, 113, 114, 439, 0, 1, 1, 1, 1, 1,
   1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 439, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36,
   37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 439, 0, 1, 1, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243,
   244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261,
   262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279,
   280, 282, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 295, 295, 296, 297,
   298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310, 311, 312, 313, 314, 315,
   316, 317, 318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328, 329, 330, 331, 332, 333,
   334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351,
   352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 370,
   370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387,
   388, 389, 390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405,
   406, 410, 408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423,
   423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 0, 1, 1,
   1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245,
   246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263,
   264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 282,
   282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 295, 295, 296, 297, 298, 299,
   300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317,
   318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328, 329, 330, 331, 332, 333, 334, 335,
   336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353,
   354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 370, 370, 371,
   372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389,
   390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 410,
   408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 423, 436,
   437, 438, 439, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 439, 0,
   1, 109, 110, 111, 112, 113, 114, 439, 0, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164,
   165, 166, 439, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139,
   141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 439, 0,
   1, 1, 1, 1, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247,
   248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265,
   266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 282, 282, 283,
   284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 295, 295, 296, 297, 298, 299, 300, 301,
   302, 303, 304, 305, 306, 308, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319,
   320, 321, 323, 323, 324, 325, 326, 328, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337,
   338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355,
   356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 370, 370, 371, 372, 373,
   374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391,
   393, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 410, 408, 410,
   410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 423, 436, 437, 438,
   439, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 439, 0,
   1, 109, 110, 111, 112, 113, 114, 439, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164,
   165, 166, 439, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
   46, 439, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142,
   143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 439, 0, 1, 1, 232, 233,
   234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251,
   252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269,
   270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 282, 282, 283, 284, 285, 286, 287,
   288, 289, 290, 291, 292, 293, 295, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305,
   306, 308, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 323,
   324, 325, 326, 328, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341,
   342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359,
   360, 361, 362, 363, 364, 365, 366, 367, 368, 370, 370, 371, 372, 373, 374, 375, 376, 377,
   378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 393, 393, 394, 395,
   396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 410, 408, 410, 410, 411, 412, 413,
   414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 423, 424, 425, 426, 427, 428, 429, 430,
   431, 432, 433, 434, 435, 436, 437, 438, 439, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39,
   40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121,
   122, 123, 124, 125, 126, 127, 439, 0, 1, 109, 110, 111, 112, 113, 114, 439, 0, 1, 1, 1, 1, 1,
   158, 159, 160, 161, 162, 163, 164, 165, 166, 439, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35,
   36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 129, 130, 131, 132, 133, 134, 135,
   136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
   154, 155, 156, 439, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 232, 233, 234, 235, 236, 237, 238, 239,
   240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257,
   258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275,
   276, 277, 278, 279, 280, 282, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293,
   295, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310, 311,
   312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328, 329,
   330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347,
   348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365,
   366, 367, 368, 370, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
   384, 385, 386, 387, 388, 389, 390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401,
   402, 403, 404, 405, 406, 410, 408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419,
   420, 421, 422, 423, 423, 436, 437, 438, 439, 0, 1, 1, 116, 117, 118, 119, 120, 121, 122, 123,
   124, 125, 126, 127, 439, 0, 1, 109, 110, 111, 112, 113, 114, 439, 0, 1, 1, 1, 1, 1, 158, 159,
   160, 161, 162, 163, 164, 165, 166, 439, 0, 1, 1, 1, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
   153, 154, 155, 156, 439, 0, 1, 1, 1, 1, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241,
   242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259,
   260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277,
   278, 279, 280, 282, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 295, 295,
   296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310, 311, 312, 313,
   314, 315, 316, 317, 318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328, 329, 330, 331,
   332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349,
   350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367,
   368, 370, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385,
   386, 387, 388, 389, 390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403,
   404, 405, 406, 410, 408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421,
   422, 423, 423, 436, 437, 438, 439, 0, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121, 122,
   123, 124, 125, 126, 127, 439, 0, 1, 109, 110, 111, 112, 113, 114, 439, 0, 1, 1, 1, 1, 1, 1,
   158, 159, 160, 161, 162, 163, 164, 165, 166, 439, 0, 1, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37,
   38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 129, 130, 131, 132, 133, 134, 135,
   136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
   154, 155, 156, 439, 0, 1, 1, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244,
   245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262,
   263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280,
   282, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 295, 295, 296, 297, 298,
   299, 300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310, 311, 312, 313, 314, 315, 316,
   317, 318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328, 329, 330, 331, 332, 333, 334,
   335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352,
   353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 370, 370,
   371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388,
   389, 390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406,
   410, 408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 423,
   424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 0, 1, 1, 1,
   1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 1, 1, 1, 1,
   232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249,
   250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267,
   268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 282, 282, 283, 284, 285,
   286, 287, 288, 289, 290, 291, 292, 293, 295, 295, 296, 297, 298, 299, 300, 301, 302, 303,
   304, 305, 306, 308, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321,
   323, 323, 324, 325, 326, 328, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339,
   340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357,
   358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 370, 370, 371, 372, 373, 374, 375,
   376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 393, 393,
   394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 410, 408, 410, 410, 411,
   412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 423, 436, 437, 438, 439, 0, 1, 1,
   1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 13, 14, 15,
   16, 17, 18, 439, 0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 20,
   21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 439, 0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41,
   42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 232, 233, 234,
   235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252,
   253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270,
   271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 282, 282, 283, 284, 285, 286, 287, 288,
   289, 290, 291, 292, 293, 295, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306,
   308, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 323, 324,
   325, 326, 328, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342,
   343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360,
   361, 362, 363, 364, 365, 366, 367, 368, 370, 370, 371, 372, 373, 374, 375, 376, 377, 378,
   379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 393, 393, 394, 395, 396,
   397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 410, 408, 410, 410, 411, 412, 413, 414,
   415, 416, 417, 418, 419, 420, 421, 422, 423, 423, 436, 437, 438, 439, 0, 1, 1, 116, 117, 118,
   119, 120, 121, 122, 123, 124, 125, 126, 127, 439, 0, 1, 109, 110, 111, 112, 113, 114, 439, 0,
   1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 439, 0, 1, 1, 1, 1, 1, 1, 1, 129,
   130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147,
   148, 149, 150, 151, 152, 153, 154, 155, 156, 439, 0, 1, 1, 1, 1, 232, 233, 234, 235, 236,
   237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254,
   255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
   273, 274, 275, 276, 277, 278, 279, 280, 282, 282, 283, 284, 285, 286, 287, 288, 289, 290,
   291, 292, 293, 295, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 308,
   309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 323, 324, 325, 326,
   328, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344,
   345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362,
   363, 364, 365, 366, 367, 368, 370, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380,
   381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 393, 393, 394, 395, 396, 397, 398,
   399, 400, 401, 402, 403, 404, 405, 406, 410, 408, 410, 410, 411, 412, 413, 414, 415, 416,
   417, 418, 419, 420, 421, 422, 423, 423, 436, 437, 438, 439, 0, 1, 1, 1, 1, 1, 1, 116, 117,
   118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 439, 0, 1, 109, 110, 111, 112, 113, 114,
   439, 0, 1, 1, 1, 1, 1, 1, 158, 159, 160, 161, 162, 163, 164, 165, 166, 439, 0, 1, 1, 1, 1, 1,
   1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 129, 130,
   131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146, 147, 148,
   149, 150, 151, 152, 153, 154, 155, 156, 439, 0, 1, 1, 232, 233, 234, 235, 236, 237, 238, 239,
   240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257,
   258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275,
   276, 277, 278, 279, 280, 282, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293,
   295, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310, 311,
   312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328, 329,
   330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347,
   348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365,
   366, 367, 368, 370, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383,
   384, 385, 386, 387, 388, 389, 390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401,
   402, 403, 404, 405, 406, 410, 408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419,
   420, 421, 422, 423, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436,
   437, 438, 439, 0, 1, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
   439, 0, 1, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1,
   1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 1, 33,
   34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 48, 49, 50, 51, 52,
   53, 54, 55, 56, 57, 58, 59, 61, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 74, 75,
   76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 90, 91, 92, 93, 94, 439, 0, 1, 1, 1,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 109, 110, 111,
   112, 113, 114, 439, 0, 1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141,
   142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 439, 0, 1, 1, 1,
   1, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143, 144, 145, 146,
   147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 439, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 439, 0, 1, 13,
   14, 15, 16, 17, 18, 439, 0, 1, 1, 1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
   46, 439, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
   18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
   41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 61, 62, 63,
   64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
   87, 88, 90, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107,
   108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125,
   126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 141, 142, 143,
   144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161,
   162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 179,
   180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197,
   198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 209, 209, 210, 211, 212, 213, 214, 215,
   216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233,
   234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251,
   252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269,
   270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 282, 282, 283, 284, 285, 286, 287,
   288, 289, 290, 291, 292, 293, 295, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305,
   306, 308, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 323, 323,
   324, 325, 326, 328, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341,
   342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359,
   360, 361, 362, 363, 364, 365, 366, 367, 368, 370, 370, 371, 372, 373, 374, 375, 376, 377,
   378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 393, 393, 394, 395,
   396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 410, 408, 410, 410, 411, 412, 413,
   414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431,
   432, 433, 434, 435, 436, 437, 438, 439]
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
def m : RMap := { keepW := keptW, keepL := keptL, φ := fun p => phiT.getD p 440 }

/-- `phiT` as a trie (model/Trie.lean), for the kernel's evaluation.
Printed by `#eval IO.println (Tr.ofList phiT.toArray).src`. -/
-- BEGIN trie
def phiTr : Tr Nat :=
  (.node (some 0) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  244) (.node (some 276) (.node (some 340) (.node (some 166) (.node (some 124) (.node (some 410)
  (.node (some 155) (.node (some 104) .nil .nil) .nil) (.node (some 410) .nil .nil)) (.node
  (some 336) (.node (some 432) .nil .nil) (.node (some 339) .nil .nil))) (.node (some 397)
  (.node (some 383) (.node (some 1) (.node (some 360) .nil .nil) .nil) (.node (some 386) .nil
  .nil)) (.node (some 248) (.node (some 0) .nil .nil) (.node (some 45) .nil .nil)))) (.node
  (some 316) (.node (some 269) (.node (some 255) (.node (some 352) (.node (some 232) .nil .nil)
  .nil) (.node (some 258) .nil .nil)) (.node (some 1) (.node (some 323) .nil .nil) (.node (some
  1) .nil .nil))) (.node (some 279) (.node (some 137) (.node (some 305) .nil .nil) (.node (some
  141) .nil .nil)) (.node (some 376) (.node (some 282) .nil .nil) (.node (some 1) .nil .nil)))))
  (.node (some 404) (.node (some 252) (.node (some 134) (.node (some 1) (.node (some 288) (.node
  (some 168) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 400) (.node (some 258)
  .nil .nil) (.node (some 403) .nil .nil))) (.node (some 439) (.node (some 127) (.node (some
  241) (.node (some 424) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 312) (.node
  (some 1) .nil .nil) (.node (some 142) .nil .nil)))) (.node (some 380) (.node (some 333) (.node
  (some 319) (.node (some 416) (.node (some 296) .nil .nil) .nil) (.node (some 323) .nil .nil))
  (.node (some 41) (.node (some 386) .nil .nil) (.node (some 48) .nil .nil))) (.node (some 343)
  (.node (some 272) (.node (some 370) .nil .nil) (.node (some 275) .nil .nil)) (.node (some 124)
  (.node (some 346) .nil .nil) (.node (some 40) .nil .nil)))))) (.node (some 308) (.node (some
  372) (.node (some 151) (.node (some 1) (.node (some 123) (.node (some 256) (.node (some 136)
  .nil .nil) .nil) (.node (some 126) .nil .nil)) (.node (some 368) (.node (some 1) .nil .nil)
  (.node (some 371) .nil .nil))) (.node (some 428) (.node (some 415) (.node (some 138) (.node
  (some 393) .nil .nil) .nil) (.node (some 418) .nil .nil)) (.node (some 280) (.node (some 22)
  .nil .nil) (.node (some 144) .nil .nil)))) (.node (some 348) (.node (some 301) (.node (some
  287) (.node (some 384) (.node (some 264) .nil .nil) .nil) (.node (some 290) .nil .nil)) (.node
  (some 1) (.node (some 354) .nil .nil) (.node (some 42) .nil .nil))) (.node (some 311) (.node
  (some 240) (.node (some 337) .nil .nil) (.node (some 243) .nil .nil)) (.node (some 408) (.node
  (some 314) .nil .nil) (.node (some 8) .nil .nil))))) (.node (some 120) (.node (some 284)
  (.node (some 237) (.node (some 154) (.node (some 320) (.node (some 200) .nil .nil) .nil)
  (.node (some 439) .nil .nil)) (.node (some 431) (.node (some 290) .nil .nil) (.node (some 434)
  .nil .nil))) (.node (some 247) (.node (some 1) (.node (some 273) .nil .nil) (.node (some 1)
  .nil .nil)) (.node (some 344) (.node (some 250) .nil .nil) (.node (some 1) .nil .nil))))
  (.node (some 412) (.node (some 365) (.node (some 351) (.node (some 439) (.node (some 328) .nil
  .nil) .nil) (.node (some 354) .nil .nil)) (.node (some 152) (.node (some 418) .nil .nil)
  (.node (some 80) .nil .nil))) (.node (some 375) (.node (some 304) (.node (some 401) .nil .nil)
  (.node (some 308) .nil .nil)) (.node (some 1) (.node (some 378) .nil .nil) (.node (some 72)
  .nil .nil))))))) (.node (some 260) (.node (some 292) (.node (some 356) (.node (some 135)
  (.node (some 1) (.node (some 423) (.node (some 240) (.node (some 120) .nil .nil) .nil) (.node
  (some 437) .nil .nil)) (.node (some 352) (.node (some 35) .nil .nil) (.node (some 355) .nil
  .nil))) (.node (some 413) (.node (some 399) (.node (some 46) (.node (some 376) .nil .nil)
  .nil) (.node (some 402) .nil .nil)) (.node (some 264) (.node (some 36) .nil .nil) (.node (some
  1) .nil .nil)))) (.node (some 332) (.node (some 285) (.node (some 271) (.node (some 368)
  (.node (some 248) .nil .nil) .nil) (.node (some 274) .nil .nil)) (.node (some 124) (.node
  (some 338) .nil .nil) (.node (some 439) .nil .nil))) (.node (some 295) (.node (some 153)
  (.node (some 321) .nil .nil) (.node (some 156) .nil .nil)) (.node (some 393) (.node (some 298)
  .nil .nil) (.node (some 439) .nil .nil))))) (.node (some 420) (.node (some 268) (.node (some
  150) (.node (some 138) (.node (some 304) (.node (some 184) .nil .nil) .nil) (.node (some 141)
  .nil .nil)) (.node (some 416) (.node (some 274) .nil .nil) (.node (some 419) .nil .nil)))
  (.node (some 1) (.node (some 1) (.node (some 257) .nil .nil) (.node (some 159) .nil .nil))
  (.node (some 328) (.node (some 234) .nil .nil) (.node (some 0) .nil .nil)))) (.node (some 396)
  (.node (some 349) (.node (some 335) (.node (some 1) (.node (some 312) .nil .nil) .nil) (.node
  (some 338) .nil .nil)) (.node (some 136) (.node (some 402) .nil .nil) (.node (some 64) .nil
  .nil))) (.node (some 359) (.node (some 288) (.node (some 385) .nil .nil) (.node (some 291)
  .nil .nil)) (.node (some 1) (.node (some 362) .nil .nil) (.node (some 56) .nil .nil))))))
  (.node (some 324) (.node (some 388) (.node (some 236) (.node (some 42) (.node (some 1) (.node
  (some 272) (.node (some 152) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 384)
  (.node (some 242) .nil .nil) (.node (some 387) .nil .nil))) (.node (some 1) (.node (some 1)
  (.node (some 154) (.node (some 408) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some
  296) (.node (some 36) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 364) (.node (some
  317) (.node (some 303) (.node (some 400) (.node (some 280) .nil .nil) .nil) (.node (some 306)
  .nil .nil)) (.node (some 1) (.node (some 370) .nil .nil) (.node (some 37) .nil .nil))) (.node
  (some 328) (.node (some 256) (.node (some 353) .nil .nil) (.node (some 259) .nil .nil)) (.node
  (some 423) (.node (some 330) .nil .nil) (.node (some 24) .nil .nil))))) (.node (some 114)
  (.node (some 300) (.node (some 253) (.node (some 239) (.node (some 336) (.node (some 216) .nil
  .nil) .nil) (.node (some 242) .nil .nil)) (.node (some 34) (.node (some 306) .nil .nil) (.node
  (some 36) .nil .nil))) (.node (some 263) (.node (some 45) (.node (some 289) .nil .nil) (.node
  (some 0) .nil .nil)) (.node (some 360) (.node (some 266) .nil .nil) (.node (some 29) .nil
  .nil)))) (.node (some 439) (.node (some 381) (.node (some 367) (.node (some 1) (.node (some
  344) .nil .nil) .nil) (.node (some 370) .nil .nil)) (.node (some 232) (.node (some 1) .nil
  .nil) (.node (some 0) .nil .nil))) (.node (some 391) (.node (some 320) (.node (some 417) .nil
  .nil) (.node (some 323) .nil .nil)) (.node (some 139) (.node (some 394) .nil .nil) (.node
  (some 88) .nil .nil)))))))) (.node (some 236) (.node (some 252) (.node (some 284) (.node (some
  348) (.node (some 1) (.node (some 110) (.node (some 415) (.node (some 232) (.node (some 112)
  .nil .nil) .nil) (.node (some 418) .nil .nil)) (.node (some 344) (.node (some 0) .nil .nil)
  (.node (some 347) .nil .nil))) (.node (some 405) (.node (some 391) (.node (some 38) (.node
  (some 368) .nil .nil) .nil) (.node (some 394) .nil .nil)) (.node (some 256) (.node (some 17)
  .nil .nil) (.node (some 109) .nil .nil)))) (.node (some 324) (.node (some 277) (.node (some
  263) (.node (some 360) (.node (some 240) .nil .nil) .nil) (.node (some 266) .nil .nil)) (.node
  (some 116) (.node (some 330) .nil .nil) (.node (some 39) .nil .nil))) (.node (some 287) (.node
  (some 145) (.node (some 313) .nil .nil) (.node (some 148) .nil .nil)) (.node (some 384) (.node
  (some 290) .nil .nil) (.node (some 39) .nil .nil))))) (.node (some 412) (.node (some 260)
  (.node (some 142) (.node (some 130) (.node (some 296) (.node (some 176) .nil .nil) .nil)
  (.node (some 133) .nil .nil)) (.node (some 408) (.node (some 266) .nil .nil) (.node (some 411)
  .nil .nil))) (.node (some 1) (.node (some 113) (.node (some 249) (.node (some 432) .nil .nil)
  .nil) (.node (some 0) .nil .nil)) (.node (some 320) (.node (some 1) .nil .nil) (.node (some
  150) .nil .nil)))) (.node (some 388) (.node (some 341) (.node (some 328) (.node (some 423)
  (.node (some 304) .nil .nil) .nil) (.node (some 330) .nil .nil)) (.node (some 1) (.node (some
  394) .nil .nil) (.node (some 56) .nil .nil))) (.node (some 351) (.node (some 280) (.node (some
  377) .nil .nil) (.node (some 283) .nil .nil)) (.node (some 110) (.node (some 354) .nil .nil)
  (.node (some 48) .nil .nil)))))) (.node (some 316) (.node (some 380) (.node (some 1) (.node
  (some 34) (.node (some 109) (.node (some 264) (.node (some 144) .nil .nil) .nil) (.node (some
  112) .nil .nil)) (.node (some 376) (.node (some 234) .nil .nil) (.node (some 379) .nil .nil)))
  (.node (some 436) (.node (some 423) (.node (some 146) (.node (some 400) .nil .nil) .nil)
  (.node (some 437) .nil .nil)) (.node (some 288) (.node (some 30) .nil .nil) (.node (some 152)
  .nil .nil)))) (.node (some 356) (.node (some 309) (.node (some 295) (.node (some 393) (.node
  (some 272) .nil .nil) .nil) (.node (some 298) .nil .nil)) (.node (some 162) (.node (some 362)
  .nil .nil) (.node (some 1) .nil .nil))) (.node (some 319) (.node (some 248) (.node (some 345)
  .nil .nil) (.node (some 251) .nil .nil)) (.node (some 416) (.node (some 323) .nil .nil) (.node
  (some 16) .nil .nil))))) (.node (some 439) (.node (some 292) (.node (some 245) (.node (some 1)
  (.node (some 328) (.node (some 209) .nil .nil) .nil) (.node (some 234) .nil .nil)) (.node
  (some 439) (.node (some 298) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 255) (.node
  (some 37) (.node (some 282) .nil .nil) (.node (some 40) .nil .nil)) (.node (some 352) (.node
  (some 258) .nil .nil) (.node (some 21) .nil .nil)))) (.node (some 420) (.node (some 373)
  (.node (some 359) (.node (some 114) (.node (some 336) .nil .nil) .nil) (.node (some 362) .nil
  .nil)) (.node (some 1) (.node (some 437) .nil .nil) (.node (some 88) .nil .nil))) (.node (some
  383) (.node (some 312) (.node (some 410) .nil .nil) (.node (some 315) .nil .nil)) (.node (some
  131) (.node (some 386) .nil .nil) (.node (some 80) .nil .nil))))))) (.node (some 268) (.node
  (some 300) (.node (some 364) (.node (some 143) (.node (some 161) (.node (some 1) (.node (some
  248) (.node (some 128) .nil .nil) .nil) (.node (some 118) .nil .nil)) (.node (some 360) (.node
  (some 43) .nil .nil) (.node (some 363) .nil .nil))) (.node (some 421) (.node (some 410) (.node
  (some 130) (.node (some 384) .nil .nil) .nil) (.node (some 410) .nil .nil)) (.node (some 272)
  (.node (some 44) .nil .nil) (.node (some 136) .nil .nil)))) (.node (some 340) (.node (some
  293) (.node (some 279) (.node (some 376) (.node (some 256) .nil .nil) .nil) (.node (some 282)
  .nil .nil)) (.node (some 110) (.node (some 346) .nil .nil) (.node (some 34) .nil .nil)))
  (.node (some 303) (.node (some 232) (.node (some 329) .nil .nil) (.node (some 235) .nil .nil))
  (.node (some 400) (.node (some 306) .nil .nil) (.node (some 1) .nil .nil))))) (.node (some
  439) (.node (some 276) (.node (some 0) (.node (some 146) (.node (some 312) (.node (some 192)
  .nil .nil) .nil) (.node (some 149) .nil .nil)) (.node (some 423) (.node (some 282) .nil .nil)
  (.node (some 426) .nil .nil))) (.node (some 239) (.node (some 164) (.node (some 265) .nil
  .nil) (.node (some 439) .nil .nil)) (.node (some 336) (.node (some 242) .nil .nil) (.node
  (some 1) .nil .nil)))) (.node (some 404) (.node (some 357) (.node (some 343) (.node (some 120)
  (.node (some 320) .nil .nil) .nil) (.node (some 346) .nil .nil)) (.node (some 144) (.node
  (some 410) .nil .nil) (.node (some 72) .nil .nil))) (.node (some 367) (.node (some 296) (.node
  (some 393) .nil .nil) (.node (some 299) .nil .nil)) (.node (some 162) (.node (some 370) .nil
  .nil) (.node (some 64) .nil .nil)))))) (.node (some 332) (.node (some 396) (.node (some 244)
  (.node (some 1) (.node (some 161) (.node (some 280) (.node (some 160) .nil .nil) .nil) (.node
  (some 164) .nil .nil)) (.node (some 393) (.node (some 250) .nil .nil) (.node (some 395) .nil
  .nil))) (.node (some 39) (.node (some 119) (.node (some 233) (.node (some 416) .nil .nil)
  .nil) (.node (some 122) .nil .nil)) (.node (some 304) (.node (some 44) .nil .nil) (.node (some
  134) .nil .nil)))) (.node (some 372) (.node (some 325) (.node (some 311) (.node (some 408)
  (.node (some 288) .nil .nil) .nil) (.node (some 314) .nil .nil)) (.node (some 33) (.node (some
  378) .nil .nil) (.node (some 45) .nil .nil))) (.node (some 335) (.node (some 264) (.node (some
  361) .nil .nil) (.node (some 267) .nil .nil)) (.node (some 116) (.node (some 338) .nil .nil)
  (.node (some 32) .nil .nil))))) (.node (some 158) (.node (some 308) (.node (some 261) (.node
  (some 247) (.node (some 344) (.node (some 224) .nil .nil) .nil) (.node (some 250) .nil .nil))
  (.node (some 42) (.node (some 314) .nil .nil) (.node (some 44) .nil .nil))) (.node (some 271)
  (.node (some 129) (.node (some 297) .nil .nil) (.node (some 132) .nil .nil)) (.node (some 368)
  (.node (some 274) .nil .nil) (.node (some 15) .nil .nil)))) (.node (some 116) (.node (some
  389) (.node (some 375) (.node (some 165) (.node (some 352) .nil .nil) .nil) (.node (some 378)
  .nil .nil)) (.node (some 240) (.node (some 40) .nil .nil) (.node (some 37) .nil .nil))) (.node
  (some 399) (.node (some 328) (.node (some 424) .nil .nil) (.node (some 331) .nil .nil)) (.node
  (some 147) (.node (some 402) .nil .nil) (.node (some 96) .nil .nil))))))))) (.node (some 1)
  (.node (some 232) (.node (some 248) (.node (some 280) (.node (some 344) (.node (some 1) (.node
  (some 439) (.node (some 411) (.node (some 1) (.node (some 108) .nil .nil) .nil) (.node (some
  414) .nil .nil)) (.node (some 340) (.node (some 436) .nil .nil) (.node (some 343) .nil .nil)))
  (.node (some 401) (.node (some 387) (.node (some 34) (.node (some 364) .nil .nil) .nil) (.node
  (some 390) .nil .nil)) (.node (some 252) (.node (some 13) .nil .nil) (.node (some 1) .nil
  .nil)))) (.node (some 320) (.node (some 273) (.node (some 259) (.node (some 356) (.node (some
  236) .nil .nil) .nil) (.node (some 262) .nil .nil)) (.node (some 1) (.node (some 326) .nil
  .nil) (.node (some 35) .nil .nil))) (.node (some 283) (.node (some 141) (.node (some 309) .nil
  .nil) (.node (some 144) .nil .nil)) (.node (some 380) (.node (some 286) .nil .nil) (.node
  (some 35) .nil .nil))))) (.node (some 408) (.node (some 256) (.node (some 138) (.node (some 1)
  (.node (some 292) (.node (some 172) .nil .nil) .nil) (.node (some 129) .nil .nil)) (.node
  (some 404) (.node (some 262) .nil .nil) (.node (some 410) .nil .nil))) (.node (some 1) (.node
  (some 109) (.node (some 245) (.node (some 428) .nil .nil) .nil) (.node (some 112) .nil .nil))
  (.node (some 316) (.node (some 1) .nil .nil) (.node (some 146) .nil .nil)))) (.node (some 384)
  (.node (some 337) (.node (some 323) (.node (some 420) (.node (some 300) .nil .nil) .nil)
  (.node (some 326) .nil .nil)) (.node (some 45) (.node (some 390) .nil .nil) (.node (some 52)
  .nil .nil))) (.node (some 347) (.node (some 276) (.node (some 373) .nil .nil) (.node (some
  279) .nil .nil)) (.node (some 439) (.node (some 350) .nil .nil) (.node (some 44) .nil
  .nil)))))) (.node (some 312) (.node (some 376) (.node (some 155) (.node (some 1) (.node (some
  127) (.node (some 260) (.node (some 141) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node
  (some 372) (.node (some 1) .nil .nil) (.node (some 375) .nil .nil))) (.node (some 432) (.node
  (some 419) (.node (some 142) (.node (some 396) .nil .nil) .nil) (.node (some 422) .nil .nil))
  (.node (some 284) (.node (some 26) .nil .nil) (.node (some 148) .nil .nil)))) (.node (some
  352) (.node (some 305) (.node (some 291) (.node (some 388) (.node (some 268) .nil .nil) .nil)
  (.node (some 295) .nil .nil)) (.node (some 158) (.node (some 358) .nil .nil) (.node (some 46)
  .nil .nil))) (.node (some 315) (.node (some 244) (.node (some 341) .nil .nil) (.node (some
  247) .nil .nil)) (.node (some 412) (.node (some 318) .nil .nil) (.node (some 12) .nil
  .nil))))) (.node (some 124) (.node (some 288) (.node (some 241) (.node (some 0) (.node (some
  324) (.node (some 204) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 435) (.node
  (some 295) .nil .nil) (.node (some 438) .nil .nil))) (.node (some 251) (.node (some 33) (.node
  (some 277) .nil .nil) (.node (some 36) .nil .nil)) (.node (some 348) (.node (some 254) .nil
  .nil) (.node (some 1) .nil .nil)))) (.node (some 416) (.node (some 370) (.node (some 355)
  (.node (some 110) (.node (some 332) .nil .nil) .nil) (.node (some 358) .nil .nil)) (.node
  (some 156) (.node (some 422) .nil .nil) (.node (some 84) .nil .nil))) (.node (some 379) (.node
  (some 308) (.node (some 405) .nil .nil) (.node (some 311) .nil .nil)) (.node (some 1) (.node
  (some 382) .nil .nil) (.node (some 76) .nil .nil))))))) (.node (some 264) (.node (some 296)
  (.node (some 360) (.node (some 139) (.node (some 1) (.node (some 438) (.node (some 244) (.node
  (some 124) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 356) (.node (some 39)
  .nil .nil) (.node (some 359) .nil .nil))) (.node (some 417) (.node (some 403) (.node (some 1)
  (.node (some 380) .nil .nil) .nil) (.node (some 406) .nil .nil)) (.node (some 268) (.node
  (some 40) .nil .nil) (.node (some 132) .nil .nil)))) (.node (some 336) (.node (some 289)
  (.node (some 275) (.node (some 372) (.node (some 252) .nil .nil) .nil) (.node (some 278) .nil
  .nil)) (.node (some 439) (.node (some 342) .nil .nil) (.node (some 1) .nil .nil))) (.node
  (some 299) (.node (some 439) (.node (some 325) .nil .nil) (.node (some 1) .nil .nil)) (.node
  (some 396) (.node (some 302) .nil .nil) (.node (some 1) .nil .nil))))) (.node (some 423)
  (.node (some 272) (.node (some 154) (.node (some 142) (.node (some 308) (.node (some 188) .nil
  .nil) .nil) (.node (some 145) .nil .nil)) (.node (some 420) (.node (some 278) .nil .nil)
  (.node (some 423) .nil .nil))) (.node (some 235) (.node (some 160) (.node (some 261) .nil
  .nil) (.node (some 163) .nil .nil)) (.node (some 332) (.node (some 238) .nil .nil) (.node
  (some 1) .nil .nil)))) (.node (some 400) (.node (some 353) (.node (some 339) (.node (some 116)
  (.node (some 316) .nil .nil) .nil) (.node (some 342) .nil .nil)) (.node (some 141) (.node
  (some 406) .nil .nil) (.node (some 68) .nil .nil))) (.node (some 363) (.node (some 292) (.node
  (some 389) .nil .nil) (.node (some 295) .nil .nil)) (.node (some 158) (.node (some 366) .nil
  .nil) (.node (some 61) .nil .nil)))))) (.node (some 328) (.node (some 393) (.node (some 240)
  (.node (some 46) (.node (some 1) (.node (some 276) (.node (some 156) .nil .nil) .nil) (.node
  (some 160) .nil .nil)) (.node (some 388) (.node (some 246) .nil .nil) (.node (some 391) .nil
  .nil))) (.node (some 35) (.node (some 1) (.node (some 0) (.node (some 412) .nil .nil) .nil)
  (.node (some 118) .nil .nil)) (.node (some 300) (.node (some 40) .nil .nil) (.node (some 130)
  .nil .nil)))) (.node (some 368) (.node (some 321) (.node (some 308) (.node (some 404) (.node
  (some 284) .nil .nil) .nil) (.node (some 310) .nil .nil)) (.node (some 1) (.node (some 374)
  .nil .nil) (.node (some 41) .nil .nil))) (.node (some 331) (.node (some 260) (.node (some 357)
  .nil .nil) (.node (some 263) .nil .nil)) (.node (some 439) (.node (some 334) .nil .nil) (.node
  (some 28) .nil .nil))))) (.node (some 1) (.node (some 304) (.node (some 257) (.node (some 243)
  (.node (some 340) (.node (some 220) .nil .nil) .nil) (.node (some 246) .nil .nil)) (.node
  (some 38) (.node (some 310) .nil .nil) (.node (some 40) .nil .nil))) (.node (some 267) (.node
  (some 1) (.node (some 293) .nil .nil) (.node (some 1) .nil .nil)) (.node (some 364) (.node
  (some 270) .nil .nil) (.node (some 0) .nil .nil)))) (.node (some 1) (.node (some 385) (.node
  (some 371) (.node (some 161) (.node (some 348) .nil .nil) .nil) (.node (some 374) .nil .nil))
  (.node (some 236) (.node (some 36) .nil .nil) (.node (some 33) .nil .nil))) (.node (some 395)
  (.node (some 324) (.node (some 421) .nil .nil) (.node (some 328) .nil .nil)) (.node (some 143)
  (.node (some 398) .nil .nil) (.node (some 92) .nil .nil)))))))) (.node (some 240) (.node (some
  256) (.node (some 288) (.node (some 352) (.node (some 131) (.node (some 114) (.node (some 419)
  (.node (some 236) (.node (some 116) .nil .nil) .nil) (.node (some 422) .nil .nil)) (.node
  (some 348) (.node (some 1) .nil .nil) (.node (some 351) .nil .nil))) (.node (some 410) (.node
  (some 395) (.node (some 42) (.node (some 372) .nil .nil) .nil) (.node (some 398) .nil .nil))
  (.node (some 260) (.node (some 1) .nil .nil) (.node (some 113) .nil .nil)))) (.node (some 328)
  (.node (some 282) (.node (some 267) (.node (some 364) (.node (some 244) .nil .nil) .nil)
  (.node (some 270) .nil .nil)) (.node (some 120) (.node (some 334) .nil .nil) (.node (some 43)
  .nil .nil))) (.node (some 291) (.node (some 149) (.node (some 317) .nil .nil) (.node (some
  152) .nil .nil)) (.node (some 388) (.node (some 295) .nil .nil) (.node (some 43) .nil
  .nil))))) (.node (some 416) (.node (some 264) (.node (some 146) (.node (some 134) (.node (some
  300) (.node (some 180) .nil .nil) .nil) (.node (some 137) .nil .nil)) (.node (some 412) (.node
  (some 270) .nil .nil) (.node (some 415) .nil .nil))) (.node (some 1) (.node (some 1) (.node
  (some 253) (.node (some 436) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 324)
  (.node (some 1) .nil .nil) (.node (some 154) .nil .nil)))) (.node (some 393) (.node (some 345)
  (.node (some 331) (.node (some 439) (.node (some 308) .nil .nil) .nil) (.node (some 334) .nil
  .nil)) (.node (some 132) (.node (some 398) .nil .nil) (.node (some 61) .nil .nil))) (.node
  (some 355) (.node (some 284) (.node (some 381) .nil .nil) (.node (some 287) .nil .nil)) (.node
  (some 114) (.node (some 358) .nil .nil) (.node (some 52) .nil .nil)))))) (.node (some 320)
  (.node (some 384) (.node (some 232) (.node (some 38) (.node (some 113) (.node (some 268)
  (.node (some 148) .nil .nil) .nil) (.node (some 0) .nil .nil)) (.node (some 380) (.node (some
  238) .nil .nil) (.node (some 383) .nil .nil))) (.node (some 0) (.node (some 438) (.node (some
  150) (.node (some 404) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 292) (.node
  (some 1) .nil .nil) (.node (some 156) .nil .nil)))) (.node (some 360) (.node (some 313) (.node
  (some 299) (.node (some 396) (.node (some 276) .nil .nil) .nil) (.node (some 302) .nil .nil))
  (.node (some 166) (.node (some 366) .nil .nil) (.node (some 33) .nil .nil))) (.node (some 323)
  (.node (some 252) (.node (some 349) .nil .nil) (.node (some 255) .nil .nil)) (.node (some 420)
  (.node (some 326) .nil .nil) (.node (some 20) .nil .nil))))) (.node (some 110) (.node (some
  296) (.node (some 249) (.node (some 235) (.node (some 332) (.node (some 212) .nil .nil) .nil)
  (.node (some 238) .nil .nil)) (.node (some 1) (.node (some 302) .nil .nil) (.node (some 1)
  .nil .nil))) (.node (some 259) (.node (some 41) (.node (some 285) .nil .nil) (.node (some 44)
  .nil .nil)) (.node (some 356) (.node (some 262) .nil .nil) (.node (some 25) .nil .nil))))
  (.node (some 423) (.node (some 377) (.node (some 363) (.node (some 1) (.node (some 340) .nil
  .nil) .nil) (.node (some 366) .nil .nil)) (.node (some 1) (.node (some 1) .nil .nil) (.node
  (some 92) .nil .nil))) (.node (some 387) (.node (some 316) (.node (some 413) .nil .nil) (.node
  (some 319) .nil .nil)) (.node (some 135) (.node (some 390) .nil .nil) (.node (some 84) .nil
  .nil))))))) (.node (some 272) (.node (some 304) (.node (some 368) (.node (some 147) (.node
  (some 165) (.node (some 119) (.node (some 252) (.node (some 132) .nil .nil) .nil) (.node (some
  122) .nil .nil)) (.node (some 364) (.node (some 439) .nil .nil) (.node (some 367) .nil .nil)))
  (.node (some 424) (.node (some 411) (.node (some 134) (.node (some 388) .nil .nil) .nil)
  (.node (some 414) .nil .nil)) (.node (some 276) (.node (some 0) .nil .nil) (.node (some 141)
  .nil .nil)))) (.node (some 344) (.node (some 297) (.node (some 283) (.node (some 380) (.node
  (some 260) .nil .nil) .nil) (.node (some 286) .nil .nil)) (.node (some 114) (.node (some 350)
  .nil .nil) (.node (some 38) .nil .nil))) (.node (some 308) (.node (some 236) (.node (some 333)
  .nil .nil) (.node (some 239) .nil .nil)) (.node (some 404) (.node (some 310) .nil .nil) (.node
  (some 4) .nil .nil))))) (.node (some 116) (.node (some 280) (.node (some 233) (.node (some
  150) (.node (some 316) (.node (some 196) .nil .nil) .nil) (.node (some 153) .nil .nil)) (.node
  (some 427) (.node (some 286) .nil .nil) (.node (some 430) .nil .nil))) (.node (some 243)
  (.node (some 0) (.node (some 269) .nil .nil) (.node (some 1) .nil .nil)) (.node (some 340)
  (.node (some 246) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 408) (.node (some 361)
  (.node (some 347) (.node (some 124) (.node (some 324) .nil .nil) .nil) (.node (some 350) .nil
  .nil)) (.node (some 148) (.node (some 414) .nil .nil) (.node (some 76) .nil .nil))) (.node
  (some 371) (.node (some 300) (.node (some 397) .nil .nil) (.node (some 303) .nil .nil)) (.node
  (some 166) (.node (some 374) .nil .nil) (.node (some 68) .nil .nil)))))) (.node (some 336)
  (.node (some 400) (.node (some 248) (.node (some 130) (.node (some 165) (.node (some 284)
  (.node (some 164) .nil .nil) .nil) (.node (some 0) .nil .nil)) (.node (some 396) (.node (some
  254) .nil .nil) (.node (some 399) .nil .nil))) (.node (some 43) (.node (some 123) (.node (some
  237) (.node (some 420) .nil .nil) .nil) (.node (some 126) .nil .nil)) (.node (some 308) (.node
  (some 0) .nil .nil) (.node (some 138) .nil .nil)))) (.node (some 376) (.node (some 329) (.node
  (some 315) (.node (some 412) (.node (some 292) .nil .nil) .nil) (.node (some 318) .nil .nil))
  (.node (some 37) (.node (some 382) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 339)
  (.node (some 268) (.node (some 365) .nil .nil) (.node (some 271) .nil .nil)) (.node (some 120)
  (.node (some 342) .nil .nil) (.node (some 36) .nil .nil))))) (.node (some 162) (.node (some
  312) (.node (some 265) (.node (some 251) (.node (some 348) (.node (some 228) .nil .nil) .nil)
  (.node (some 254) .nil .nil)) (.node (some 46) (.node (some 318) .nil .nil) (.node (some 0)
  .nil .nil))) (.node (some 275) (.node (some 133) (.node (some 301) .nil .nil) (.node (some
  136) .nil .nil)) (.node (some 372) (.node (some 278) .nil .nil) (.node (some 439) .nil
  .nil)))) (.node (some 120) (.node (some 393) (.node (some 379) (.node (some 1) (.node (some
  356) .nil .nil) .nil) (.node (some 382) .nil .nil)) (.node (some 244) (.node (some 44) .nil
  .nil) (.node (some 41) .nil .nil))) (.node (some 403) (.node (some 332) (.node (some 428) .nil
  .nil) (.node (some 335) .nil .nil)) (.node (some 151) (.node (some 406) .nil .nil) (.node
  (some 100) .nil .nil)))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  246) (.node (some 278) (.node (some 342) (.node (some 0) (.node (some 126) (.node (some 410)
  (.node (some 439) (.node (some 106) .nil .nil) .nil) (.node (some 412) .nil .nil)) (.node
  (some 338) (.node (some 434) .nil .nil) (.node (some 341) .nil .nil))) (.node (some 399)
  (.node (some 385) (.node (some 1) (.node (some 362) .nil .nil) .nil) (.node (some 388) .nil
  .nil)) (.node (some 250) (.node (some 1) .nil .nil) (.node (some 439) .nil .nil)))) (.node
  (some 318) (.node (some 271) (.node (some 257) (.node (some 354) (.node (some 234) .nil .nil)
  .nil) (.node (some 260) .nil .nil)) (.node (some 1) (.node (some 324) .nil .nil) (.node (some
  33) .nil .nil))) (.node (some 282) (.node (some 139) (.node (some 308) .nil .nil) (.node (some
  142) .nil .nil)) (.node (some 378) (.node (some 284) .nil .nil) (.node (some 33) .nil
  .nil))))) (.node (some 406) (.node (some 254) (.node (some 136) (.node (some 1) (.node (some
  290) (.node (some 170) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 402) (.node
  (some 260) .nil .nil) (.node (some 405) .nil .nil))) (.node (some 1) (.node (some 0) (.node
  (some 243) (.node (some 426) .nil .nil) .nil) (.node (some 110) .nil .nil)) (.node (some 314)
  (.node (some 1) .nil .nil) (.node (some 144) .nil .nil)))) (.node (some 382) (.node (some 335)
  (.node (some 321) (.node (some 418) (.node (some 298) .nil .nil) .nil) (.node (some 324) .nil
  .nil)) (.node (some 43) (.node (some 388) .nil .nil) (.node (some 50) .nil .nil))) (.node
  (some 345) (.node (some 274) (.node (some 371) .nil .nil) (.node (some 277) .nil .nil)) (.node
  (some 126) (.node (some 348) .nil .nil) (.node (some 42) .nil .nil)))))) (.node (some 310)
  (.node (some 374) (.node (some 153) (.node (some 1) (.node (some 125) (.node (some 258) (.node
  (some 138) .nil .nil) .nil) (.node (some 439) .nil .nil)) (.node (some 370) (.node (some 1)
  .nil .nil) (.node (some 373) .nil .nil))) (.node (some 430) (.node (some 417) (.node (some
  141) (.node (some 394) .nil .nil) .nil) (.node (some 420) .nil .nil)) (.node (some 282) (.node
  (some 24) .nil .nil) (.node (some 146) .nil .nil)))) (.node (some 350) (.node (some 303)
  (.node (some 289) (.node (some 386) (.node (some 266) .nil .nil) .nil) (.node (some 292) .nil
  .nil)) (.node (some 1) (.node (some 356) .nil .nil) (.node (some 44) .nil .nil))) (.node (some
  313) (.node (some 242) (.node (some 339) .nil .nil) (.node (some 245) .nil .nil)) (.node (some
  410) (.node (some 316) .nil .nil) (.node (some 10) .nil .nil))))) (.node (some 122) (.node
  (some 286) (.node (some 239) (.node (some 156) (.node (some 323) (.node (some 202) .nil .nil)
  .nil) (.node (some 1) .nil .nil)) (.node (some 433) (.node (some 292) .nil .nil) (.node (some
  436) .nil .nil))) (.node (some 249) (.node (some 1) (.node (some 275) .nil .nil) (.node (some
  34) .nil .nil)) (.node (some 346) (.node (some 252) .nil .nil) (.node (some 1) .nil .nil))))
  (.node (some 414) (.node (some 367) (.node (some 353) (.node (some 1) (.node (some 330) .nil
  .nil) .nil) (.node (some 356) .nil .nil)) (.node (some 154) (.node (some 420) .nil .nil)
  (.node (some 82) .nil .nil))) (.node (some 377) (.node (some 306) (.node (some 403) .nil .nil)
  (.node (some 309) .nil .nil)) (.node (some 1) (.node (some 380) .nil .nil) (.node (some 74)
  .nil .nil))))))) (.node (some 262) (.node (some 295) (.node (some 358) (.node (some 137)
  (.node (some 1) (.node (some 436) (.node (some 242) (.node (some 122) .nil .nil) .nil) (.node
  (some 439) .nil .nil)) (.node (some 354) (.node (some 37) .nil .nil) (.node (some 357) .nil
  .nil))) (.node (some 415) (.node (some 401) (.node (some 0) (.node (some 378) .nil .nil) .nil)
  (.node (some 404) .nil .nil)) (.node (some 266) (.node (some 38) .nil .nil) (.node (some 130)
  .nil .nil)))) (.node (some 334) (.node (some 287) (.node (some 273) (.node (some 370) (.node
  (some 250) .nil .nil) .nil) (.node (some 276) .nil .nil)) (.node (some 126) (.node (some 340)
  .nil .nil) (.node (some 1) .nil .nil))) (.node (some 297) (.node (some 155) (.node (some 323)
  .nil .nil) (.node (some 0) .nil .nil)) (.node (some 394) (.node (some 300) .nil .nil) (.node
  (some 1) .nil .nil))))) (.node (some 422) (.node (some 270) (.node (some 152) (.node (some
  141) (.node (some 306) (.node (some 186) .nil .nil) .nil) (.node (some 143) .nil .nil)) (.node
  (some 418) (.node (some 276) .nil .nil) (.node (some 421) .nil .nil))) (.node (some 233)
  (.node (some 158) (.node (some 259) .nil .nil) (.node (some 161) .nil .nil)) (.node (some 330)
  (.node (some 236) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 398) (.node (some 351)
  (.node (some 337) (.node (some 1) (.node (some 314) .nil .nil) .nil) (.node (some 340) .nil
  .nil)) (.node (some 138) (.node (some 404) .nil .nil) (.node (some 66) .nil .nil))) (.node
  (some 361) (.node (some 290) (.node (some 387) .nil .nil) (.node (some 293) .nil .nil)) (.node
  (some 1) (.node (some 364) .nil .nil) (.node (some 58) .nil .nil)))))) (.node (some 326)
  (.node (some 390) (.node (some 238) (.node (some 44) (.node (some 1) (.node (some 274) (.node
  (some 154) .nil .nil) .nil) (.node (some 158) .nil .nil)) (.node (some 386) (.node (some 244)
  .nil .nil) (.node (some 389) .nil .nil))) (.node (some 33) (.node (some 1) (.node (some 156)
  (.node (some 410) .nil .nil) .nil) (.node (some 116) .nil .nil)) (.node (some 298) (.node
  (some 38) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 366) (.node (some 319) (.node
  (some 305) (.node (some 402) (.node (some 282) .nil .nil) .nil) (.node (some 308) .nil .nil))
  (.node (some 1) (.node (some 372) .nil .nil) (.node (some 39) .nil .nil))) (.node (some 329)
  (.node (some 258) (.node (some 355) .nil .nil) (.node (some 261) .nil .nil)) (.node (some 437)
  (.node (some 332) .nil .nil) (.node (some 26) .nil .nil))))) (.node (some 0) (.node (some 302)
  (.node (some 255) (.node (some 241) (.node (some 338) (.node (some 218) .nil .nil) .nil)
  (.node (some 244) .nil .nil)) (.node (some 36) (.node (some 308) .nil .nil) (.node (some 38)
  .nil .nil))) (.node (some 265) (.node (some 439) (.node (some 291) .nil .nil) (.node (some 1)
  .nil .nil)) (.node (some 362) (.node (some 268) .nil .nil) (.node (some 31) .nil .nil))))
  (.node (some 1) (.node (some 383) (.node (some 370) (.node (some 159) (.node (some 346) .nil
  .nil) .nil) (.node (some 372) .nil .nil)) (.node (some 234) (.node (some 34) .nil .nil) (.node
  (some 1) .nil .nil))) (.node (some 393) (.node (some 323) (.node (some 419) .nil .nil) (.node
  (some 325) .nil .nil)) (.node (some 141) (.node (some 396) .nil .nil) (.node (some 90) .nil
  .nil)))))))) (.node (some 238) (.node (some 254) (.node (some 286) (.node (some 350) (.node
  (some 129) (.node (some 112) (.node (some 417) (.node (some 234) (.node (some 114) .nil .nil)
  .nil) (.node (some 420) .nil .nil)) (.node (some 346) (.node (some 1) .nil .nil) (.node (some
  349) .nil .nil))) (.node (some 410) (.node (some 393) (.node (some 40) (.node (some 370) .nil
  .nil) .nil) (.node (some 396) .nil .nil)) (.node (some 258) (.node (some 439) .nil .nil)
  (.node (some 111) .nil .nil)))) (.node (some 326) (.node (some 279) (.node (some 265) (.node
  (some 362) (.node (some 242) .nil .nil) .nil) (.node (some 268) .nil .nil)) (.node (some 118)
  (.node (some 332) .nil .nil) (.node (some 41) .nil .nil))) (.node (some 289) (.node (some 147)
  (.node (some 315) .nil .nil) (.node (some 150) .nil .nil)) (.node (some 386) (.node (some 292)
  .nil .nil) (.node (some 41) .nil .nil))))) (.node (some 414) (.node (some 262) (.node (some
  144) (.node (some 132) (.node (some 298) (.node (some 179) .nil .nil) .nil) (.node (some 135)
  .nil .nil)) (.node (some 410) (.node (some 268) .nil .nil) (.node (some 413) .nil .nil)))
  (.node (some 1) (.node (some 439) (.node (some 251) (.node (some 434) .nil .nil) .nil) (.node
  (some 1) .nil .nil)) (.node (some 323) (.node (some 1) .nil .nil) (.node (some 152) .nil
  .nil)))) (.node (some 390) (.node (some 343) (.node (some 329) (.node (some 437) (.node (some
  306) .nil .nil) .nil) (.node (some 332) .nil .nil)) (.node (some 130) (.node (some 396) .nil
  .nil) (.node (some 58) .nil .nil))) (.node (some 353) (.node (some 282) (.node (some 379) .nil
  .nil) (.node (some 285) .nil .nil)) (.node (some 112) (.node (some 356) .nil .nil) (.node
  (some 50) .nil .nil)))))) (.node (some 318) (.node (some 382) (.node (some 1) (.node (some 36)
  (.node (some 111) (.node (some 266) (.node (some 146) .nil .nil) .nil) (.node (some 114) .nil
  .nil)) (.node (some 378) (.node (some 236) .nil .nil) (.node (some 381) .nil .nil))) (.node
  (some 438) (.node (some 436) (.node (some 148) (.node (some 402) .nil .nil) .nil) (.node (some
  439) .nil .nil)) (.node (some 290) (.node (some 439) .nil .nil) (.node (some 154) .nil
  .nil)))) (.node (some 358) (.node (some 311) (.node (some 297) (.node (some 394) (.node (some
  274) .nil .nil) .nil) (.node (some 300) .nil .nil)) (.node (some 164) (.node (some 364) .nil
  .nil) (.node (some 1) .nil .nil))) (.node (some 321) (.node (some 250) (.node (some 347) .nil
  .nil) (.node (some 253) .nil .nil)) (.node (some 418) (.node (some 324) .nil .nil) (.node
  (some 18) .nil .nil))))) (.node (some 1) (.node (some 295) (.node (some 247) (.node (some 233)
  (.node (some 330) (.node (some 210) .nil .nil) .nil) (.node (some 236) .nil .nil)) (.node
  (some 1) (.node (some 300) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 257) (.node
  (some 39) (.node (some 283) .nil .nil) (.node (some 42) .nil .nil)) (.node (some 354) (.node
  (some 260) .nil .nil) (.node (some 23) .nil .nil)))) (.node (some 422) (.node (some 375)
  (.node (some 361) (.node (some 0) (.node (some 338) .nil .nil) .nil) (.node (some 364) .nil
  .nil)) (.node (some 1) (.node (some 439) .nil .nil) (.node (some 90) .nil .nil))) (.node (some
  385) (.node (some 314) (.node (some 411) .nil .nil) (.node (some 317) .nil .nil)) (.node (some
  133) (.node (some 388) .nil .nil) (.node (some 82) .nil .nil))))))) (.node (some 270) (.node
  (some 302) (.node (some 366) (.node (some 145) (.node (some 163) (.node (some 117) (.node
  (some 250) (.node (some 130) .nil .nil) .nil) (.node (some 120) .nil .nil)) (.node (some 362)
  (.node (some 45) .nil .nil) (.node (some 365) .nil .nil))) (.node (some 423) (.node (some 410)
  (.node (some 132) (.node (some 386) .nil .nil) .nil) (.node (some 412) .nil .nil)) (.node
  (some 274) (.node (some 46) .nil .nil) (.node (some 138) .nil .nil)))) (.node (some 342)
  (.node (some 295) (.node (some 282) (.node (some 378) (.node (some 258) .nil .nil) .nil)
  (.node (some 284) .nil .nil)) (.node (some 112) (.node (some 348) .nil .nil) (.node (some 36)
  .nil .nil))) (.node (some 305) (.node (some 234) (.node (some 331) .nil .nil) (.node (some
  237) .nil .nil)) (.node (some 402) (.node (some 308) .nil .nil) (.node (some 2) .nil .nil)))))
  (.node (some 1) (.node (some 278) (.node (some 1) (.node (some 148) (.node (some 314) (.node
  (some 194) .nil .nil) .nil) (.node (some 151) .nil .nil)) (.node (some 425) (.node (some 284)
  .nil .nil) (.node (some 428) .nil .nil))) (.node (some 241) (.node (some 166) (.node (some
  267) .nil .nil) (.node (some 1) .nil .nil)) (.node (some 338) (.node (some 244) .nil .nil)
  (.node (some 1) .nil .nil)))) (.node (some 406) (.node (some 359) (.node (some 345) (.node
  (some 122) (.node (some 323) .nil .nil) .nil) (.node (some 348) .nil .nil)) (.node (some 146)
  (.node (some 412) .nil .nil) (.node (some 74) .nil .nil))) (.node (some 370) (.node (some 298)
  (.node (some 395) .nil .nil) (.node (some 301) .nil .nil)) (.node (some 164) (.node (some 372)
  .nil .nil) (.node (some 66) .nil .nil)))))) (.node (some 334) (.node (some 398) (.node (some
  246) (.node (some 1) (.node (some 163) (.node (some 282) (.node (some 162) .nil .nil) .nil)
  (.node (some 166) .nil .nil)) (.node (some 394) (.node (some 252) .nil .nil) (.node (some 397)
  .nil .nil))) (.node (some 41) (.node (some 121) (.node (some 235) (.node (some 418) .nil .nil)
  .nil) (.node (some 124) .nil .nil)) (.node (some 306) (.node (some 46) .nil .nil) (.node (some
  136) .nil .nil)))) (.node (some 374) (.node (some 328) (.node (some 313) (.node (some 410)
  (.node (some 290) .nil .nil) .nil) (.node (some 316) .nil .nil)) (.node (some 35) (.node (some
  380) .nil .nil) (.node (some 439) .nil .nil))) (.node (some 337) (.node (some 266) (.node
  (some 363) .nil .nil) (.node (some 269) .nil .nil)) (.node (some 118) (.node (some 340) .nil
  .nil) (.node (some 34) .nil .nil))))) (.node (some 160) (.node (some 310) (.node (some 263)
  (.node (some 249) (.node (some 346) (.node (some 226) .nil .nil) .nil) (.node (some 252) .nil
  .nil)) (.node (some 44) (.node (some 316) .nil .nil) (.node (some 46) .nil .nil))) (.node
  (some 273) (.node (some 131) (.node (some 299) .nil .nil) (.node (some 134) .nil .nil)) (.node
  (some 370) (.node (some 276) .nil .nil) (.node (some 17) .nil .nil)))) (.node (some 118)
  (.node (some 391) (.node (some 377) (.node (some 439) (.node (some 354) .nil .nil) .nil)
  (.node (some 380) .nil .nil)) (.node (some 242) (.node (some 42) .nil .nil) (.node (some 39)
  .nil .nil))) (.node (some 401) (.node (some 330) (.node (some 426) .nil .nil) (.node (some
  333) .nil .nil)) (.node (some 149) (.node (some 404) .nil .nil) (.node (some 98) .nil
  .nil))))))))) (.node (some 1) (.node (some 234) (.node (some 250) (.node (some 282) (.node
  (some 346) (.node (some 1) (.node (some 1) (.node (some 413) (.node (some 1) (.node (some 110)
  .nil .nil) .nil) (.node (some 416) .nil .nil)) (.node (some 342) (.node (some 438) .nil .nil)
  (.node (some 345) .nil .nil))) (.node (some 403) (.node (some 389) (.node (some 36) (.node
  (some 366) .nil .nil) .nil) (.node (some 393) .nil .nil)) (.node (some 254) (.node (some 15)
  .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 323) (.node (some 275) (.node (some 261)
  (.node (some 358) (.node (some 238) .nil .nil) .nil) (.node (some 264) .nil .nil)) (.node
  (some 1) (.node (some 328) .nil .nil) (.node (some 37) .nil .nil))) (.node (some 285) (.node
  (some 143) (.node (some 311) .nil .nil) (.node (some 146) .nil .nil)) (.node (some 382) (.node
  (some 288) .nil .nil) (.node (some 37) .nil .nil))))) (.node (some 410) (.node (some 258)
  (.node (some 141) (.node (some 1) (.node (some 295) (.node (some 174) .nil .nil) .nil) (.node
  (some 131) .nil .nil)) (.node (some 406) (.node (some 264) .nil .nil) (.node (some 410) .nil
  .nil))) (.node (some 1) (.node (some 111) (.node (some 247) (.node (some 430) .nil .nil) .nil)
  (.node (some 114) .nil .nil)) (.node (some 318) (.node (some 1) .nil .nil) (.node (some 148)
  .nil .nil)))) (.node (some 386) (.node (some 339) (.node (some 325) (.node (some 422) (.node
  (some 302) .nil .nil) .nil) (.node (some 328) .nil .nil)) (.node (some 439) (.node (some 393)
  .nil .nil) (.node (some 54) .nil .nil))) (.node (some 349) (.node (some 278) (.node (some 375)
  .nil .nil) (.node (some 282) .nil .nil)) (.node (some 1) (.node (some 352) .nil .nil) (.node
  (some 46) .nil .nil)))))) (.node (some 314) (.node (some 378) (.node (some 439) (.node (some
  1) (.node (some 0) (.node (some 262) (.node (some 142) .nil .nil) .nil) (.node (some 110) .nil
  .nil)) (.node (some 374) (.node (some 232) .nil .nil) (.node (some 377) .nil .nil))) (.node
  (some 434) (.node (some 421) (.node (some 144) (.node (some 398) .nil .nil) .nil) (.node (some
  423) .nil .nil)) (.node (some 286) (.node (some 28) .nil .nil) (.node (some 150) .nil .nil))))
  (.node (some 354) (.node (some 308) (.node (some 293) (.node (some 390) (.node (some 270) .nil
  .nil) .nil) (.node (some 296) .nil .nil)) (.node (some 160) (.node (some 360) .nil .nil)
  (.node (some 0) .nil .nil))) (.node (some 317) (.node (some 246) (.node (some 343) .nil .nil)
  (.node (some 249) .nil .nil)) (.node (some 414) (.node (some 320) .nil .nil) (.node (some 14)
  .nil .nil))))) (.node (some 126) (.node (some 290) (.node (some 243) (.node (some 1) (.node
  (some 326) (.node (some 206) .nil .nil) .nil) (.node (some 232) .nil .nil)) (.node (some 437)
  (.node (some 296) .nil .nil) (.node (some 0) .nil .nil))) (.node (some 253) (.node (some 35)
  (.node (some 279) .nil .nil) (.node (some 38) .nil .nil)) (.node (some 350) (.node (some 256)
  .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 418) (.node (some 371) (.node (some 357)
  (.node (some 112) (.node (some 334) .nil .nil) .nil) (.node (some 360) .nil .nil)) (.node
  (some 0) (.node (some 423) .nil .nil) (.node (some 86) .nil .nil))) (.node (some 381) (.node
  (some 310) (.node (some 410) .nil .nil) (.node (some 313) .nil .nil)) (.node (some 129) (.node
  (some 384) .nil .nil) (.node (some 78) .nil .nil))))))) (.node (some 266) (.node (some 298)
  (.node (some 362) (.node (some 141) (.node (some 159) (.node (some 0) (.node (some 246) (.node
  (some 126) .nil .nil) .nil) (.node (some 116) .nil .nil)) (.node (some 358) (.node (some 41)
  .nil .nil) (.node (some 361) .nil .nil))) (.node (some 419) (.node (some 405) (.node (some 1)
  (.node (some 382) .nil .nil) .nil) (.node (some 408) .nil .nil)) (.node (some 270) (.node
  (some 42) .nil .nil) (.node (some 134) .nil .nil)))) (.node (some 338) (.node (some 291)
  (.node (some 277) (.node (some 374) (.node (some 254) .nil .nil) .nil) (.node (some 280) .nil
  .nil)) (.node (some 1) (.node (some 344) .nil .nil) (.node (some 1) .nil .nil))) (.node (some
  301) (.node (some 1) (.node (some 328) .nil .nil) (.node (some 233) .nil .nil)) (.node (some
  398) (.node (some 304) .nil .nil) (.node (some 1) .nil .nil))))) (.node (some 437) (.node
  (some 274) (.node (some 156) (.node (some 144) (.node (some 310) (.node (some 190) .nil .nil)
  .nil) (.node (some 147) .nil .nil)) (.node (some 422) (.node (some 280) .nil .nil) (.node
  (some 424) .nil .nil))) (.node (some 237) (.node (some 162) (.node (some 263) .nil .nil)
  (.node (some 165) .nil .nil)) (.node (some 334) (.node (some 240) .nil .nil) (.node (some 1)
  .nil .nil)))) (.node (some 402) (.node (some 355) (.node (some 341) (.node (some 118) (.node
  (some 318) .nil .nil) .nil) (.node (some 344) .nil .nil)) (.node (some 142) (.node (some 408)
  .nil .nil) (.node (some 70) .nil .nil))) (.node (some 365) (.node (some 295) (.node (some 391)
  .nil .nil) (.node (some 297) .nil .nil)) (.node (some 160) (.node (some 368) .nil .nil) (.node
  (some 62) .nil .nil)))))) (.node (some 330) (.node (some 394) (.node (some 242) (.node (some
  0) (.node (some 159) (.node (some 278) (.node (some 158) .nil .nil) .nil) (.node (some 162)
  .nil .nil)) (.node (some 390) (.node (some 248) .nil .nil) (.node (some 393) .nil .nil)))
  (.node (some 37) (.node (some 117) (.node (some 1) (.node (some 414) .nil .nil) .nil) (.node
  (some 120) .nil .nil)) (.node (some 302) (.node (some 42) .nil .nil) (.node (some 132) .nil
  .nil)))) (.node (some 370) (.node (some 323) (.node (some 309) (.node (some 406) (.node (some
  286) .nil .nil) .nil) (.node (some 312) .nil .nil)) (.node (some 1) (.node (some 376) .nil
  .nil) (.node (some 43) .nil .nil))) (.node (some 333) (.node (some 262) (.node (some 359) .nil
  .nil) (.node (some 265) .nil .nil)) (.node (some 1) (.node (some 336) .nil .nil) (.node (some
  30) .nil .nil))))) (.node (some 1) (.node (some 306) (.node (some 259) (.node (some 245)
  (.node (some 342) (.node (some 222) .nil .nil) .nil) (.node (some 248) .nil .nil)) (.node
  (some 40) (.node (some 312) .nil .nil) (.node (some 42) .nil .nil))) (.node (some 269) (.node
  (some 1) (.node (some 295) .nil .nil) (.node (some 130) .nil .nil)) (.node (some 366) (.node
  (some 272) .nil .nil) (.node (some 13) .nil .nil)))) (.node (some 1) (.node (some 387) (.node
  (some 373) (.node (some 163) (.node (some 350) .nil .nil) .nil) (.node (some 376) .nil .nil))
  (.node (some 238) (.node (some 38) .nil .nil) (.node (some 35) .nil .nil))) (.node (some 397)
  (.node (some 326) (.node (some 423) .nil .nil) (.node (some 329) .nil .nil)) (.node (some 145)
  (.node (some 400) .nil .nil) (.node (some 94) .nil .nil)))))))) (.node (some 242) (.node (some
  258) (.node (some 290) (.node (some 354) (.node (some 133) (.node (some 0) (.node (some 421)
  (.node (some 238) (.node (some 118) .nil .nil) .nil) (.node (some 423) .nil .nil)) (.node
  (some 350) (.node (some 33) .nil .nil) (.node (some 353) .nil .nil))) (.node (some 411) (.node
  (some 397) (.node (some 44) (.node (some 374) .nil .nil) .nil) (.node (some 400) .nil .nil))
  (.node (some 262) (.node (some 34) .nil .nil) (.node (some 439) .nil .nil)))) (.node (some
  330) (.node (some 283) (.node (some 269) (.node (some 366) (.node (some 246) .nil .nil) .nil)
  (.node (some 272) .nil .nil)) (.node (some 122) (.node (some 336) .nil .nil) (.node (some 45)
  .nil .nil))) (.node (some 293) (.node (some 151) (.node (some 319) .nil .nil) (.node (some
  154) .nil .nil)) (.node (some 390) (.node (some 296) .nil .nil) (.node (some 45) .nil
  .nil))))) (.node (some 418) (.node (some 266) (.node (some 148) (.node (some 136) (.node (some
  302) (.node (some 182) .nil .nil) .nil) (.node (some 139) .nil .nil)) (.node (some 414) (.node
  (some 272) .nil .nil) (.node (some 417) .nil .nil))) (.node (some 1) (.node (some 1) (.node
  (some 255) (.node (some 438) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 326)
  (.node (some 232) .nil .nil) (.node (some 156) .nil .nil)))) (.node (some 394) (.node (some
  347) (.node (some 333) (.node (some 1) (.node (some 310) .nil .nil) .nil) (.node (some 336)
  .nil .nil)) (.node (some 134) (.node (some 400) .nil .nil) (.node (some 62) .nil .nil)))
  (.node (some 357) (.node (some 286) (.node (some 383) .nil .nil) (.node (some 289) .nil .nil))
  (.node (some 0) (.node (some 360) .nil .nil) (.node (some 54) .nil .nil)))))) (.node (some
  323) (.node (some 386) (.node (some 234) (.node (some 40) (.node (some 439) (.node (some 270)
  (.node (some 150) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 382) (.node (some
  240) .nil .nil) (.node (some 385) .nil .nil))) (.node (some 1) (.node (some 0) (.node (some
  152) (.node (some 406) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 295) (.node
  (some 34) .nil .nil) (.node (some 0) .nil .nil)))) (.node (some 362) (.node (some 315) (.node
  (some 301) (.node (some 398) (.node (some 278) .nil .nil) .nil) (.node (some 304) .nil .nil))
  (.node (some 0) (.node (some 368) .nil .nil) (.node (some 35) .nil .nil))) (.node (some 325)
  (.node (some 254) (.node (some 351) .nil .nil) (.node (some 257) .nil .nil)) (.node (some 422)
  (.node (some 328) .nil .nil) (.node (some 22) .nil .nil))))) (.node (some 112) (.node (some
  298) (.node (some 251) (.node (some 237) (.node (some 334) (.node (some 214) .nil .nil) .nil)
  (.node (some 240) .nil .nil)) (.node (some 1) (.node (some 304) .nil .nil) (.node (some 34)
  .nil .nil))) (.node (some 261) (.node (some 43) (.node (some 287) .nil .nil) (.node (some 46)
  .nil .nil)) (.node (some 358) (.node (some 264) .nil .nil) (.node (some 27) .nil .nil))))
  (.node (some 437) (.node (some 379) (.node (some 365) (.node (some 1) (.node (some 342) .nil
  .nil) .nil) (.node (some 368) .nil .nil)) (.node (some 1) (.node (some 1) .nil .nil) (.node
  (some 94) .nil .nil))) (.node (some 389) (.node (some 318) (.node (some 415) .nil .nil) (.node
  (some 321) .nil .nil)) (.node (some 137) (.node (some 393) .nil .nil) (.node (some 86) .nil
  .nil))))))) (.node (some 274) (.node (some 306) (.node (some 370) (.node (some 149) (.node
  (some 439) (.node (some 121) (.node (some 254) (.node (some 134) .nil .nil) .nil) (.node (some
  124) .nil .nil)) (.node (some 366) (.node (some 1) .nil .nil) (.node (some 370) .nil .nil)))
  (.node (some 426) (.node (some 413) (.node (some 136) (.node (some 390) .nil .nil) .nil)
  (.node (some 416) .nil .nil)) (.node (some 278) (.node (some 20) .nil .nil) (.node (some 142)
  .nil .nil)))) (.node (some 346) (.node (some 299) (.node (some 285) (.node (some 382) (.node
  (some 262) .nil .nil) .nil) (.node (some 288) .nil .nil)) (.node (some 0) (.node (some 352)
  .nil .nil) (.node (some 40) .nil .nil))) (.node (some 309) (.node (some 238) (.node (some 335)
  .nil .nil) (.node (some 241) .nil .nil)) (.node (some 406) (.node (some 312) .nil .nil) (.node
  (some 6) .nil .nil))))) (.node (some 118) (.node (some 282) (.node (some 235) (.node (some
  152) (.node (some 318) (.node (some 198) .nil .nil) .nil) (.node (some 155) .nil .nil)) (.node
  (some 429) (.node (some 288) .nil .nil) (.node (some 432) .nil .nil))) (.node (some 245)
  (.node (some 1) (.node (some 271) .nil .nil) (.node (some 1) .nil .nil)) (.node (some 342)
  (.node (some 248) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 410) (.node (some 363)
  (.node (some 349) (.node (some 126) (.node (some 326) .nil .nil) .nil) (.node (some 352) .nil
  .nil)) (.node (some 150) (.node (some 416) .nil .nil) (.node (some 78) .nil .nil))) (.node
  (some 373) (.node (some 302) (.node (some 399) .nil .nil) (.node (some 305) .nil .nil)) (.node
  (some 0) (.node (some 376) .nil .nil) (.node (some 70) .nil .nil)))))) (.node (some 338)
  (.node (some 402) (.node (some 250) (.node (some 132) (.node (some 439) (.node (some 286)
  (.node (some 166) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 398) (.node (some
  256) .nil .nil) (.node (some 401) .nil .nil))) (.node (some 45) (.node (some 125) (.node (some
  239) (.node (some 422) .nil .nil) .nil) (.node (some 439) .nil .nil)) (.node (some 310) (.node
  (some 1) .nil .nil) (.node (some 141) .nil .nil)))) (.node (some 378) (.node (some 331) (.node
  (some 317) (.node (some 414) (.node (some 295) .nil .nil) .nil) (.node (some 320) .nil .nil))
  (.node (some 39) (.node (some 384) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 341)
  (.node (some 270) (.node (some 367) .nil .nil) (.node (some 273) .nil .nil)) (.node (some 122)
  (.node (some 344) .nil .nil) (.node (some 38) .nil .nil))))) (.node (some 164) (.node (some
  314) (.node (some 267) (.node (some 253) (.node (some 350) (.node (some 230) .nil .nil) .nil)
  (.node (some 256) .nil .nil)) (.node (some 0) (.node (some 320) .nil .nil) (.node (some 1)
  .nil .nil))) (.node (some 277) (.node (some 135) (.node (some 303) .nil .nil) (.node (some
  138) .nil .nil)) (.node (some 374) (.node (some 280) .nil .nil) (.node (some 1) .nil .nil))))
  (.node (some 122) (.node (some 395) (.node (some 381) (.node (some 1) (.node (some 358) .nil
  .nil) .nil) (.node (some 384) .nil .nil)) (.node (some 246) (.node (some 46) .nil .nil) (.node
  (some 43) .nil .nil))) (.node (some 405) (.node (some 334) (.node (some 430) .nil .nil) (.node
  (some 337) .nil .nil)) (.node (some 153) (.node (some 408) .nil .nil) (.node (some 102) .nil
  .nil))))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  245) (.node (some 277) (.node (some 341) (.node (some 439) (.node (some 125) (.node (some 408)
  (.node (some 156) (.node (some 105) .nil .nil) .nil) (.node (some 411) .nil .nil)) (.node
  (some 337) (.node (some 433) .nil .nil) (.node (some 340) .nil .nil))) (.node (some 398)
  (.node (some 384) (.node (some 1) (.node (some 361) .nil .nil) .nil) (.node (some 387) .nil
  .nil)) (.node (some 249) (.node (some 1) .nil .nil) (.node (some 46) .nil .nil)))) (.node
  (some 317) (.node (some 270) (.node (some 256) (.node (some 353) (.node (some 233) .nil .nil)
  .nil) (.node (some 259) .nil .nil)) (.node (some 1) (.node (some 323) .nil .nil) (.node (some
  1) .nil .nil))) (.node (some 280) (.node (some 138) (.node (some 306) .nil .nil) (.node (some
  141) .nil .nil)) (.node (some 377) (.node (some 283) .nil .nil) (.node (some 1) .nil .nil)))))
  (.node (some 405) (.node (some 253) (.node (some 135) (.node (some 1) (.node (some 289) (.node
  (some 169) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 401) (.node (some 259)
  .nil .nil) (.node (some 404) .nil .nil))) (.node (some 0) (.node (some 439) (.node (some 242)
  (.node (some 425) .nil .nil) .nil) (.node (some 109) .nil .nil)) (.node (some 313) (.node
  (some 1) .nil .nil) (.node (some 143) .nil .nil)))) (.node (some 381) (.node (some 334) (.node
  (some 320) (.node (some 417) (.node (some 297) .nil .nil) .nil) (.node (some 323) .nil .nil))
  (.node (some 42) (.node (some 387) .nil .nil) (.node (some 49) .nil .nil))) (.node (some 344)
  (.node (some 273) (.node (some 370) .nil .nil) (.node (some 276) .nil .nil)) (.node (some 125)
  (.node (some 347) .nil .nil) (.node (some 41) .nil .nil)))))) (.node (some 309) (.node (some
  373) (.node (some 152) (.node (some 1) (.node (some 124) (.node (some 257) (.node (some 137)
  .nil .nil) .nil) (.node (some 127) .nil .nil)) (.node (some 370) (.node (some 1) .nil .nil)
  (.node (some 372) .nil .nil))) (.node (some 429) (.node (some 416) (.node (some 139) (.node
  (some 393) .nil .nil) .nil) (.node (some 419) .nil .nil)) (.node (some 282) (.node (some 23)
  .nil .nil) (.node (some 145) .nil .nil)))) (.node (some 349) (.node (some 302) (.node (some
  288) (.node (some 385) (.node (some 265) .nil .nil) .nil) (.node (some 291) .nil .nil)) (.node
  (some 1) (.node (some 355) .nil .nil) (.node (some 43) .nil .nil))) (.node (some 312) (.node
  (some 241) (.node (some 338) .nil .nil) (.node (some 244) .nil .nil)) (.node (some 410) (.node
  (some 315) .nil .nil) (.node (some 9) .nil .nil))))) (.node (some 121) (.node (some 285)
  (.node (some 238) (.node (some 155) (.node (some 321) (.node (some 201) .nil .nil) .nil)
  (.node (some 0) .nil .nil)) (.node (some 432) (.node (some 291) .nil .nil) (.node (some 435)
  .nil .nil))) (.node (some 248) (.node (some 1) (.node (some 274) .nil .nil) (.node (some 33)
  .nil .nil)) (.node (some 345) (.node (some 251) .nil .nil) (.node (some 1) .nil .nil))))
  (.node (some 413) (.node (some 366) (.node (some 352) (.node (some 0) (.node (some 329) .nil
  .nil) .nil) (.node (some 355) .nil .nil)) (.node (some 153) (.node (some 419) .nil .nil)
  (.node (some 81) .nil .nil))) (.node (some 376) (.node (some 305) (.node (some 402) .nil .nil)
  (.node (some 308) .nil .nil)) (.node (some 1) (.node (some 379) .nil .nil) (.node (some 74)
  .nil .nil))))))) (.node (some 261) (.node (some 293) (.node (some 357) (.node (some 136)
  (.node (some 1) (.node (some 423) (.node (some 241) (.node (some 121) .nil .nil) .nil) (.node
  (some 438) .nil .nil)) (.node (some 353) (.node (some 36) .nil .nil) (.node (some 356) .nil
  .nil))) (.node (some 414) (.node (some 400) (.node (some 439) (.node (some 377) .nil .nil)
  .nil) (.node (some 403) .nil .nil)) (.node (some 265) (.node (some 37) .nil .nil) (.node (some
  129) .nil .nil)))) (.node (some 333) (.node (some 286) (.node (some 272) (.node (some 370)
  (.node (some 249) .nil .nil) .nil) (.node (some 275) .nil .nil)) (.node (some 125) (.node
  (some 339) .nil .nil) (.node (some 0) .nil .nil))) (.node (some 296) (.node (some 154) (.node
  (some 323) .nil .nil) (.node (some 439) .nil .nil)) (.node (some 393) (.node (some 299) .nil
  .nil) (.node (some 0) .nil .nil))))) (.node (some 421) (.node (some 269) (.node (some 151)
  (.node (some 139) (.node (some 305) (.node (some 185) .nil .nil) .nil) (.node (some 142) .nil
  .nil)) (.node (some 417) (.node (some 275) .nil .nil) (.node (some 420) .nil .nil))) (.node
  (some 232) (.node (some 1) (.node (some 258) .nil .nil) (.node (some 160) .nil .nil)) (.node
  (some 329) (.node (some 235) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 397) (.node
  (some 350) (.node (some 336) (.node (some 1) (.node (some 313) .nil .nil) .nil) (.node (some
  339) .nil .nil)) (.node (some 137) (.node (some 403) .nil .nil) (.node (some 65) .nil .nil)))
  (.node (some 360) (.node (some 289) (.node (some 386) .nil .nil) (.node (some 292) .nil .nil))
  (.node (some 1) (.node (some 363) .nil .nil) (.node (some 57) .nil .nil)))))) (.node (some
  325) (.node (some 389) (.node (some 237) (.node (some 43) (.node (some 1) (.node (some 273)
  (.node (some 153) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 385) (.node (some
  243) .nil .nil) (.node (some 388) .nil .nil))) (.node (some 1) (.node (some 1) (.node (some
  155) (.node (some 410) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 297) (.node
  (some 37) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 365) (.node (some 318) (.node
  (some 304) (.node (some 401) (.node (some 282) .nil .nil) .nil) (.node (some 308) .nil .nil))
  (.node (some 1) (.node (some 371) .nil .nil) (.node (some 38) .nil .nil))) (.node (some 328)
  (.node (some 257) (.node (some 354) .nil .nil) (.node (some 260) .nil .nil)) (.node (some 436)
  (.node (some 331) .nil .nil) (.node (some 25) .nil .nil))))) (.node (some 439) (.node (some
  301) (.node (some 254) (.node (some 240) (.node (some 337) (.node (some 217) .nil .nil) .nil)
  (.node (some 243) .nil .nil)) (.node (some 35) (.node (some 308) .nil .nil) (.node (some 37)
  .nil .nil))) (.node (some 264) (.node (some 46) (.node (some 290) .nil .nil) (.node (some 1)
  .nil .nil)) (.node (some 361) (.node (some 267) .nil .nil) (.node (some 30) .nil .nil))))
  (.node (some 0) (.node (some 382) (.node (some 368) (.node (some 158) (.node (some 345) .nil
  .nil) .nil) (.node (some 371) .nil .nil)) (.node (some 233) (.node (some 33) .nil .nil) (.node
  (some 1) .nil .nil))) (.node (some 393) (.node (some 321) (.node (some 418) .nil .nil) (.node
  (some 324) .nil .nil)) (.node (some 141) (.node (some 395) .nil .nil) (.node (some 90) .nil
  .nil)))))))) (.node (some 237) (.node (some 253) (.node (some 285) (.node (some 349) (.node
  (some 1) (.node (some 111) (.node (some 416) (.node (some 233) (.node (some 113) .nil .nil)
  .nil) (.node (some 419) .nil .nil)) (.node (some 345) (.node (some 1) .nil .nil) (.node (some
  348) .nil .nil))) (.node (some 406) (.node (some 393) (.node (some 39) (.node (some 370) .nil
  .nil) .nil) (.node (some 395) .nil .nil)) (.node (some 257) (.node (some 18) .nil .nil) (.node
  (some 110) .nil .nil)))) (.node (some 325) (.node (some 278) (.node (some 264) (.node (some
  361) (.node (some 241) .nil .nil) .nil) (.node (some 267) .nil .nil)) (.node (some 117) (.node
  (some 331) .nil .nil) (.node (some 40) .nil .nil))) (.node (some 288) (.node (some 146) (.node
  (some 314) .nil .nil) (.node (some 149) .nil .nil)) (.node (some 385) (.node (some 291) .nil
  .nil) (.node (some 40) .nil .nil))))) (.node (some 413) (.node (some 261) (.node (some 143)
  (.node (some 131) (.node (some 297) (.node (some 177) .nil .nil) .nil) (.node (some 134) .nil
  .nil)) (.node (some 410) (.node (some 267) .nil .nil) (.node (some 412) .nil .nil))) (.node
  (some 1) (.node (some 114) (.node (some 250) (.node (some 433) .nil .nil) .nil) (.node (some
  1) .nil .nil)) (.node (some 321) (.node (some 1) .nil .nil) (.node (some 151) .nil .nil))))
  (.node (some 389) (.node (some 342) (.node (some 328) (.node (some 436) (.node (some 305) .nil
  .nil) .nil) (.node (some 331) .nil .nil)) (.node (some 129) (.node (some 395) .nil .nil)
  (.node (some 57) .nil .nil))) (.node (some 352) (.node (some 282) (.node (some 378) .nil .nil)
  (.node (some 284) .nil .nil)) (.node (some 111) (.node (some 355) .nil .nil) (.node (some 49)
  .nil .nil)))))) (.node (some 317) (.node (some 381) (.node (some 1) (.node (some 35) (.node
  (some 110) (.node (some 265) (.node (some 145) .nil .nil) .nil) (.node (some 113) .nil .nil))
  (.node (some 377) (.node (some 235) .nil .nil) (.node (some 380) .nil .nil))) (.node (some
  437) (.node (some 423) (.node (some 147) (.node (some 401) .nil .nil) .nil) (.node (some 438)
  .nil .nil)) (.node (some 289) (.node (some 31) .nil .nil) (.node (some 153) .nil .nil))))
  (.node (some 357) (.node (some 310) (.node (some 296) (.node (some 393) (.node (some 273) .nil
  .nil) .nil) (.node (some 299) .nil .nil)) (.node (some 163) (.node (some 363) .nil .nil)
  (.node (some 1) .nil .nil))) (.node (some 320) (.node (some 249) (.node (some 346) .nil .nil)
  (.node (some 252) .nil .nil)) (.node (some 417) (.node (some 323) .nil .nil) (.node (some 17)
  .nil .nil))))) (.node (some 0) (.node (some 293) (.node (some 246) (.node (some 232) (.node
  (some 329) (.node (some 209) .nil .nil) .nil) (.node (some 235) .nil .nil)) (.node (some 0)
  (.node (some 299) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 256) (.node (some 38)
  (.node (some 282) .nil .nil) (.node (some 41) .nil .nil)) (.node (some 353) (.node (some 259)
  .nil .nil) (.node (some 22) .nil .nil)))) (.node (some 421) (.node (some 374) (.node (some
  360) (.node (some 439) (.node (some 337) .nil .nil) .nil) (.node (some 363) .nil .nil)) (.node
  (some 1) (.node (some 438) .nil .nil) (.node (some 90) .nil .nil))) (.node (some 384) (.node
  (some 313) (.node (some 410) .nil .nil) (.node (some 316) .nil .nil)) (.node (some 132) (.node
  (some 387) .nil .nil) (.node (some 81) .nil .nil))))))) (.node (some 269) (.node (some 301)
  (.node (some 365) (.node (some 144) (.node (some 162) (.node (some 116) (.node (some 249)
  (.node (some 129) .nil .nil) .nil) (.node (some 119) .nil .nil)) (.node (some 361) (.node
  (some 44) .nil .nil) (.node (some 364) .nil .nil))) (.node (some 422) (.node (some 408) (.node
  (some 131) (.node (some 385) .nil .nil) .nil) (.node (some 411) .nil .nil)) (.node (some 273)
  (.node (some 45) .nil .nil) (.node (some 137) .nil .nil)))) (.node (some 341) (.node (some
  295) (.node (some 280) (.node (some 377) (.node (some 257) .nil .nil) .nil) (.node (some 283)
  .nil .nil)) (.node (some 111) (.node (some 347) .nil .nil) (.node (some 35) .nil .nil)))
  (.node (some 304) (.node (some 233) (.node (some 330) .nil .nil) (.node (some 236) .nil .nil))
  (.node (some 401) (.node (some 308) .nil .nil) (.node (some 1) .nil .nil))))) (.node (some 0)
  (.node (some 277) (.node (some 1) (.node (some 147) (.node (some 313) (.node (some 193) .nil
  .nil) .nil) (.node (some 150) .nil .nil)) (.node (some 424) (.node (some 283) .nil .nil)
  (.node (some 427) .nil .nil))) (.node (some 240) (.node (some 165) (.node (some 266) .nil
  .nil) (.node (some 0) .nil .nil)) (.node (some 337) (.node (some 243) .nil .nil) (.node (some
  1) .nil .nil)))) (.node (some 405) (.node (some 358) (.node (some 344) (.node (some 121)
  (.node (some 321) .nil .nil) .nil) (.node (some 347) .nil .nil)) (.node (some 145) (.node
  (some 411) .nil .nil) (.node (some 74) .nil .nil))) (.node (some 368) (.node (some 297) (.node
  (some 394) .nil .nil) (.node (some 300) .nil .nil)) (.node (some 163) (.node (some 371) .nil
  .nil) (.node (some 65) .nil .nil)))))) (.node (some 333) (.node (some 397) (.node (some 245)
  (.node (some 1) (.node (some 162) (.node (some 282) (.node (some 161) .nil .nil) .nil) (.node
  (some 165) .nil .nil)) (.node (some 393) (.node (some 251) .nil .nil) (.node (some 396) .nil
  .nil))) (.node (some 40) (.node (some 120) (.node (some 234) (.node (some 417) .nil .nil)
  .nil) (.node (some 123) .nil .nil)) (.node (some 305) (.node (some 45) .nil .nil) (.node (some
  135) .nil .nil)))) (.node (some 373) (.node (some 326) (.node (some 312) (.node (some 410)
  (.node (some 289) .nil .nil) .nil) (.node (some 315) .nil .nil)) (.node (some 34) (.node (some
  379) .nil .nil) (.node (some 46) .nil .nil))) (.node (some 336) (.node (some 265) (.node (some
  362) .nil .nil) (.node (some 268) .nil .nil)) (.node (some 117) (.node (some 339) .nil .nil)
  (.node (some 33) .nil .nil))))) (.node (some 159) (.node (some 309) (.node (some 262) (.node
  (some 248) (.node (some 345) (.node (some 225) .nil .nil) .nil) (.node (some 251) .nil .nil))
  (.node (some 43) (.node (some 315) .nil .nil) (.node (some 45) .nil .nil))) (.node (some 272)
  (.node (some 130) (.node (some 298) .nil .nil) (.node (some 133) .nil .nil)) (.node (some 370)
  (.node (some 275) .nil .nil) (.node (some 16) .nil .nil)))) (.node (some 117) (.node (some
  390) (.node (some 376) (.node (some 166) (.node (some 353) .nil .nil) .nil) (.node (some 379)
  .nil .nil)) (.node (some 241) (.node (some 41) .nil .nil) (.node (some 38) .nil .nil))) (.node
  (some 400) (.node (some 329) (.node (some 425) .nil .nil) (.node (some 332) .nil .nil)) (.node
  (some 148) (.node (some 403) .nil .nil) (.node (some 97) .nil .nil))))))))) (.node (some 1)
  (.node (some 233) (.node (some 249) (.node (some 282) (.node (some 345) (.node (some 1) (.node
  (some 0) (.node (some 412) (.node (some 1) (.node (some 109) .nil .nil) .nil) (.node (some
  415) .nil .nil)) (.node (some 341) (.node (some 437) .nil .nil) (.node (some 344) .nil .nil)))
  (.node (some 402) (.node (some 388) (.node (some 35) (.node (some 365) .nil .nil) .nil) (.node
  (some 391) .nil .nil)) (.node (some 253) (.node (some 14) .nil .nil) (.node (some 1) .nil
  .nil)))) (.node (some 321) (.node (some 274) (.node (some 260) (.node (some 357) (.node (some
  237) .nil .nil) .nil) (.node (some 263) .nil .nil)) (.node (some 1) (.node (some 328) .nil
  .nil) (.node (some 36) .nil .nil))) (.node (some 284) (.node (some 142) (.node (some 310) .nil
  .nil) (.node (some 145) .nil .nil)) (.node (some 381) (.node (some 287) .nil .nil) (.node
  (some 36) .nil .nil))))) (.node (some 410) (.node (some 257) (.node (some 139) (.node (some 1)
  (.node (some 293) (.node (some 173) .nil .nil) .nil) (.node (some 130) .nil .nil)) (.node
  (some 405) (.node (some 263) .nil .nil) (.node (some 408) .nil .nil))) (.node (some 1) (.node
  (some 110) (.node (some 246) (.node (some 429) .nil .nil) .nil) (.node (some 113) .nil .nil))
  (.node (some 317) (.node (some 1) .nil .nil) (.node (some 147) .nil .nil)))) (.node (some 385)
  (.node (some 338) (.node (some 324) (.node (some 421) (.node (some 301) .nil .nil) .nil)
  (.node (some 328) .nil .nil)) (.node (some 46) (.node (some 391) .nil .nil) (.node (some 53)
  .nil .nil))) (.node (some 348) (.node (some 277) (.node (some 374) .nil .nil) (.node (some
  280) .nil .nil)) (.node (some 0) (.node (some 351) .nil .nil) (.node (some 45) .nil .nil))))))
  (.node (some 313) (.node (some 377) (.node (some 156) (.node (some 1) (.node (some 439) (.node
  (some 261) (.node (some 141) .nil .nil) .nil) (.node (some 109) .nil .nil)) (.node (some 373)
  (.node (some 1) .nil .nil) (.node (some 376) .nil .nil))) (.node (some 433) (.node (some 420)
  (.node (some 143) (.node (some 397) .nil .nil) .nil) (.node (some 423) .nil .nil)) (.node
  (some 285) (.node (some 27) .nil .nil) (.node (some 149) .nil .nil)))) (.node (some 353)
  (.node (some 306) (.node (some 292) (.node (some 389) (.node (some 269) .nil .nil) .nil)
  (.node (some 295) .nil .nil)) (.node (some 159) (.node (some 359) .nil .nil) (.node (some 439)
  .nil .nil))) (.node (some 316) (.node (some 245) (.node (some 342) .nil .nil) (.node (some
  248) .nil .nil)) (.node (some 413) (.node (some 319) .nil .nil) (.node (some 13) .nil
  .nil))))) (.node (some 125) (.node (some 289) (.node (some 242) (.node (some 1) (.node (some
  325) (.node (some 205) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 436) (.node
  (some 295) .nil .nil) (.node (some 439) .nil .nil))) (.node (some 252) (.node (some 34) (.node
  (some 278) .nil .nil) (.node (some 37) .nil .nil)) (.node (some 349) (.node (some 255) .nil
  .nil) (.node (some 1) .nil .nil)))) (.node (some 417) (.node (some 370) (.node (some 356)
  (.node (some 111) (.node (some 333) .nil .nil) .nil) (.node (some 359) .nil .nil)) (.node
  (some 439) (.node (some 423) .nil .nil) (.node (some 85) .nil .nil))) (.node (some 380) (.node
  (some 309) (.node (some 406) .nil .nil) (.node (some 312) .nil .nil)) (.node (some 1) (.node
  (some 383) .nil .nil) (.node (some 77) .nil .nil))))))) (.node (some 265) (.node (some 297)
  (.node (some 361) (.node (some 141) (.node (some 158) (.node (some 439) (.node (some 245)
  (.node (some 125) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 357) (.node (some
  40) .nil .nil) (.node (some 360) .nil .nil))) (.node (some 418) (.node (some 404) (.node (some
  1) (.node (some 381) .nil .nil) .nil) (.node (some 410) .nil .nil)) (.node (some 269) (.node
  (some 41) .nil .nil) (.node (some 133) .nil .nil)))) (.node (some 337) (.node (some 290)
  (.node (some 276) (.node (some 373) (.node (some 253) .nil .nil) .nil) (.node (some 279) .nil
  .nil)) (.node (some 0) (.node (some 343) .nil .nil) (.node (some 1) .nil .nil))) (.node (some
  300) (.node (some 0) (.node (some 326) .nil .nil) (.node (some 232) .nil .nil)) (.node (some
  397) (.node (some 303) .nil .nil) (.node (some 1) .nil .nil))))) (.node (some 436) (.node
  (some 273) (.node (some 155) (.node (some 143) (.node (some 309) (.node (some 189) .nil .nil)
  .nil) (.node (some 146) .nil .nil)) (.node (some 421) (.node (some 279) .nil .nil) (.node
  (some 423) .nil .nil))) (.node (some 236) (.node (some 161) (.node (some 262) .nil .nil)
  (.node (some 164) .nil .nil)) (.node (some 333) (.node (some 239) .nil .nil) (.node (some 1)
  .nil .nil)))) (.node (some 401) (.node (some 354) (.node (some 340) (.node (some 117) (.node
  (some 317) .nil .nil) .nil) (.node (some 343) .nil .nil)) (.node (some 141) (.node (some 410)
  .nil .nil) (.node (some 69) .nil .nil))) (.node (some 364) (.node (some 293) (.node (some 390)
  .nil .nil) (.node (some 296) .nil .nil)) (.node (some 159) (.node (some 367) .nil .nil) (.node
  (some 61) .nil .nil)))))) (.node (some 329) (.node (some 393) (.node (some 241) (.node (some
  439) (.node (some 158) (.node (some 277) (.node (some 157) .nil .nil) .nil) (.node (some 161)
  .nil .nil)) (.node (some 389) (.node (some 247) .nil .nil) (.node (some 393) .nil .nil)))
  (.node (some 36) (.node (some 116) (.node (some 1) (.node (some 413) .nil .nil) .nil) (.node
  (some 119) .nil .nil)) (.node (some 301) (.node (some 41) .nil .nil) (.node (some 131) .nil
  .nil)))) (.node (some 370) (.node (some 323) (.node (some 308) (.node (some 405) (.node (some
  285) .nil .nil) .nil) (.node (some 311) .nil .nil)) (.node (some 1) (.node (some 375) .nil
  .nil) (.node (some 42) .nil .nil))) (.node (some 332) (.node (some 261) (.node (some 358) .nil
  .nil) (.node (some 264) .nil .nil)) (.node (some 0) (.node (some 335) .nil .nil) (.node (some
  29) .nil .nil))))) (.node (some 1) (.node (some 305) (.node (some 258) (.node (some 244)
  (.node (some 341) (.node (some 221) .nil .nil) .nil) (.node (some 247) .nil .nil)) (.node
  (some 39) (.node (some 311) .nil .nil) (.node (some 41) .nil .nil))) (.node (some 268) (.node
  (some 1) (.node (some 295) .nil .nil) (.node (some 129) .nil .nil)) (.node (some 365) (.node
  (some 271) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 1) (.node (some 386) (.node
  (some 372) (.node (some 162) (.node (some 349) .nil .nil) .nil) (.node (some 375) .nil .nil))
  (.node (some 237) (.node (some 37) .nil .nil) (.node (some 34) .nil .nil))) (.node (some 396)
  (.node (some 325) (.node (some 422) .nil .nil) (.node (some 328) .nil .nil)) (.node (some 144)
  (.node (some 399) .nil .nil) (.node (some 93) .nil .nil)))))))) (.node (some 241) (.node (some
  257) (.node (some 289) (.node (some 353) (.node (some 132) (.node (some 439) (.node (some 420)
  (.node (some 237) (.node (some 117) .nil .nil) .nil) (.node (some 423) .nil .nil)) (.node
  (some 349) (.node (some 1) .nil .nil) (.node (some 352) .nil .nil))) (.node (some 410) (.node
  (some 396) (.node (some 43) (.node (some 373) .nil .nil) .nil) (.node (some 399) .nil .nil))
  (.node (some 261) (.node (some 33) .nil .nil) (.node (some 114) .nil .nil)))) (.node (some
  329) (.node (some 282) (.node (some 268) (.node (some 365) (.node (some 245) .nil .nil) .nil)
  (.node (some 271) .nil .nil)) (.node (some 121) (.node (some 335) .nil .nil) (.node (some 44)
  .nil .nil))) (.node (some 292) (.node (some 150) (.node (some 318) .nil .nil) (.node (some
  153) .nil .nil)) (.node (some 389) (.node (some 295) .nil .nil) (.node (some 44) .nil
  .nil))))) (.node (some 417) (.node (some 265) (.node (some 147) (.node (some 135) (.node (some
  301) (.node (some 181) .nil .nil) .nil) (.node (some 138) .nil .nil)) (.node (some 413) (.node
  (some 271) .nil .nil) (.node (some 416) .nil .nil))) (.node (some 1) (.node (some 1) (.node
  (some 254) (.node (some 437) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 325)
  (.node (some 1) .nil .nil) (.node (some 155) .nil .nil)))) (.node (some 393) (.node (some 346)
  (.node (some 332) (.node (some 0) (.node (some 309) .nil .nil) .nil) (.node (some 335) .nil
  .nil)) (.node (some 133) (.node (some 399) .nil .nil) (.node (some 61) .nil .nil))) (.node
  (some 356) (.node (some 285) (.node (some 382) .nil .nil) (.node (some 288) .nil .nil)) (.node
  (some 439) (.node (some 359) .nil .nil) (.node (some 53) .nil .nil)))))) (.node (some 321)
  (.node (some 385) (.node (some 233) (.node (some 39) (.node (some 114) (.node (some 269)
  (.node (some 149) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 381) (.node (some
  239) .nil .nil) (.node (some 384) .nil .nil))) (.node (some 1) (.node (some 439) (.node (some
  151) (.node (some 405) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 293) (.node
  (some 33) .nil .nil) (.node (some 439) .nil .nil)))) (.node (some 361) (.node (some 314)
  (.node (some 300) (.node (some 397) (.node (some 277) .nil .nil) .nil) (.node (some 303) .nil
  .nil)) (.node (some 439) (.node (some 367) .nil .nil) (.node (some 34) .nil .nil))) (.node
  (some 324) (.node (some 253) (.node (some 350) .nil .nil) (.node (some 256) .nil .nil)) (.node
  (some 421) (.node (some 328) .nil .nil) (.node (some 21) .nil .nil))))) (.node (some 111)
  (.node (some 297) (.node (some 250) (.node (some 236) (.node (some 333) (.node (some 213) .nil
  .nil) .nil) (.node (some 239) .nil .nil)) (.node (some 1) (.node (some 303) .nil .nil) (.node
  (some 33) .nil .nil))) (.node (some 260) (.node (some 42) (.node (some 286) .nil .nil) (.node
  (some 45) .nil .nil)) (.node (some 357) (.node (some 263) .nil .nil) (.node (some 26) .nil
  .nil)))) (.node (some 436) (.node (some 378) (.node (some 364) (.node (some 1) (.node (some
  341) .nil .nil) .nil) (.node (some 367) .nil .nil)) (.node (some 1) (.node (some 1) .nil .nil)
  (.node (some 93) .nil .nil))) (.node (some 388) (.node (some 317) (.node (some 414) .nil .nil)
  (.node (some 320) .nil .nil)) (.node (some 136) (.node (some 391) .nil .nil) (.node (some 85)
  .nil .nil))))))) (.node (some 273) (.node (some 305) (.node (some 370) (.node (some 148)
  (.node (some 166) (.node (some 120) (.node (some 253) (.node (some 133) .nil .nil) .nil)
  (.node (some 123) .nil .nil)) (.node (some 365) (.node (some 0) .nil .nil) (.node (some 368)
  .nil .nil))) (.node (some 425) (.node (some 412) (.node (some 135) (.node (some 389) .nil
  .nil) .nil) (.node (some 415) .nil .nil)) (.node (some 277) (.node (some 1) .nil .nil) (.node
  (some 141) .nil .nil)))) (.node (some 345) (.node (some 298) (.node (some 284) (.node (some
  381) (.node (some 261) .nil .nil) .nil) (.node (some 287) .nil .nil)) (.node (some 439) (.node
  (some 351) .nil .nil) (.node (some 39) .nil .nil))) (.node (some 308) (.node (some 237) (.node
  (some 334) .nil .nil) (.node (some 240) .nil .nil)) (.node (some 405) (.node (some 311) .nil
  .nil) (.node (some 5) .nil .nil))))) (.node (some 117) (.node (some 282) (.node (some 234)
  (.node (some 151) (.node (some 317) (.node (some 197) .nil .nil) .nil) (.node (some 154) .nil
  .nil)) (.node (some 428) (.node (some 287) .nil .nil) (.node (some 431) .nil .nil))) (.node
  (some 244) (.node (some 1) (.node (some 270) .nil .nil) (.node (some 1) .nil .nil)) (.node
  (some 341) (.node (some 247) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 410) (.node
  (some 362) (.node (some 348) (.node (some 125) (.node (some 325) .nil .nil) .nil) (.node (some
  351) .nil .nil)) (.node (some 149) (.node (some 415) .nil .nil) (.node (some 77) .nil .nil)))
  (.node (some 372) (.node (some 301) (.node (some 398) .nil .nil) (.node (some 304) .nil .nil))
  (.node (some 439) (.node (some 375) .nil .nil) (.node (some 69) .nil .nil)))))) (.node (some
  337) (.node (some 401) (.node (some 249) (.node (some 131) (.node (some 166) (.node (some 285)
  (.node (some 165) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 397) (.node (some
  255) .nil .nil) (.node (some 400) .nil .nil))) (.node (some 44) (.node (some 124) (.node (some
  238) (.node (some 421) .nil .nil) .nil) (.node (some 127) .nil .nil)) (.node (some 309) (.node
  (some 1) .nil .nil) (.node (some 139) .nil .nil)))) (.node (some 377) (.node (some 330) (.node
  (some 316) (.node (some 413) (.node (some 293) .nil .nil) .nil) (.node (some 319) .nil .nil))
  (.node (some 38) (.node (some 383) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 340)
  (.node (some 269) (.node (some 366) .nil .nil) (.node (some 272) .nil .nil)) (.node (some 121)
  (.node (some 343) .nil .nil) (.node (some 37) .nil .nil))))) (.node (some 163) (.node (some
  313) (.node (some 266) (.node (some 252) (.node (some 349) (.node (some 229) .nil .nil) .nil)
  (.node (some 255) .nil .nil)) (.node (some 439) (.node (some 319) .nil .nil) (.node (some 1)
  .nil .nil))) (.node (some 276) (.node (some 134) (.node (some 302) .nil .nil) (.node (some
  137) .nil .nil)) (.node (some 373) (.node (some 279) .nil .nil) (.node (some 0) .nil .nil))))
  (.node (some 121) (.node (some 394) (.node (some 380) (.node (some 1) (.node (some 357) .nil
  .nil) .nil) (.node (some 383) .nil .nil)) (.node (some 245) (.node (some 45) .nil .nil) (.node
  (some 42) .nil .nil))) (.node (some 404) (.node (some 333) (.node (some 429) .nil .nil) (.node
  (some 336) .nil .nil)) (.node (some 152) (.node (some 410) .nil .nil) (.node (some 101) .nil
  .nil)))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 247) (.node (some
  279) (.node (some 343) (.node (some 1) (.node (some 127) (.node (some 410) (.node (some 0)
  (.node (some 107) .nil .nil) .nil) (.node (some 413) .nil .nil)) (.node (some 339) (.node
  (some 435) .nil .nil) (.node (some 342) .nil .nil))) (.node (some 400) (.node (some 386)
  (.node (some 33) (.node (some 363) .nil .nil) .nil) (.node (some 389) .nil .nil)) (.node (some
  251) (.node (some 1) .nil .nil) (.node (some 0) .nil .nil)))) (.node (some 319) (.node (some
  272) (.node (some 258) (.node (some 355) (.node (some 235) .nil .nil) .nil) (.node (some 261)
  .nil .nil)) (.node (some 1) (.node (some 325) .nil .nil) (.node (some 34) .nil .nil))) (.node
  (some 282) (.node (some 141) (.node (some 308) .nil .nil) (.node (some 143) .nil .nil)) (.node
  (some 379) (.node (some 285) .nil .nil) (.node (some 34) .nil .nil))))) (.node (some 410)
  (.node (some 255) (.node (some 137) (.node (some 1) (.node (some 291) (.node (some 171) .nil
  .nil) .nil) (.node (some 1) .nil .nil)) (.node (some 403) (.node (some 261) .nil .nil) (.node
  (some 406) .nil .nil))) (.node (some 1) (.node (some 1) (.node (some 244) (.node (some 427)
  .nil .nil) .nil) (.node (some 111) .nil .nil)) (.node (some 315) (.node (some 1) .nil .nil)
  (.node (some 145) .nil .nil)))) (.node (some 383) (.node (some 336) (.node (some 323) (.node
  (some 419) (.node (some 299) .nil .nil) .nil) (.node (some 325) .nil .nil)) (.node (some 44)
  (.node (some 389) .nil .nil) (.node (some 51) .nil .nil))) (.node (some 346) (.node (some 275)
  (.node (some 372) .nil .nil) (.node (some 278) .nil .nil)) (.node (some 127) (.node (some 349)
  .nil .nil) (.node (some 43) .nil .nil)))))) (.node (some 311) (.node (some 375) (.node (some
  154) (.node (some 1) (.node (some 126) (.node (some 259) (.node (some 139) .nil .nil) .nil)
  (.node (some 0) .nil .nil)) (.node (some 371) (.node (some 1) .nil .nil) (.node (some 374)
  .nil .nil))) (.node (some 431) (.node (some 418) (.node (some 141) (.node (some 395) .nil
  .nil) .nil) (.node (some 421) .nil .nil)) (.node (some 283) (.node (some 25) .nil .nil) (.node
  (some 147) .nil .nil)))) (.node (some 351) (.node (some 304) (.node (some 290) (.node (some
  387) (.node (some 267) .nil .nil) .nil) (.node (some 293) .nil .nil)) (.node (some 1) (.node
  (some 357) .nil .nil) (.node (some 45) .nil .nil))) (.node (some 314) (.node (some 243) (.node
  (some 340) .nil .nil) (.node (some 246) .nil .nil)) (.node (some 411) (.node (some 317) .nil
  .nil) (.node (some 11) .nil .nil))))) (.node (some 123) (.node (some 287) (.node (some 240)
  (.node (some 439) (.node (some 323) (.node (some 203) .nil .nil) .nil) (.node (some 1) .nil
  .nil)) (.node (some 434) (.node (some 293) .nil .nil) (.node (some 437) .nil .nil))) (.node
  (some 250) (.node (some 1) (.node (some 276) .nil .nil) (.node (some 35) .nil .nil)) (.node
  (some 347) (.node (some 253) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 415) (.node
  (some 368) (.node (some 354) (.node (some 109) (.node (some 331) .nil .nil) .nil) (.node (some
  357) .nil .nil)) (.node (some 155) (.node (some 421) .nil .nil) (.node (some 83) .nil .nil)))
  (.node (some 378) (.node (some 308) (.node (some 404) .nil .nil) (.node (some 310) .nil .nil))
  (.node (some 1) (.node (some 381) .nil .nil) (.node (some 75) .nil .nil))))))) (.node (some
  263) (.node (some 295) (.node (some 359) (.node (some 138) (.node (some 1) (.node (some 437)
  (.node (some 243) (.node (some 123) .nil .nil) .nil) (.node (some 0) .nil .nil)) (.node (some
  355) (.node (some 38) .nil .nil) (.node (some 358) .nil .nil))) (.node (some 416) (.node (some
  402) (.node (some 1) (.node (some 379) .nil .nil) .nil) (.node (some 405) .nil .nil)) (.node
  (some 267) (.node (some 39) .nil .nil) (.node (some 131) .nil .nil)))) (.node (some 335)
  (.node (some 288) (.node (some 274) (.node (some 371) (.node (some 251) .nil .nil) .nil)
  (.node (some 277) .nil .nil)) (.node (some 127) (.node (some 341) .nil .nil) (.node (some 1)
  .nil .nil))) (.node (some 298) (.node (some 156) (.node (some 324) .nil .nil) (.node (some 1)
  .nil .nil)) (.node (some 395) (.node (some 301) .nil .nil) (.node (some 1) .nil .nil)))))
  (.node (some 423) (.node (some 271) (.node (some 153) (.node (some 141) (.node (some 308)
  (.node (some 187) .nil .nil) .nil) (.node (some 144) .nil .nil)) (.node (some 419) (.node
  (some 277) .nil .nil) (.node (some 422) .nil .nil))) (.node (some 234) (.node (some 159)
  (.node (some 260) .nil .nil) (.node (some 162) .nil .nil)) (.node (some 331) (.node (some 237)
  .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 399) (.node (some 352) (.node (some 338)
  (.node (some 1) (.node (some 315) .nil .nil) .nil) (.node (some 341) .nil .nil)) (.node (some
  139) (.node (some 405) .nil .nil) (.node (some 67) .nil .nil))) (.node (some 362) (.node (some
  291) (.node (some 388) .nil .nil) (.node (some 295) .nil .nil)) (.node (some 1) (.node (some
  365) .nil .nil) (.node (some 59) .nil .nil)))))) (.node (some 328) (.node (some 391) (.node
  (some 239) (.node (some 45) (.node (some 1) (.node (some 275) (.node (some 155) .nil .nil)
  .nil) (.node (some 159) .nil .nil)) (.node (some 387) (.node (some 245) .nil .nil) (.node
  (some 390) .nil .nil))) (.node (some 34) (.node (some 1) (.node (some 439) (.node (some 411)
  .nil .nil) .nil) (.node (some 117) .nil .nil)) (.node (some 299) (.node (some 39) .nil .nil)
  (.node (some 129) .nil .nil)))) (.node (some 367) (.node (some 320) (.node (some 306) (.node
  (some 403) (.node (some 283) .nil .nil) .nil) (.node (some 309) .nil .nil)) (.node (some 1)
  (.node (some 373) .nil .nil) (.node (some 40) .nil .nil))) (.node (some 330) (.node (some 259)
  (.node (some 356) .nil .nil) (.node (some 262) .nil .nil)) (.node (some 438) (.node (some 333)
  .nil .nil) (.node (some 27) .nil .nil))))) (.node (some 1) (.node (some 303) (.node (some 256)
  (.node (some 242) (.node (some 339) (.node (some 219) .nil .nil) .nil) (.node (some 245) .nil
  .nil)) (.node (some 37) (.node (some 309) .nil .nil) (.node (some 39) .nil .nil))) (.node
  (some 266) (.node (some 0) (.node (some 292) .nil .nil) (.node (some 1) .nil .nil)) (.node
  (some 363) (.node (some 269) .nil .nil) (.node (some 439) .nil .nil)))) (.node (some 1) (.node
  (some 384) (.node (some 370) (.node (some 160) (.node (some 347) .nil .nil) .nil) (.node (some
  373) .nil .nil)) (.node (some 235) (.node (some 35) .nil .nil) (.node (some 1) .nil .nil)))
  (.node (some 394) (.node (some 323) (.node (some 420) .nil .nil) (.node (some 326) .nil .nil))
  (.node (some 142) (.node (some 397) .nil .nil) (.node (some 91) .nil .nil)))))))) (.node (some
  239) (.node (some 255) (.node (some 287) (.node (some 351) (.node (some 130) (.node (some 113)
  (.node (some 418) (.node (some 235) (.node (some 115) .nil .nil) .nil) (.node (some 421) .nil
  .nil)) (.node (some 347) (.node (some 1) .nil .nil) (.node (some 350) .nil .nil))) (.node
  (some 408) (.node (some 394) (.node (some 41) (.node (some 371) .nil .nil) .nil) (.node (some
  397) .nil .nil)) (.node (some 259) (.node (some 0) .nil .nil) (.node (some 112) .nil .nil))))
  (.node (some 328) (.node (some 280) (.node (some 266) (.node (some 363) (.node (some 243) .nil
  .nil) .nil) (.node (some 269) .nil .nil)) (.node (some 119) (.node (some 333) .nil .nil)
  (.node (some 42) .nil .nil))) (.node (some 290) (.node (some 148) (.node (some 316) .nil .nil)
  (.node (some 151) .nil .nil)) (.node (some 387) (.node (some 293) .nil .nil) (.node (some 42)
  .nil .nil))))) (.node (some 415) (.node (some 263) (.node (some 145) (.node (some 133) (.node
  (some 299) (.node (some 179) .nil .nil) .nil) (.node (some 136) .nil .nil)) (.node (some 411)
  (.node (some 269) .nil .nil) (.node (some 414) .nil .nil))) (.node (some 1) (.node (some 0)
  (.node (some 252) (.node (some 435) .nil .nil) .nil) (.node (some 1) .nil .nil)) (.node (some
  323) (.node (some 1) .nil .nil) (.node (some 153) .nil .nil)))) (.node (some 391) (.node (some
  344) (.node (some 330) (.node (some 438) (.node (some 308) .nil .nil) .nil) (.node (some 333)
  .nil .nil)) (.node (some 131) (.node (some 397) .nil .nil) (.node (some 59) .nil .nil)))
  (.node (some 354) (.node (some 283) (.node (some 380) .nil .nil) (.node (some 286) .nil .nil))
  (.node (some 113) (.node (some 357) .nil .nil) (.node (some 51) .nil .nil)))))) (.node (some
  319) (.node (some 383) (.node (some 1) (.node (some 37) (.node (some 112) (.node (some 267)
  (.node (some 147) .nil .nil) .nil) (.node (some 439) .nil .nil)) (.node (some 379) (.node
  (some 237) .nil .nil) (.node (some 382) .nil .nil))) (.node (some 439) (.node (some 437)
  (.node (some 149) (.node (some 403) .nil .nil) .nil) (.node (some 0) .nil .nil)) (.node (some
  291) (.node (some 0) .nil .nil) (.node (some 155) .nil .nil)))) (.node (some 359) (.node (some
  312) (.node (some 298) (.node (some 395) (.node (some 275) .nil .nil) .nil) (.node (some 301)
  .nil .nil)) (.node (some 165) (.node (some 365) .nil .nil) (.node (some 1) .nil .nil))) (.node
  (some 323) (.node (some 251) (.node (some 348) .nil .nil) (.node (some 254) .nil .nil)) (.node
  (some 419) (.node (some 325) .nil .nil) (.node (some 19) .nil .nil))))) (.node (some 109)
  (.node (some 295) (.node (some 248) (.node (some 234) (.node (some 331) (.node (some 211) .nil
  .nil) .nil) (.node (some 237) .nil .nil)) (.node (some 1) (.node (some 301) .nil .nil) (.node
  (some 1) .nil .nil))) (.node (some 258) (.node (some 40) (.node (some 284) .nil .nil) (.node
  (some 43) .nil .nil)) (.node (some 355) (.node (some 261) .nil .nil) (.node (some 24) .nil
  .nil)))) (.node (some 423) (.node (some 376) (.node (some 362) (.node (some 1) (.node (some
  339) .nil .nil) .nil) (.node (some 365) .nil .nil)) (.node (some 1) (.node (some 0) .nil .nil)
  (.node (some 91) .nil .nil))) (.node (some 386) (.node (some 315) (.node (some 412) .nil .nil)
  (.node (some 318) .nil .nil)) (.node (some 134) (.node (some 389) .nil .nil) (.node (some 83)
  .nil .nil))))))) (.node (some 271) (.node (some 303) (.node (some 367) (.node (some 146)
  (.node (some 164) (.node (some 118) (.node (some 251) (.node (some 131) .nil .nil) .nil)
  (.node (some 121) .nil .nil)) (.node (some 363) (.node (some 46) .nil .nil) (.node (some 366)
  .nil .nil))) (.node (some 423) (.node (some 410) (.node (some 133) (.node (some 387) .nil
  .nil) .nil) (.node (some 413) .nil .nil)) (.node (some 275) (.node (some 439) .nil .nil)
  (.node (some 139) .nil .nil)))) (.node (some 343) (.node (some 296) (.node (some 282) (.node
  (some 379) (.node (some 259) .nil .nil) .nil) (.node (some 285) .nil .nil)) (.node (some 113)
  (.node (some 349) .nil .nil) (.node (some 37) .nil .nil))) (.node (some 306) (.node (some 235)
  (.node (some 332) .nil .nil) (.node (some 238) .nil .nil)) (.node (some 403) (.node (some 309)
  .nil .nil) (.node (some 3) .nil .nil))))) (.node (some 1) (.node (some 279) (.node (some 232)
  (.node (some 149) (.node (some 315) (.node (some 195) .nil .nil) .nil) (.node (some 152) .nil
  .nil)) (.node (some 426) (.node (some 285) .nil .nil) (.node (some 429) .nil .nil))) (.node
  (some 242) (.node (some 439) (.node (some 268) .nil .nil) (.node (some 1) .nil .nil)) (.node
  (some 339) (.node (some 245) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 410) (.node
  (some 360) (.node (some 346) (.node (some 123) (.node (some 323) .nil .nil) .nil) (.node (some
  349) .nil .nil)) (.node (some 147) (.node (some 413) .nil .nil) (.node (some 75) .nil .nil)))
  (.node (some 370) (.node (some 299) (.node (some 396) .nil .nil) (.node (some 302) .nil .nil))
  (.node (some 165) (.node (some 373) .nil .nil) (.node (some 67) .nil .nil)))))) (.node (some
  335) (.node (some 399) (.node (some 247) (.node (some 129) (.node (some 164) (.node (some 283)
  (.node (some 163) .nil .nil) .nil) (.node (some 439) .nil .nil)) (.node (some 395) (.node
  (some 253) .nil .nil) (.node (some 398) .nil .nil))) (.node (some 42) (.node (some 122) (.node
  (some 236) (.node (some 419) .nil .nil) .nil) (.node (some 125) .nil .nil)) (.node (some 308)
  (.node (some 439) .nil .nil) (.node (some 137) .nil .nil)))) (.node (some 375) (.node (some
  328) (.node (some 314) (.node (some 411) (.node (some 291) .nil .nil) .nil) (.node (some 317)
  .nil .nil)) (.node (some 36) (.node (some 381) .nil .nil) (.node (some 0) .nil .nil))) (.node
  (some 338) (.node (some 267) (.node (some 364) .nil .nil) (.node (some 270) .nil .nil)) (.node
  (some 119) (.node (some 341) .nil .nil) (.node (some 35) .nil .nil))))) (.node (some 161)
  (.node (some 311) (.node (some 264) (.node (some 250) (.node (some 347) (.node (some 227) .nil
  .nil) .nil) (.node (some 253) .nil .nil)) (.node (some 45) (.node (some 317) .nil .nil) (.node
  (some 439) .nil .nil))) (.node (some 274) (.node (some 132) (.node (some 300) .nil .nil)
  (.node (some 135) .nil .nil)) (.node (some 371) (.node (some 277) .nil .nil) (.node (some 18)
  .nil .nil)))) (.node (some 119) (.node (some 393) (.node (some 378) (.node (some 0) (.node
  (some 355) .nil .nil) .nil) (.node (some 381) .nil .nil)) (.node (some 243) (.node (some 43)
  .nil .nil) (.node (some 40) .nil .nil))) (.node (some 402) (.node (some 331) (.node (some 427)
  .nil .nil) (.node (some 334) .nil .nil)) (.node (some 150) (.node (some 405) .nil .nil) (.node
  (some 99) .nil .nil))))))))) (.node (some 1) (.node (some 235) (.node (some 251) (.node (some
  283) (.node (some 347) (.node (some 1) (.node (some 109) (.node (some 414) (.node (some 1)
  (.node (some 111) .nil .nil) .nil) (.node (some 417) .nil .nil)) (.node (some 343) (.node
  (some 439) .nil .nil) (.node (some 346) .nil .nil))) (.node (some 404) (.node (some 390)
  (.node (some 37) (.node (some 367) .nil .nil) .nil) (.node (some 393) .nil .nil)) (.node (some
  255) (.node (some 16) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 323) (.node (some
  276) (.node (some 262) (.node (some 359) (.node (some 239) .nil .nil) .nil) (.node (some 265)
  .nil .nil)) (.node (some 1) (.node (some 329) .nil .nil) (.node (some 38) .nil .nil))) (.node
  (some 286) (.node (some 144) (.node (some 312) .nil .nil) (.node (some 147) .nil .nil)) (.node
  (some 383) (.node (some 289) .nil .nil) (.node (some 38) .nil .nil))))) (.node (some 411)
  (.node (some 259) (.node (some 141) (.node (some 129) (.node (some 295) (.node (some 175) .nil
  .nil) .nil) (.node (some 132) .nil .nil)) (.node (some 410) (.node (some 265) .nil .nil)
  (.node (some 410) .nil .nil))) (.node (some 1) (.node (some 112) (.node (some 248) (.node
  (some 431) .nil .nil) .nil) (.node (some 439) .nil .nil)) (.node (some 319) (.node (some 1)
  .nil .nil) (.node (some 149) .nil .nil)))) (.node (some 387) (.node (some 340) (.node (some
  326) (.node (some 423) (.node (some 303) .nil .nil) .nil) (.node (some 329) .nil .nil)) (.node
  (some 0) (.node (some 393) .nil .nil) (.node (some 55) .nil .nil))) (.node (some 350) (.node
  (some 279) (.node (some 376) .nil .nil) (.node (some 282) .nil .nil)) (.node (some 109) (.node
  (some 353) .nil .nil) (.node (some 47) .nil .nil)))))) (.node (some 315) (.node (some 379)
  (.node (some 0) (.node (some 33) (.node (some 1) (.node (some 263) (.node (some 143) .nil
  .nil) .nil) (.node (some 111) .nil .nil)) (.node (some 375) (.node (some 233) .nil .nil)
  (.node (some 378) .nil .nil))) (.node (some 435) (.node (some 422) (.node (some 145) (.node
  (some 399) .nil .nil) .nil) (.node (some 436) .nil .nil)) (.node (some 287) (.node (some 29)
  .nil .nil) (.node (some 151) .nil .nil)))) (.node (some 355) (.node (some 308) (.node (some
  295) (.node (some 391) (.node (some 271) .nil .nil) .nil) (.node (some 297) .nil .nil)) (.node
  (some 161) (.node (some 361) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 318) (.node
  (some 247) (.node (some 344) .nil .nil) (.node (some 250) .nil .nil)) (.node (some 415) (.node
  (some 321) .nil .nil) (.node (some 15) .nil .nil))))) (.node (some 127) (.node (some 291)
  (.node (some 244) (.node (some 1) (.node (some 328) (.node (some 207) .nil .nil) .nil) (.node
  (some 233) .nil .nil)) (.node (some 438) (.node (some 297) .nil .nil) (.node (some 1) .nil
  .nil))) (.node (some 254) (.node (some 36) (.node (some 280) .nil .nil) (.node (some 39) .nil
  .nil)) (.node (some 351) (.node (some 257) .nil .nil) (.node (some 20) .nil .nil)))) (.node
  (some 419) (.node (some 372) (.node (some 358) (.node (some 113) (.node (some 335) .nil .nil)
  .nil) (.node (some 361) .nil .nil)) (.node (some 1) (.node (some 436) .nil .nil) (.node (some
  87) .nil .nil))) (.node (some 382) (.node (some 311) (.node (some 408) .nil .nil) (.node (some
  314) .nil .nil)) (.node (some 130) (.node (some 385) .nil .nil) (.node (some 79) .nil
  .nil))))))) (.node (some 267) (.node (some 299) (.node (some 363) (.node (some 142) (.node
  (some 160) (.node (some 1) (.node (some 247) (.node (some 127) .nil .nil) .nil) (.node (some
  117) .nil .nil)) (.node (some 359) (.node (some 42) .nil .nil) (.node (some 362) .nil .nil)))
  (.node (some 420) (.node (some 406) (.node (some 129) (.node (some 383) .nil .nil) .nil)
  (.node (some 410) .nil .nil)) (.node (some 271) (.node (some 43) .nil .nil) (.node (some 135)
  .nil .nil)))) (.node (some 339) (.node (some 292) (.node (some 278) (.node (some 375) (.node
  (some 255) .nil .nil) .nil) (.node (some 282) .nil .nil)) (.node (some 109) (.node (some 345)
  .nil .nil) (.node (some 33) .nil .nil))) (.node (some 302) (.node (some 1) (.node (some 328)
  .nil .nil) (.node (some 234) .nil .nil)) (.node (some 399) (.node (some 305) .nil .nil) (.node
  (some 1) .nil .nil))))) (.node (some 438) (.node (some 275) (.node (some 439) (.node (some
  145) (.node (some 311) (.node (some 191) .nil .nil) .nil) (.node (some 148) .nil .nil)) (.node
  (some 423) (.node (some 282) .nil .nil) (.node (some 425) .nil .nil))) (.node (some 238)
  (.node (some 163) (.node (some 264) .nil .nil) (.node (some 166) .nil .nil)) (.node (some 335)
  (.node (some 241) .nil .nil) (.node (some 1) .nil .nil)))) (.node (some 403) (.node (some 356)
  (.node (some 342) (.node (some 119) (.node (some 319) .nil .nil) .nil) (.node (some 345) .nil
  .nil)) (.node (some 143) (.node (some 410) .nil .nil) (.node (some 71) .nil .nil))) (.node
  (some 366) (.node (some 295) (.node (some 393) .nil .nil) (.node (some 298) .nil .nil)) (.node
  (some 161) (.node (some 370) .nil .nil) (.node (some 63) .nil .nil)))))) (.node (some 331)
  (.node (some 395) (.node (some 243) (.node (some 1) (.node (some 160) (.node (some 279) (.node
  (some 159) .nil .nil) .nil) (.node (some 163) .nil .nil)) (.node (some 391) (.node (some 249)
  .nil .nil) (.node (some 394) .nil .nil))) (.node (some 38) (.node (some 118) (.node (some 232)
  (.node (some 415) .nil .nil) .nil) (.node (some 121) .nil .nil)) (.node (some 303) (.node
  (some 43) .nil .nil) (.node (some 133) .nil .nil)))) (.node (some 371) (.node (some 324)
  (.node (some 310) (.node (some 410) (.node (some 287) .nil .nil) .nil) (.node (some 313) .nil
  .nil)) (.node (some 1) (.node (some 377) .nil .nil) (.node (some 44) .nil .nil))) (.node (some
  334) (.node (some 263) (.node (some 360) .nil .nil) (.node (some 266) .nil .nil)) (.node (some
  1) (.node (some 337) .nil .nil) (.node (some 31) .nil .nil))))) (.node (some 1) (.node (some
  308) (.node (some 260) (.node (some 246) (.node (some 343) (.node (some 223) .nil .nil) .nil)
  (.node (some 249) .nil .nil)) (.node (some 41) (.node (some 313) .nil .nil) (.node (some 43)
  .nil .nil))) (.node (some 270) (.node (some 1) (.node (some 296) .nil .nil) (.node (some 131)
  .nil .nil)) (.node (some 367) (.node (some 273) .nil .nil) (.node (some 14) .nil .nil))))
  (.node (some 1) (.node (some 388) (.node (some 374) (.node (some 164) (.node (some 351) .nil
  .nil) .nil) (.node (some 377) .nil .nil)) (.node (some 239) (.node (some 39) .nil .nil) (.node
  (some 36) .nil .nil))) (.node (some 398) (.node (some 328) (.node (some 423) .nil .nil) (.node
  (some 330) .nil .nil)) (.node (some 146) (.node (some 401) .nil .nil) (.node (some 95) .nil
  .nil)))))))) (.node (some 243) (.node (some 259) (.node (some 291) (.node (some 355) (.node
  (some 134) (.node (some 1) (.node (some 422) (.node (some 239) (.node (some 119) .nil .nil)
  .nil) (.node (some 436) .nil .nil)) (.node (some 351) (.node (some 34) .nil .nil) (.node (some
  354) .nil .nil))) (.node (some 412) (.node (some 398) (.node (some 45) (.node (some 375) .nil
  .nil) .nil) (.node (some 401) .nil .nil)) (.node (some 263) (.node (some 35) .nil .nil) (.node
  (some 0) .nil .nil)))) (.node (some 331) (.node (some 284) (.node (some 270) (.node (some 367)
  (.node (some 247) .nil .nil) .nil) (.node (some 273) .nil .nil)) (.node (some 123) (.node
  (some 337) .nil .nil) (.node (some 46) .nil .nil))) (.node (some 295) (.node (some 152) (.node
  (some 320) .nil .nil) (.node (some 155) .nil .nil)) (.node (some 391) (.node (some 297) .nil
  .nil) (.node (some 46) .nil .nil))))) (.node (some 419) (.node (some 267) (.node (some 149)
  (.node (some 137) (.node (some 303) (.node (some 183) .nil .nil) .nil) (.node (some 141) .nil
  .nil)) (.node (some 415) (.node (some 273) .nil .nil) (.node (some 418) .nil .nil))) (.node
  (some 1) (.node (some 1) (.node (some 256) (.node (some 439) .nil .nil) .nil) (.node (some
  158) .nil .nil)) (.node (some 328) (.node (some 233) .nil .nil) (.node (some 439) .nil
  .nil)))) (.node (some 395) (.node (some 348) (.node (some 334) (.node (some 1) (.node (some
  311) .nil .nil) .nil) (.node (some 337) .nil .nil)) (.node (some 135) (.node (some 401) .nil
  .nil) (.node (some 63) .nil .nil))) (.node (some 358) (.node (some 287) (.node (some 384) .nil
  .nil) (.node (some 290) .nil .nil)) (.node (some 1) (.node (some 361) .nil .nil) (.node (some
  55) .nil .nil)))))) (.node (some 323) (.node (some 387) (.node (some 235) (.node (some 41)
  (.node (some 0) (.node (some 271) (.node (some 151) .nil .nil) .nil) (.node (some 1) .nil
  .nil)) (.node (some 383) (.node (some 241) .nil .nil) (.node (some 386) .nil .nil))) (.node
  (some 1) (.node (some 1) (.node (some 153) (.node (some 410) .nil .nil) .nil) (.node (some 1)
  .nil .nil)) (.node (some 295) (.node (some 35) .nil .nil) (.node (some 1) .nil .nil)))) (.node
  (some 363) (.node (some 316) (.node (some 302) (.node (some 399) (.node (some 279) .nil .nil)
  .nil) (.node (some 305) .nil .nil)) (.node (some 1) (.node (some 370) .nil .nil) (.node (some
  36) .nil .nil))) (.node (some 326) (.node (some 255) (.node (some 352) .nil .nil) (.node (some
  258) .nil .nil)) (.node (some 423) (.node (some 329) .nil .nil) (.node (some 23) .nil
  .nil))))) (.node (some 113) (.node (some 299) (.node (some 252) (.node (some 238) (.node (some
  335) (.node (some 215) .nil .nil) .nil) (.node (some 241) .nil .nil)) (.node (some 33) (.node
  (some 305) .nil .nil) (.node (some 35) .nil .nil))) (.node (some 262) (.node (some 44) (.node
  (some 288) .nil .nil) (.node (some 439) .nil .nil)) (.node (some 359) (.node (some 265) .nil
  .nil) (.node (some 28) .nil .nil)))) (.node (some 438) (.node (some 380) (.node (some 366)
  (.node (some 1) (.node (some 343) .nil .nil) .nil) (.node (some 370) .nil .nil)) (.node (some
  1) (.node (some 1) .nil .nil) (.node (some 439) .nil .nil))) (.node (some 390) (.node (some
  319) (.node (some 416) .nil .nil) (.node (some 323) .nil .nil)) (.node (some 138) (.node (some
  393) .nil .nil) (.node (some 87) .nil .nil))))))) (.node (some 275) (.node (some 308) (.node
  (some 371) (.node (some 150) (.node (some 0) (.node (some 122) (.node (some 255) (.node (some
  135) .nil .nil) .nil) (.node (some 125) .nil .nil)) (.node (some 367) (.node (some 1) .nil
  .nil) (.node (some 370) .nil .nil))) (.node (some 427) (.node (some 414) (.node (some 137)
  (.node (some 391) .nil .nil) .nil) (.node (some 417) .nil .nil)) (.node (some 279) (.node
  (some 21) .nil .nil) (.node (some 143) .nil .nil)))) (.node (some 347) (.node (some 300)
  (.node (some 286) (.node (some 383) (.node (some 263) .nil .nil) .nil) (.node (some 289) .nil
  .nil)) (.node (some 1) (.node (some 353) .nil .nil) (.node (some 41) .nil .nil))) (.node (some
  310) (.node (some 239) (.node (some 336) .nil .nil) (.node (some 242) .nil .nil)) (.node (some
  410) (.node (some 313) .nil .nil) (.node (some 7) .nil .nil))))) (.node (some 119) (.node
  (some 283) (.node (some 236) (.node (some 153) (.node (some 319) (.node (some 199) .nil .nil)
  .nil) (.node (some 156) .nil .nil)) (.node (some 430) (.node (some 289) .nil .nil) (.node
  (some 433) .nil .nil))) (.node (some 246) (.node (some 1) (.node (some 272) .nil .nil) (.node
  (some 1) .nil .nil)) (.node (some 343) (.node (some 249) .nil .nil) (.node (some 1) .nil
  .nil)))) (.node (some 411) (.node (some 364) (.node (some 350) (.node (some 127) (.node (some
  328) .nil .nil) .nil) (.node (some 353) .nil .nil)) (.node (some 151) (.node (some 417) .nil
  .nil) (.node (some 79) .nil .nil))) (.node (some 374) (.node (some 303) (.node (some 400) .nil
  .nil) (.node (some 306) .nil .nil)) (.node (some 1) (.node (some 377) .nil .nil) (.node (some
  71) .nil .nil)))))) (.node (some 339) (.node (some 403) (.node (some 251) (.node (some 133)
  (.node (some 0) (.node (some 287) (.node (some 167) .nil .nil) .nil) (.node (some 1) .nil
  .nil)) (.node (some 399) (.node (some 257) .nil .nil) (.node (some 402) .nil .nil))) (.node
  (some 46) (.node (some 126) (.node (some 240) (.node (some 423) .nil .nil) .nil) (.node (some
  0) .nil .nil)) (.node (some 311) (.node (some 1) .nil .nil) (.node (some 141) .nil .nil))))
  (.node (some 379) (.node (some 332) (.node (some 318) (.node (some 415) (.node (some 295) .nil
  .nil) .nil) (.node (some 321) .nil .nil)) (.node (some 40) (.node (some 385) .nil .nil) (.node
  (some 1) .nil .nil))) (.node (some 342) (.node (some 271) (.node (some 368) .nil .nil) (.node
  (some 274) .nil .nil)) (.node (some 123) (.node (some 345) .nil .nil) (.node (some 39) .nil
  .nil))))) (.node (some 165) (.node (some 315) (.node (some 268) (.node (some 254) (.node (some
  351) (.node (some 231) .nil .nil) .nil) (.node (some 257) .nil .nil)) (.node (some 1) (.node
  (some 321) .nil .nil) (.node (some 1) .nil .nil))) (.node (some 278) (.node (some 136) (.node
  (some 304) .nil .nil) (.node (some 139) .nil .nil)) (.node (some 375) (.node (some 282) .nil
  .nil) (.node (some 1) .nil .nil)))) (.node (some 123) (.node (some 396) (.node (some 382)
  (.node (some 1) (.node (some 359) .nil .nil) .nil) (.node (some 385) .nil .nil)) (.node (some
  247) (.node (some 439) .nil .nil) (.node (some 44) .nil .nil))) (.node (some 406) (.node (some
  335) (.node (some 431) .nil .nil) (.node (some 338) .nil .nil)) (.node (some 154) (.node (some
  410) .nil .nil) (.node (some 103) .nil .nil))))))))))))
-- END trie

set_option maxRecDepth 100000 in
theorem phiTr_ok : phiTr.holds 0 phiT = true := by decide +kernel

theorem phiT_length : phiT.length = progN := by decide +kernel

/-- `m` with its pc map read from the trie: the same map. -/
def mF : RMap := { keepW := keptW, keepL := keptL, φ := fun p => (phiTr.idx progN p).getD 440 }

theorem m_eq : m = mF := by
  show RMap.mk keptW keptL m.φ = _
  unfold mF
  congr 1
  funext p
  rw [Tr.idx_eq phiTr_ok phiT_length]
  rfl

/-! ## The named places -/

/-- Where each of vnode.lean's operations begins: the instruction
after its test in the chain (the last has none). -/
def goPc : List Nat := [3, 13, 20, 33, 48, 96, 109, 116, 129, 158, 168, 213, 223, 232]

/-- A named place, by its text and the map. -/
def namedOK (mm : RMap) (p : Nat) (ins : Instr) : Bool :=
  match ins with
  | .assign x (.lit j) =>
      (x == "op" && mm.φ p == 1 && decide (j < 14) && mm.φ (p + 1) == goPc.getD j 0) ||
      (x == "lk" && j == 0 && mm.φ p == 233 && mm.φ (p + 1) == 234) ||
      (x == "t_" && j == 0 && mm.φ p == 423 && mm.φ (p + 1) == 436)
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
theorem cls_chunk44 : (List.range' 4400 31).all cls = true := by cls_chunk

theorem cls_chunk_all (p : Nat) (hp : p < 4431) : cls p = true := by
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
  exact List.all_eq_true.1 cls_chunk44 p (hmem 4400 31 (by omega) (by omega))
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
  [(4, 213), (218, 253), (276, 276), (296, 493), (498, 538), (581, 581), (651, 651), (664, 664),
   (677, 677), (692, 692), (697, 697), (739, 739), (762, 762), (777, 777), (779, 779), (835,
   1042), (1047, 1082), (1105, 1105), (1125, 1322), (1327, 1367), (1410, 1410), (1480, 1480),
   (1493, 1493), (1506, 1506), (1521, 1521), (1526, 1526), (1568, 1568), (1591, 1591), (1606,
   1606), (1608, 1608), (1664, 1705), (1747, 1747), (1767, 1969), (1974, 2009), (2032, 2032),
   (2052, 2249), (2254, 2294), (2337, 2337), (2407, 2407), (2420, 2420), (2433, 2433), (2448,
   2448), (2453, 2453), (2495, 2495), (2518, 2518), (2533, 2533), (2535, 2535), (2591, 2791),
   (2879, 3087), (3092, 3127), (3150, 3150), (3170, 3367), (3372, 3412), (3455, 3455), (3525,
   3525), (3538, 3538), (3551, 3551), (3566, 3566), (3571, 3571), (3613, 3613), (3636, 3636),
   (3651, 3651), (3653, 3653), (3787, 3787), (3800, 3800), (3816, 3816), (3867, 3867), (3901,
   3901), (3930, 3949), (4051, 4051), (4064, 4064), (4080, 4080), (4131, 4131), (4169, 4169),
   (4199, 4199), (4272, 4272), (4285, 4285), (4298, 4298), (4313, 4313), (4318, 4318), (4360,
   4360), (4383, 4383), (4398, 4398), (4400, 4400)]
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
theorem hand_chunk44 : (List.range' 4400 31).all handAt = true := by hand_chunk

theorem hand_chunk_all (p : Nat) (hp : p < 4431) : handAt p = true := by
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
  exact List.all_eq_true.1 hand_chunk44 p (hmem 4400 31 (by omega) (by omega))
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
   (196, 196), (259, 294), (348, 348), (361, 361), (374, 374), (389, 389), (394, 394), (436,
   436), (459, 459), (474, 474), (476, 476), (544, 552), (568, 568), (581, 581), (651, 651),
   (664, 664), (677, 677), (692, 692), (697, 697), (739, 739), (762, 762), (777, 777), (779,
   779), (814, 819), (897, 897), (910, 910), (923, 923), (938, 938), (943, 943), (985, 985),
   (1008, 1008), (1023, 1023), (1025, 1025), (1088, 1123), (1177, 1177), (1190, 1190), (1203,
   1203), (1218, 1218), (1223, 1223), (1265, 1265), (1288, 1288), (1303, 1303), (1305, 1305),
   (1373, 1381), (1397, 1397), (1410, 1410), (1480, 1480), (1493, 1493), (1506, 1506), (1521,
   1521), (1526, 1526), (1568, 1568), (1591, 1591), (1606, 1606), (1608, 1608), (1643, 1648),
   (1711, 1721), (1747, 1747), (1824, 1824), (1837, 1837), (1850, 1850), (1865, 1865), (1870,
   1870), (1912, 1912), (1935, 1935), (1950, 1950), (1952, 1952), (2015, 2050), (2104, 2104),
   (2117, 2117), (2130, 2130), (2145, 2145), (2150, 2150), (2192, 2192), (2215, 2215), (2230,
   2230), (2232, 2232), (2300, 2308), (2324, 2324), (2337, 2337), (2407, 2407), (2420, 2420),
   (2433, 2433), (2448, 2448), (2453, 2453), (2495, 2495), (2518, 2518), (2533, 2533), (2535,
   2535), (2570, 2575), (2646, 2646), (2659, 2659), (2672, 2672), (2687, 2687), (2692, 2692),
   (2734, 2734), (2757, 2757), (2772, 2772), (2774, 2774), (2796, 2802), (2818, 2830), (2942,
   2942), (2955, 2955), (2968, 2968), (2983, 2983), (2988, 2988), (3030, 3030), (3053, 3053),
   (3068, 3068), (3070, 3070), (3133, 3168), (3222, 3222), (3235, 3235), (3248, 3248), (3263,
   3263), (3268, 3268), (3310, 3310), (3333, 3333), (3348, 3348), (3350, 3350), (3418, 3426),
   (3442, 3442), (3455, 3455), (3525, 3525), (3538, 3538), (3551, 3551), (3566, 3566), (3571,
   3571), (3613, 3613), (3636, 3636), (3651, 3651), (3653, 3653), (3688, 3694), (3710, 3715),
   (3731, 3736), (3752, 3757), (3773, 3829), (3867, 3867), (3901, 3901), (3923, 3928), (4051,
   4051), (4064, 4064), (4080, 4080), (4131, 4131), (4169, 4169), (4199, 4199), (4272, 4272),
   (4285, 4285), (4298, 4298), (4313, 4313), (4318, 4318), (4360, 4360), (4383, 4383), (4398,
   4398), (4400, 4400)]
def useR : List (Nat × Nat) :=
  [(68, 68), (81, 81), (94, 94), (109, 109), (114, 114), (156, 156), (179, 179), (194, 194),
   (196, 196), (262, 263), (276, 276), (348, 348), (361, 361), (374, 374), (389, 389), (394,
   394), (436, 436), (459, 459), (474, 474), (476, 476), (547, 552), (568, 568), (581, 581),
   (651, 651), (664, 664), (677, 677), (692, 692), (697, 697), (739, 739), (762, 762), (777,
   777), (779, 779), (815, 819), (897, 897), (910, 910), (923, 923), (938, 938), (943, 943),
   (985, 985), (1008, 1008), (1023, 1023), (1025, 1025), (1091, 1092), (1105, 1105), (1177,
   1177), (1190, 1190), (1203, 1203), (1218, 1218), (1223, 1223), (1265, 1265), (1288, 1288),
   (1303, 1303), (1305, 1305), (1376, 1381), (1397, 1397), (1410, 1410), (1480, 1480), (1493,
   1493), (1506, 1506), (1521, 1521), (1526, 1526), (1568, 1568), (1591, 1591), (1606, 1606),
   (1608, 1608), (1644, 1648), (1714, 1721), (1747, 1747), (1824, 1824), (1837, 1837), (1850,
   1850), (1865, 1865), (1870, 1870), (1912, 1912), (1935, 1935), (1950, 1950), (1952, 1952),
   (2018, 2019), (2032, 2032), (2104, 2104), (2117, 2117), (2130, 2130), (2145, 2145), (2150,
   2150), (2192, 2192), (2215, 2215), (2230, 2230), (2232, 2232), (2303, 2308), (2324, 2324),
   (2337, 2337), (2407, 2407), (2420, 2420), (2433, 2433), (2448, 2448), (2453, 2453), (2495,
   2495), (2518, 2518), (2533, 2533), (2535, 2535), (2571, 2575), (2646, 2646), (2659, 2659),
   (2672, 2672), (2687, 2687), (2692, 2692), (2734, 2734), (2757, 2757), (2772, 2772), (2774,
   2774), (2942, 2942), (2955, 2955), (2968, 2968), (2983, 2983), (2988, 2988), (3030, 3030),
   (3053, 3053), (3068, 3068), (3070, 3070), (3136, 3137), (3150, 3150), (3222, 3222), (3235,
   3235), (3248, 3248), (3263, 3263), (3268, 3268), (3310, 3310), (3333, 3333), (3348, 3348),
   (3350, 3350), (3421, 3426), (3442, 3442), (3455, 3455), (3525, 3525), (3538, 3538), (3551,
   3551), (3566, 3566), (3571, 3571), (3613, 3613), (3636, 3636), (3651, 3651), (3653, 3653),
   (3689, 3694), (3710, 3715), (3731, 3736), (3752, 3757), (3773, 3829), (3867, 3867), (3901,
   3901), (4051, 4051), (4064, 4064), (4080, 4080), (4131, 4131), (4169, 4169), (4199, 4199),
   (4272, 4272), (4285, 4285), (4298, 4298), (4313, 4313), (4318, 4318), (4360, 4360), (4383,
   4383), (4398, 4398), (4400, 4400)]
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
theorem cv_chunk44 : (List.range' 4400 31).all cvAt = true := by cv_chunk

theorem cv_chunk_all (p : Nat) (hp : p < 4431) : cvAt p = true := by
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
  exact List.all_eq_true.1 cv_chunk44 p (hmem 4400 31 (by omega) (by omega))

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
theorem use_chunk44 : (List.range' 4400 31).all useAt = true := by use_chunk

theorem use_chunk_all (p : Nat) (hp : p < 4431) : useAt p = true := by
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
  exact List.all_eq_true.1 use_chunk44 p (hmem 4400 31 (by omega) (by omega))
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
   (196, 196), (276, 276), (348, 348), (361, 361), (374, 374), (389, 389), (394, 394), (436,
   436), (459, 459), (474, 474), (476, 476), (581, 581), (651, 651), (664, 664), (677, 677),
   (692, 692), (697, 697), (739, 739), (762, 762), (777, 777), (779, 779), (897, 897), (910,
   910), (923, 923), (938, 938), (943, 943), (985, 985), (1008, 1008), (1023, 1023), (1025,
   1025), (1105, 1105), (1177, 1177), (1190, 1190), (1203, 1203), (1218, 1218), (1223, 1223),
   (1265, 1265), (1288, 1288), (1303, 1303), (1305, 1305), (1410, 1410), (1480, 1480), (1493,
   1493), (1506, 1506), (1521, 1521), (1526, 1526), (1568, 1568), (1591, 1591), (1606, 1606),
   (1608, 1608), (1747, 1747), (1824, 1824), (1837, 1837), (1850, 1850), (1865, 1865), (1870,
   1870), (1912, 1912), (1935, 1935), (1950, 1950), (1952, 1952), (2032, 2032), (2104, 2104),
   (2117, 2117), (2130, 2130), (2145, 2145), (2150, 2150), (2192, 2192), (2215, 2215), (2230,
   2230), (2232, 2232), (2337, 2337), (2407, 2407), (2420, 2420), (2433, 2433), (2448, 2448),
   (2453, 2453), (2495, 2495), (2518, 2518), (2533, 2533), (2535, 2535), (2646, 2646), (2659,
   2659), (2672, 2672), (2687, 2687), (2692, 2692), (2734, 2734), (2757, 2757), (2772, 2772),
   (2774, 2774), (2942, 2942), (2955, 2955), (2968, 2968), (2983, 2983), (2988, 2988), (3030,
   3030), (3053, 3053), (3068, 3068), (3070, 3070), (3150, 3150), (3222, 3222), (3235, 3235),
   (3248, 3248), (3263, 3263), (3268, 3268), (3310, 3310), (3333, 3333), (3348, 3348), (3350,
   3350), (3455, 3455), (3525, 3525), (3538, 3538), (3551, 3551), (3566, 3566), (3571, 3571),
   (3613, 3613), (3636, 3636), (3651, 3651), (3653, 3653), (3787, 3787), (3800, 3800), (3816,
   3816), (3867, 3867), (3901, 3901), (3966, 3971), (4051, 4051), (4064, 4064), (4080, 4080),
   (4131, 4131), (4169, 4169), (4199, 4199), (4272, 4272), (4285, 4285), (4298, 4298), (4313,
   4313), (4318, 4318), (4360, 4360), (4383, 4383), (4398, 4398), (4400, 4400)]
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
theorem cwd_chunk44 : (List.range' 4400 31).all cwdAt = true := by cwd_chunk

theorem cwd_chunk_all (p : Nat) (hp : p < 4431) : cwdAt p = true := by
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
  exact List.all_eq_true.1 cwd_chunk44 p (hmem 4400 31 (by omega) (by omega))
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
