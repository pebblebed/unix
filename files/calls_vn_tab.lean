-- Copyright 2026 Pebblebed Management Company, LLC.
import files.calls_vn
import model.Sim
import model.Trie

/-!
# files/calls_vn_tab.lean

The joined program of files/calls_vn.lean and its pc map onto
files/vnode.lean's program, as literals, and the checks of them the
kernel runs (PLAN.md, grain c22; files/calls_fd_tab.lean is the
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
      .br .tt 3031,   -- 0
      .choose "again" (.lit 2),   -- 1
      .br (.ne (.var "again") (.lit 0)) 2592,   -- 2
      .br (.and (.eq (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 2590,   -- 3
      .choose "dirfd" (.lit 18446744073709551616),   -- 4
      .choose "atflags" (.lit 18446744073709551616),   -- 5
      .choose "mode" (.lit 18446744073709551616),   -- 6
      .choose "flags" (.lit 18446744073709551616),   -- 7
      .choose "n" (.lit 18446744073709551616),   -- 8
      .choose "kind" (.lit 3),   -- 9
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
      .jmp 2589,   -- 834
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
      .jmp 2589,   -- 1663
      .choose "ce" (.lit 2),   -- 1664
      .br (.ne (.var "ce") (.lit 0)) 1766,   -- 1665
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1669,   -- 1666
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1667
      .jmp 1765,   -- 1668
      .assign "op" (.lit 7),   -- 1669
      .br (.eq (.var "hf") (.lit 0)) 1681,   -- 1670
      .choose "mf" (.lit 3),   -- 1671
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1672
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1673
      .br (.ne (.var "e") (.lit 0)) 1680,   -- 1674
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1675
      .br (.eq (.var "ok") (.var "e")) 1679,   -- 1676
      .assign "hf" (.var "mf"),   -- 1677
      .jmp 1679,   -- 1678
      .jmp 1680,   -- 1679
      .jmp 1681,   -- 1680
      .assign "h_" (.lit 0),   -- 1681
      .assign "h_" (.lit 0),   -- 1682
      .assign "h_" (.lit 0),   -- 1683
      .assign "op" (.lit 6),   -- 1684
      .br (.ne (.var "hf") (.lit 0)) 1690,   -- 1685
      .assign "f" (.var "hf"),   -- 1686
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1687
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1688
      .jmp 1690,   -- 1689
      .assign "h_" (.lit 0),   -- 1690
      .assign "h_" (.lit 0),   -- 1691
      .assign "h_" (.lit 0),   -- 1692
      .assign "cf" (.var "hf"),   -- 1693
      .br (.eq (.var "cf") (.sym "NULL" 0)) 1697,   -- 1694
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1695
      .jmp 1765,   -- 1696
      .assign "op" (.lit 9),   -- 1697
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 1706,   -- 1698
      .assign "f" (.var "hf"),   -- 1699
      .load "x" (Ref.at "fv" (.var "f")),   -- 1700
      .br (.ne (.var "x") (.sym "NULL" 0)) 1704,   -- 1701
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1702
      .jmp 1704,   -- 1703
      .assign "hv" (.var "x"),   -- 1704
      .jmp 1706,   -- 1705
      .assign "h_" (.lit 0),   -- 1706
      .assign "h_" (.lit 0),   -- 1707
      .assign "h_" (.lit 0),   -- 1708
      .assign "cv" (.var "hv"),   -- 1709
      .br (.eq (.var "cv") (.sym "NULL" 0)) 1713,   -- 1710
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1711
      .jmp 1734,   -- 1712
      .choose "cr" (.lit 18446744073709551616),   -- 1713
      .br (.eq (.var "cr") (.sym "ERR(EINVAL)" 18446744073709551594)) 1717,   -- 1714
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1715
      .jmp 1717,   -- 1716
      .assign "op" (.lit 3),   -- 1717
      .br (.ne (.var "hv") (.lit 0)) 1731,   -- 1718
      .assign "v" (.var "hv"),   -- 1719
      .assign "hv" (.lit 0),   -- 1720
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 1721
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1722
      .br (.ne (.var "sn") (.var "ov")) 1727,   -- 1723
      .assign "ov" (.var "sn"),   -- 1724
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1725
      .jmp 1723,   -- 1726
      .br (.eq (.var "ov") (.lit 1)) 1730,   -- 1727
      .prim "vnode_release(v)",   -- 1728
      .jmp 1730,   -- 1729
      .jmp 1731,   -- 1730
      .assign "h_" (.lit 0),   -- 1731
      .assign "h_" (.lit 0),   -- 1732
      .assign "h_" (.lit 0),   -- 1733
      .assign "op" (.lit 8),   -- 1734
      .br (.ne (.var "hf") (.lit 0)) 1762,   -- 1735
      .assign "f" (.var "hf"),   -- 1736
      .assign "hf" (.lit 0),   -- 1737
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 1738
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1739
      .br (.ne (.var "sn") (.var "ov")) 1744,   -- 1740
      .assign "ov" (.var "sn"),   -- 1741
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1742
      .jmp 1740,   -- 1743
      .br (.ne (.var "ov") (.lit 1)) 1747,   -- 1744
      .jmp 1761,   -- 1745
      .jmp 1747,   -- 1746
      .prim "file_release(f)",   -- 1747
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 1748
      .br (.ne (.var "x") (.sym "NULL" 0)) 1760,   -- 1749
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 1750
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1751
      .br (.ne (.var "sn") (.var "ov")) 1756,   -- 1752
      .assign "ov" (.var "sn"),   -- 1753
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1754
      .jmp 1752,   -- 1755
      .br (.eq (.var "ov") (.lit 1)) 1759,   -- 1756
      .prim "vnode_release(x)",   -- 1757
      .jmp 1759,   -- 1758
      .jmp 1760,   -- 1759
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 1760
      .jmp 1762,   -- 1761
      .assign "h_" (.lit 0),   -- 1762
      .assign "h_" (.lit 0),   -- 1763
      .assign "h_" (.lit 0),   -- 1764
      .jmp 2589,   -- 1765
      .choose "ce" (.lit 2),   -- 1766
      .br (.ne (.var "ce") (.lit 0)) 2051,   -- 1767
      .choose "a" (.lit 2),   -- 1768
      .br (.eq (.var "a") (.lit 0)) 1772,   -- 1769
      .assign "cr" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 1770
      .jmp 2050,   -- 1771
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 1973,   -- 1772
      .assign "op" (.lit 13),   -- 1773
      .assign "ls" (.var "hv"),   -- 1774
      .assign "lk" (.lit 0),   -- 1775
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 1791,   -- 1776
      .choose "root" (.lit 4),   -- 1777
      .br (.ne (.var "root") (.lit 0)) 1781,   -- 1778
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1779
      .jmp 1781,   -- 1780
      .br (.ne (.var "root") (.sym "NULL" 0)) 1790,   -- 1781
      .br (.ne (.var "ls") (.sym "NULL" 0)) 1786,   -- 1782
      .assign "start" (.var "ls"),   -- 1783
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1784
      .jmp 1789,   -- 1785
      .choose "start" (.lit 3),   -- 1786
      .assign "start" (.add (.var "start") (.lit 1)),   -- 1787
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1788
      .jmp 1790,   -- 1789
      .jmp 1801,   -- 1790
      .choose "m" (.lit 3),   -- 1791
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1792
      .br (.ne (.var "x") (.sym "NULL" 0)) 1796,   -- 1793
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1794
      .jmp 1796,   -- 1795
      .assign "root" (.var "x"),   -- 1796
      .br (.ne (.var "root") (.sym "NULL" 0)) 1801,   -- 1797
      .assign "start" (.var "root"),   -- 1798
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 1799
      .jmp 1801,   -- 1800
      .br (.ne (.var "root") (.sym "NULL" 0)) 1964,   -- 1801
      .assign "cur" (.var "start"),   -- 1802
      .choose "wk" (.lit 2),   -- 1803
      .br (.ne (.var "wk") (.lit 0)) 1817,   -- 1804
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1805
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1806
      .br (.ne (.var "sn") (.var "ov")) 1811,   -- 1807
      .assign "ov" (.var "sn"),   -- 1808
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1809
      .jmp 1807,   -- 1810
      .br (.eq (.var "ov") (.lit 1)) 1814,   -- 1811
      .prim "vnode_release(cur)",   -- 1812
      .jmp 1814,   -- 1813
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 1814
      .assign "cur" (.var "root"),   -- 1815
      .jmp 1817,   -- 1816
      .br .tt 1954,   -- 1817
      .choose "wk" (.lit 5),   -- 1818
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 1824,   -- 1819
      .assign "w" (.var "cur"),   -- 1820
      .assign "r" (.lit 0),   -- 1821
      .jmp 1954,   -- 1822
      .jmp 1824,   -- 1823
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 1837,   -- 1824
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1825
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1826
      .br (.ne (.var "sn") (.var "ov")) 1831,   -- 1827
      .assign "ov" (.var "sn"),   -- 1828
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1829
      .jmp 1827,   -- 1830
      .br (.eq (.var "ov") (.lit 1)) 1834,   -- 1831
      .prim "vnode_release(cur)",   -- 1832
      .jmp 1834,   -- 1833
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 1834
      .jmp 1954,   -- 1835
      .jmp 1837,   -- 1836
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 1850,   -- 1837
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 1838
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1839
      .br (.ne (.var "sn") (.var "ov")) 1844,   -- 1840
      .assign "ov" (.var "sn"),   -- 1841
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1842
      .jmp 1840,   -- 1843
      .br (.eq (.var "ov") (.lit 1)) 1847,   -- 1844
      .prim "vnode_release(cur)",   -- 1845
      .jmp 1847,   -- 1846
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1847
      .jmp 1954,   -- 1848
      .jmp 1850,   -- 1849
      .assign "dir" (.var "cur"),   -- 1850
      .choose "sk" (.lit 4),   -- 1851
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 1865,   -- 1852
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1853
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1854
      .br (.ne (.var "sn") (.var "ov")) 1859,   -- 1855
      .assign "ov" (.var "sn"),   -- 1856
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1857
      .jmp 1855,   -- 1858
      .br (.eq (.var "ov") (.lit 1)) 1862,   -- 1859
      .prim "vnode_release(dir)",   -- 1860
      .jmp 1862,   -- 1861
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1862
      .jmp 1932,   -- 1863
      .jmp 1865,   -- 1864
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 1870,   -- 1865
      .assign "w" (.var "dir"),   -- 1866
      .assign "r" (.lit 0),   -- 1867
      .jmp 1932,   -- 1868
      .jmp 1870,   -- 1869
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 1894,   -- 1870
      .choose "m" (.lit 3),   -- 1871
      .br (.ne (.var "m") (.sym "NULL" 0)) 1893,   -- 1872
      .load "x" (Ref.at "mcov" (.var "m")),   -- 1873
      .br (.ne (.var "x") (.sym "NULL" 0)) 1877,   -- 1874
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1875
      .jmp 1877,   -- 1876
      .assign "c" (.var "x"),   -- 1877
      .br (.ne (.var "c") (.sym "NULL" 0)) 1891,   -- 1878
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1879
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1880
      .br (.ne (.var "sn") (.var "ov")) 1885,   -- 1881
      .assign "ov" (.var "sn"),   -- 1882
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1883
      .jmp 1881,   -- 1884
      .br (.eq (.var "ov") (.lit 1)) 1888,   -- 1885
      .prim "vnode_release(dir)",   -- 1886
      .jmp 1888,   -- 1887
      .assign "dir" (.var "c"),   -- 1888
      .choose "m" (.lit 3),   -- 1889
      .jmp 1892,   -- 1890
      .assign "m" (.sym "NULL" 0),   -- 1891
      .jmp 1872,   -- 1892
      .jmp 1894,   -- 1893
      .choose "w" (.lit 4),   -- 1894
      .br (.ne (.var "w") (.lit 0)) 1899,   -- 1895
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 1896
      .assign "r" (.lit 0),   -- 1897
      .jmp 1900,   -- 1898
      .assign "r" (.lit 1),   -- 1899
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 1900
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1901
      .br (.ne (.var "sn") (.var "ov")) 1906,   -- 1902
      .assign "ov" (.var "sn"),   -- 1903
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1904
      .jmp 1902,   -- 1905
      .br (.eq (.var "ov") (.lit 1)) 1909,   -- 1906
      .prim "vnode_release(dir)",   -- 1907
      .jmp 1909,   -- 1908
      .br (.ne (.var "r") (.lit 0)) 1912,   -- 1909
      .jmp 1932,   -- 1910
      .jmp 1912,   -- 1911
      .choose "m" (.lit 3),   -- 1912
      .br (.ne (.var "m") (.sym "NULL" 0)) 1932,   -- 1913
      .load "x" (Ref.at "mroot" (.var "m")),   -- 1914
      .br (.ne (.var "x") (.sym "NULL" 0)) 1918,   -- 1915
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 1916
      .jmp 1918,   -- 1917
      .assign "c" (.var "x"),   -- 1918
      .br (.ne (.var "c") (.sym "NULL" 0)) 1931,   -- 1919
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1920
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1921
      .br (.ne (.var "sn") (.var "ov")) 1926,   -- 1922
      .assign "ov" (.var "sn"),   -- 1923
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1924
      .jmp 1922,   -- 1925
      .br (.eq (.var "ov") (.lit 1)) 1929,   -- 1926
      .prim "vnode_release(w)",   -- 1927
      .jmp 1929,   -- 1928
      .assign "w" (.var "c"),   -- 1929
      .jmp 1931,   -- 1930
      .jmp 1932,   -- 1931
      .br (.ne (.var "r") (.lit 0)) 1935,   -- 1932
      .jmp 1954,   -- 1933
      .jmp 1935,   -- 1934
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 1952,   -- 1935
      .choose "nd" (.lit 2),   -- 1936
      .br (.ne (.var "nd") (.lit 0)) 1950,   -- 1937
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 1938
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1939
      .br (.ne (.var "sn") (.var "ov")) 1944,   -- 1940
      .assign "ov" (.var "sn"),   -- 1941
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1942
      .jmp 1940,   -- 1943
      .br (.eq (.var "ov") (.lit 1)) 1947,   -- 1944
      .prim "vnode_release(w)",   -- 1945
      .jmp 1947,   -- 1946
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 1947
      .jmp 1954,   -- 1948
      .jmp 1951,   -- 1949
      .jmp 1954,   -- 1950
      .jmp 1952,   -- 1951
      .assign "cur" (.var "w"),   -- 1952
      .jmp 1817,   -- 1953
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 1954
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1955
      .br (.ne (.var "sn") (.var "ov")) 1960,   -- 1956
      .assign "ov" (.var "sn"),   -- 1957
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 1958
      .jmp 1956,   -- 1959
      .br (.eq (.var "ov") (.lit 1)) 1963,   -- 1960
      .prim "vnode_release(root)",   -- 1961
      .jmp 1963,   -- 1962
      .jmp 1965,   -- 1963
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 1964
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 1965
      .assign "t_" (.lit 0),   -- 1966
      .br (.eq (.var "r") (.lit 0)) 1970,   -- 1967
      .assign "hv" (.var "w"),   -- 1968
      .jmp 1970,   -- 1969
      .assign "h_" (.lit 0),   -- 1970
      .assign "h_" (.lit 0),   -- 1971
      .jmp 2050,   -- 1972
      .assign "op" (.lit 7),   -- 1973
      .br (.eq (.var "hf") (.lit 0)) 1985,   -- 1974
      .choose "mf" (.lit 3),   -- 1975
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 1976
      .load "e" (Ref.at "fext" (.var "mf")),   -- 1977
      .br (.ne (.var "e") (.lit 0)) 1984,   -- 1978
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 1979
      .br (.eq (.var "ok") (.var "e")) 1983,   -- 1980
      .assign "hf" (.var "mf"),   -- 1981
      .jmp 1983,   -- 1982
      .jmp 1984,   -- 1983
      .jmp 1985,   -- 1984
      .assign "h_" (.lit 0),   -- 1985
      .assign "h_" (.lit 0),   -- 1986
      .assign "h_" (.lit 0),   -- 1987
      .assign "op" (.lit 6),   -- 1988
      .br (.ne (.var "hf") (.lit 0)) 1994,   -- 1989
      .assign "f" (.var "hf"),   -- 1990
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 1991
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 1992
      .jmp 1994,   -- 1993
      .assign "h_" (.lit 0),   -- 1994
      .assign "h_" (.lit 0),   -- 1995
      .assign "h_" (.lit 0),   -- 1996
      .assign "cf" (.var "hf"),   -- 1997
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2001,   -- 1998
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 1999
      .jmp 2050,   -- 2000
      .assign "op" (.lit 9),   -- 2001
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2010,   -- 2002
      .assign "f" (.var "hf"),   -- 2003
      .load "x" (Ref.at "fv" (.var "f")),   -- 2004
      .br (.ne (.var "x") (.sym "NULL" 0)) 2008,   -- 2005
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2006
      .jmp 2008,   -- 2007
      .assign "hv" (.var "x"),   -- 2008
      .jmp 2010,   -- 2009
      .assign "h_" (.lit 0),   -- 2010
      .assign "h_" (.lit 0),   -- 2011
      .assign "h_" (.lit 0),   -- 2012
      .assign "cv" (.var "hv"),   -- 2013
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2017,   -- 2014
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2015
      .jmp 2019,   -- 2016
      .assign "cr" (.lit 0),   -- 2017
      .assign "g_" (.lit 0),   -- 2018
      .assign "op" (.lit 8),   -- 2019
      .br (.ne (.var "hf") (.lit 0)) 2047,   -- 2020
      .assign "f" (.var "hf"),   -- 2021
      .assign "hf" (.lit 0),   -- 2022
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2023
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2024
      .br (.ne (.var "sn") (.var "ov")) 2029,   -- 2025
      .assign "ov" (.var "sn"),   -- 2026
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2027
      .jmp 2025,   -- 2028
      .br (.ne (.var "ov") (.lit 1)) 2032,   -- 2029
      .jmp 2046,   -- 2030
      .jmp 2032,   -- 2031
      .prim "file_release(f)",   -- 2032
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2033
      .br (.ne (.var "x") (.sym "NULL" 0)) 2045,   -- 2034
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2035
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2036
      .br (.ne (.var "sn") (.var "ov")) 2041,   -- 2037
      .assign "ov" (.var "sn"),   -- 2038
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2039
      .jmp 2037,   -- 2040
      .br (.eq (.var "ov") (.lit 1)) 2044,   -- 2041
      .prim "vnode_release(x)",   -- 2042
      .jmp 2044,   -- 2043
      .jmp 2045,   -- 2044
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2045
      .jmp 2047,   -- 2046
      .assign "h_" (.lit 0),   -- 2047
      .assign "h_" (.lit 0),   -- 2048
      .assign "h_" (.lit 0),   -- 2049
      .jmp 2568,   -- 2050
      .choose "b" (.lit 2),   -- 2051
      .br (.ne (.var "b") (.lit 0)) 2253,   -- 2052
      .assign "op" (.lit 13),   -- 2053
      .assign "ls" (.var "hv"),   -- 2054
      .assign "lk" (.lit 0),   -- 2055
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2071,   -- 2056
      .choose "root" (.lit 4),   -- 2057
      .br (.ne (.var "root") (.lit 0)) 2061,   -- 2058
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2059
      .jmp 2061,   -- 2060
      .br (.ne (.var "root") (.sym "NULL" 0)) 2070,   -- 2061
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2066,   -- 2062
      .assign "start" (.var "ls"),   -- 2063
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2064
      .jmp 2069,   -- 2065
      .choose "start" (.lit 3),   -- 2066
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2067
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2068
      .jmp 2070,   -- 2069
      .jmp 2081,   -- 2070
      .choose "m" (.lit 3),   -- 2071
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2072
      .br (.ne (.var "x") (.sym "NULL" 0)) 2076,   -- 2073
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2074
      .jmp 2076,   -- 2075
      .assign "root" (.var "x"),   -- 2076
      .br (.ne (.var "root") (.sym "NULL" 0)) 2081,   -- 2077
      .assign "start" (.var "root"),   -- 2078
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2079
      .jmp 2081,   -- 2080
      .br (.ne (.var "root") (.sym "NULL" 0)) 2244,   -- 2081
      .assign "cur" (.var "start"),   -- 2082
      .choose "wk" (.lit 2),   -- 2083
      .br (.ne (.var "wk") (.lit 0)) 2097,   -- 2084
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2085
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2086
      .br (.ne (.var "sn") (.var "ov")) 2091,   -- 2087
      .assign "ov" (.var "sn"),   -- 2088
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2089
      .jmp 2087,   -- 2090
      .br (.eq (.var "ov") (.lit 1)) 2094,   -- 2091
      .prim "vnode_release(cur)",   -- 2092
      .jmp 2094,   -- 2093
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2094
      .assign "cur" (.var "root"),   -- 2095
      .jmp 2097,   -- 2096
      .br .tt 2234,   -- 2097
      .choose "wk" (.lit 5),   -- 2098
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2104,   -- 2099
      .assign "w" (.var "cur"),   -- 2100
      .assign "r" (.lit 0),   -- 2101
      .jmp 2234,   -- 2102
      .jmp 2104,   -- 2103
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2117,   -- 2104
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2105
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2106
      .br (.ne (.var "sn") (.var "ov")) 2111,   -- 2107
      .assign "ov" (.var "sn"),   -- 2108
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2109
      .jmp 2107,   -- 2110
      .br (.eq (.var "ov") (.lit 1)) 2114,   -- 2111
      .prim "vnode_release(cur)",   -- 2112
      .jmp 2114,   -- 2113
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2114
      .jmp 2234,   -- 2115
      .jmp 2117,   -- 2116
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2130,   -- 2117
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2118
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2119
      .br (.ne (.var "sn") (.var "ov")) 2124,   -- 2120
      .assign "ov" (.var "sn"),   -- 2121
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2122
      .jmp 2120,   -- 2123
      .br (.eq (.var "ov") (.lit 1)) 2127,   -- 2124
      .prim "vnode_release(cur)",   -- 2125
      .jmp 2127,   -- 2126
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2127
      .jmp 2234,   -- 2128
      .jmp 2130,   -- 2129
      .assign "dir" (.var "cur"),   -- 2130
      .choose "sk" (.lit 4),   -- 2131
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2145,   -- 2132
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2133
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2134
      .br (.ne (.var "sn") (.var "ov")) 2139,   -- 2135
      .assign "ov" (.var "sn"),   -- 2136
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2137
      .jmp 2135,   -- 2138
      .br (.eq (.var "ov") (.lit 1)) 2142,   -- 2139
      .prim "vnode_release(dir)",   -- 2140
      .jmp 2142,   -- 2141
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2142
      .jmp 2212,   -- 2143
      .jmp 2145,   -- 2144
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2150,   -- 2145
      .assign "w" (.var "dir"),   -- 2146
      .assign "r" (.lit 0),   -- 2147
      .jmp 2212,   -- 2148
      .jmp 2150,   -- 2149
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2174,   -- 2150
      .choose "m" (.lit 3),   -- 2151
      .br (.ne (.var "m") (.sym "NULL" 0)) 2173,   -- 2152
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2153
      .br (.ne (.var "x") (.sym "NULL" 0)) 2157,   -- 2154
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2155
      .jmp 2157,   -- 2156
      .assign "c" (.var "x"),   -- 2157
      .br (.ne (.var "c") (.sym "NULL" 0)) 2171,   -- 2158
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2159
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2160
      .br (.ne (.var "sn") (.var "ov")) 2165,   -- 2161
      .assign "ov" (.var "sn"),   -- 2162
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2163
      .jmp 2161,   -- 2164
      .br (.eq (.var "ov") (.lit 1)) 2168,   -- 2165
      .prim "vnode_release(dir)",   -- 2166
      .jmp 2168,   -- 2167
      .assign "dir" (.var "c"),   -- 2168
      .choose "m" (.lit 3),   -- 2169
      .jmp 2172,   -- 2170
      .assign "m" (.sym "NULL" 0),   -- 2171
      .jmp 2152,   -- 2172
      .jmp 2174,   -- 2173
      .choose "w" (.lit 4),   -- 2174
      .br (.ne (.var "w") (.lit 0)) 2179,   -- 2175
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2176
      .assign "r" (.lit 0),   -- 2177
      .jmp 2180,   -- 2178
      .assign "r" (.lit 1),   -- 2179
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2180
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2181
      .br (.ne (.var "sn") (.var "ov")) 2186,   -- 2182
      .assign "ov" (.var "sn"),   -- 2183
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2184
      .jmp 2182,   -- 2185
      .br (.eq (.var "ov") (.lit 1)) 2189,   -- 2186
      .prim "vnode_release(dir)",   -- 2187
      .jmp 2189,   -- 2188
      .br (.ne (.var "r") (.lit 0)) 2192,   -- 2189
      .jmp 2212,   -- 2190
      .jmp 2192,   -- 2191
      .choose "m" (.lit 3),   -- 2192
      .br (.ne (.var "m") (.sym "NULL" 0)) 2212,   -- 2193
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2194
      .br (.ne (.var "x") (.sym "NULL" 0)) 2198,   -- 2195
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2196
      .jmp 2198,   -- 2197
      .assign "c" (.var "x"),   -- 2198
      .br (.ne (.var "c") (.sym "NULL" 0)) 2211,   -- 2199
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2200
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2201
      .br (.ne (.var "sn") (.var "ov")) 2206,   -- 2202
      .assign "ov" (.var "sn"),   -- 2203
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2204
      .jmp 2202,   -- 2205
      .br (.eq (.var "ov") (.lit 1)) 2209,   -- 2206
      .prim "vnode_release(w)",   -- 2207
      .jmp 2209,   -- 2208
      .assign "w" (.var "c"),   -- 2209
      .jmp 2211,   -- 2210
      .jmp 2212,   -- 2211
      .br (.ne (.var "r") (.lit 0)) 2215,   -- 2212
      .jmp 2234,   -- 2213
      .jmp 2215,   -- 2214
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 2232,   -- 2215
      .choose "nd" (.lit 2),   -- 2216
      .br (.ne (.var "nd") (.lit 0)) 2230,   -- 2217
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2218
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2219
      .br (.ne (.var "sn") (.var "ov")) 2224,   -- 2220
      .assign "ov" (.var "sn"),   -- 2221
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2222
      .jmp 2220,   -- 2223
      .br (.eq (.var "ov") (.lit 1)) 2227,   -- 2224
      .prim "vnode_release(w)",   -- 2225
      .jmp 2227,   -- 2226
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2227
      .jmp 2234,   -- 2228
      .jmp 2231,   -- 2229
      .jmp 2234,   -- 2230
      .jmp 2232,   -- 2231
      .assign "cur" (.var "w"),   -- 2232
      .jmp 2097,   -- 2233
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2234
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2235
      .br (.ne (.var "sn") (.var "ov")) 2240,   -- 2236
      .assign "ov" (.var "sn"),   -- 2237
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2238
      .jmp 2236,   -- 2239
      .br (.eq (.var "ov") (.lit 1)) 2243,   -- 2240
      .prim "vnode_release(root)",   -- 2241
      .jmp 2243,   -- 2242
      .jmp 2245,   -- 2243
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2244
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2245
      .assign "t_" (.lit 0),   -- 2246
      .br (.eq (.var "r") (.lit 0)) 2250,   -- 2247
      .assign "hv" (.var "w"),   -- 2248
      .jmp 2250,   -- 2249
      .assign "h_" (.lit 0),   -- 2250
      .assign "h_" (.lit 0),   -- 2251
      .jmp 2568,   -- 2252
      .assign "g_" (.lit 0),   -- 2253
      .br (.eq (.var "dirfd") (.sym "AT_FDCWD" 18446744073709551516)) 2257,   -- 2254
      .assign "cr" (.lit 0),   -- 2255
      .jmp 2355,   -- 2256
      .assign "op" (.lit 7),   -- 2257
      .br (.eq (.var "hf") (.lit 0)) 2269,   -- 2258
      .choose "mf" (.lit 3),   -- 2259
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 2260
      .load "e" (Ref.at "fext" (.var "mf")),   -- 2261
      .br (.ne (.var "e") (.lit 0)) 2268,   -- 2262
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2263
      .br (.eq (.var "ok") (.var "e")) 2267,   -- 2264
      .assign "hf" (.var "mf"),   -- 2265
      .jmp 2267,   -- 2266
      .jmp 2268,   -- 2267
      .jmp 2269,   -- 2268
      .assign "h_" (.lit 0),   -- 2269
      .assign "h_" (.lit 0),   -- 2270
      .assign "h_" (.lit 0),   -- 2271
      .assign "op" (.lit 6),   -- 2272
      .br (.ne (.var "hf") (.lit 0)) 2278,   -- 2273
      .assign "f" (.var "hf"),   -- 2274
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 2275
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2276
      .jmp 2278,   -- 2277
      .assign "h_" (.lit 0),   -- 2278
      .assign "h_" (.lit 0),   -- 2279
      .assign "h_" (.lit 0),   -- 2280
      .assign "cf" (.var "hf"),   -- 2281
      .br (.eq (.var "cf") (.sym "NULL" 0)) 2285,   -- 2282
      .assign "cr" (.sym "ERR(EBADF)" 18446744073709551607),   -- 2283
      .jmp 2355,   -- 2284
      .assign "cr" (.lit 0),   -- 2285
      .assign "op" (.lit 9),   -- 2286
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2295,   -- 2287
      .assign "f" (.var "hf"),   -- 2288
      .load "x" (Ref.at "fv" (.var "f")),   -- 2289
      .br (.ne (.var "x") (.sym "NULL" 0)) 2293,   -- 2290
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2291
      .jmp 2293,   -- 2292
      .assign "hv" (.var "x"),   -- 2293
      .jmp 2295,   -- 2294
      .assign "h_" (.lit 0),   -- 2295
      .assign "h_" (.lit 0),   -- 2296
      .assign "h_" (.lit 0),   -- 2297
      .assign "cv" (.var "hv"),   -- 2298
      .br (.eq (.var "cv") (.sym "NULL" 0)) 2302,   -- 2299
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2300
      .jmp 2324,   -- 2301
      .choose "d" (.lit 2),   -- 2302
      .br (.eq (.var "d") (.lit 0)) 2323,   -- 2303
      .assign "op" (.lit 3),   -- 2304
      .br (.ne (.var "hv") (.lit 0)) 2318,   -- 2305
      .assign "v" (.var "hv"),   -- 2306
      .assign "hv" (.lit 0),   -- 2307
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2308
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2309
      .br (.ne (.var "sn") (.var "ov")) 2314,   -- 2310
      .assign "ov" (.var "sn"),   -- 2311
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2312
      .jmp 2310,   -- 2313
      .br (.eq (.var "ov") (.lit 1)) 2317,   -- 2314
      .prim "vnode_release(v)",   -- 2315
      .jmp 2317,   -- 2316
      .jmp 2318,   -- 2317
      .assign "h_" (.lit 0),   -- 2318
      .assign "h_" (.lit 0),   -- 2319
      .assign "h_" (.lit 0),   -- 2320
      .assign "cr" (.sym "ERR(ENOTDIR)" 18446744073709551596),   -- 2321
      .jmp 2324,   -- 2322
      .assign "g_" (.lit 0),   -- 2323
      .assign "op" (.lit 8),   -- 2324
      .br (.ne (.var "hf") (.lit 0)) 2352,   -- 2325
      .assign "f" (.var "hf"),   -- 2326
      .assign "hf" (.lit 0),   -- 2327
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2328
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2329
      .br (.ne (.var "sn") (.var "ov")) 2334,   -- 2330
      .assign "ov" (.var "sn"),   -- 2331
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2332
      .jmp 2330,   -- 2333
      .br (.ne (.var "ov") (.lit 1)) 2337,   -- 2334
      .jmp 2351,   -- 2335
      .jmp 2337,   -- 2336
      .prim "file_release(f)",   -- 2337
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2338
      .br (.ne (.var "x") (.sym "NULL" 0)) 2350,   -- 2339
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2340
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2341
      .br (.ne (.var "sn") (.var "ov")) 2346,   -- 2342
      .assign "ov" (.var "sn"),   -- 2343
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2344
      .jmp 2342,   -- 2345
      .br (.eq (.var "ov") (.lit 1)) 2349,   -- 2346
      .prim "vnode_release(x)",   -- 2347
      .jmp 2349,   -- 2348
      .jmp 2350,   -- 2349
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2350
      .jmp 2352,   -- 2351
      .assign "h_" (.lit 0),   -- 2352
      .assign "h_" (.lit 0),   -- 2353
      .assign "h_" (.lit 0),   -- 2354
      .br (.eq (.var "cr") (.lit 0)) 2568,   -- 2355
      .assign "op" (.lit 13),   -- 2356
      .assign "ls" (.var "hv"),   -- 2357
      .assign "lk" (.lit 0),   -- 2358
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2374,   -- 2359
      .choose "root" (.lit 4),   -- 2360
      .br (.ne (.var "root") (.lit 0)) 2364,   -- 2361
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2362
      .jmp 2364,   -- 2363
      .br (.ne (.var "root") (.sym "NULL" 0)) 2373,   -- 2364
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2369,   -- 2365
      .assign "start" (.var "ls"),   -- 2366
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2367
      .jmp 2372,   -- 2368
      .choose "start" (.lit 3),   -- 2369
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2370
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2371
      .jmp 2373,   -- 2372
      .jmp 2384,   -- 2373
      .choose "m" (.lit 3),   -- 2374
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2375
      .br (.ne (.var "x") (.sym "NULL" 0)) 2379,   -- 2376
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2377
      .jmp 2379,   -- 2378
      .assign "root" (.var "x"),   -- 2379
      .br (.ne (.var "root") (.sym "NULL" 0)) 2384,   -- 2380
      .assign "start" (.var "root"),   -- 2381
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2382
      .jmp 2384,   -- 2383
      .br (.ne (.var "root") (.sym "NULL" 0)) 2547,   -- 2384
      .assign "cur" (.var "start"),   -- 2385
      .choose "wk" (.lit 2),   -- 2386
      .br (.ne (.var "wk") (.lit 0)) 2400,   -- 2387
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2388
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2389
      .br (.ne (.var "sn") (.var "ov")) 2394,   -- 2390
      .assign "ov" (.var "sn"),   -- 2391
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2392
      .jmp 2390,   -- 2393
      .br (.eq (.var "ov") (.lit 1)) 2397,   -- 2394
      .prim "vnode_release(cur)",   -- 2395
      .jmp 2397,   -- 2396
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2397
      .assign "cur" (.var "root"),   -- 2398
      .jmp 2400,   -- 2399
      .br .tt 2537,   -- 2400
      .choose "wk" (.lit 5),   -- 2401
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2407,   -- 2402
      .assign "w" (.var "cur"),   -- 2403
      .assign "r" (.lit 0),   -- 2404
      .jmp 2537,   -- 2405
      .jmp 2407,   -- 2406
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2420,   -- 2407
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2408
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2409
      .br (.ne (.var "sn") (.var "ov")) 2414,   -- 2410
      .assign "ov" (.var "sn"),   -- 2411
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2412
      .jmp 2410,   -- 2413
      .br (.eq (.var "ov") (.lit 1)) 2417,   -- 2414
      .prim "vnode_release(cur)",   -- 2415
      .jmp 2417,   -- 2416
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2417
      .jmp 2537,   -- 2418
      .jmp 2420,   -- 2419
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2433,   -- 2420
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2421
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2422
      .br (.ne (.var "sn") (.var "ov")) 2427,   -- 2423
      .assign "ov" (.var "sn"),   -- 2424
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2425
      .jmp 2423,   -- 2426
      .br (.eq (.var "ov") (.lit 1)) 2430,   -- 2427
      .prim "vnode_release(cur)",   -- 2428
      .jmp 2430,   -- 2429
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2430
      .jmp 2537,   -- 2431
      .jmp 2433,   -- 2432
      .assign "dir" (.var "cur"),   -- 2433
      .choose "sk" (.lit 4),   -- 2434
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2448,   -- 2435
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2436
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2437
      .br (.ne (.var "sn") (.var "ov")) 2442,   -- 2438
      .assign "ov" (.var "sn"),   -- 2439
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2440
      .jmp 2438,   -- 2441
      .br (.eq (.var "ov") (.lit 1)) 2445,   -- 2442
      .prim "vnode_release(dir)",   -- 2443
      .jmp 2445,   -- 2444
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2445
      .jmp 2515,   -- 2446
      .jmp 2448,   -- 2447
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2453,   -- 2448
      .assign "w" (.var "dir"),   -- 2449
      .assign "r" (.lit 0),   -- 2450
      .jmp 2515,   -- 2451
      .jmp 2453,   -- 2452
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2477,   -- 2453
      .choose "m" (.lit 3),   -- 2454
      .br (.ne (.var "m") (.sym "NULL" 0)) 2476,   -- 2455
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2456
      .br (.ne (.var "x") (.sym "NULL" 0)) 2460,   -- 2457
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2458
      .jmp 2460,   -- 2459
      .assign "c" (.var "x"),   -- 2460
      .br (.ne (.var "c") (.sym "NULL" 0)) 2474,   -- 2461
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2462
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2463
      .br (.ne (.var "sn") (.var "ov")) 2468,   -- 2464
      .assign "ov" (.var "sn"),   -- 2465
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2466
      .jmp 2464,   -- 2467
      .br (.eq (.var "ov") (.lit 1)) 2471,   -- 2468
      .prim "vnode_release(dir)",   -- 2469
      .jmp 2471,   -- 2470
      .assign "dir" (.var "c"),   -- 2471
      .choose "m" (.lit 3),   -- 2472
      .jmp 2475,   -- 2473
      .assign "m" (.sym "NULL" 0),   -- 2474
      .jmp 2455,   -- 2475
      .jmp 2477,   -- 2476
      .choose "w" (.lit 4),   -- 2477
      .br (.ne (.var "w") (.lit 0)) 2482,   -- 2478
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2479
      .assign "r" (.lit 0),   -- 2480
      .jmp 2483,   -- 2481
      .assign "r" (.lit 1),   -- 2482
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2483
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2484
      .br (.ne (.var "sn") (.var "ov")) 2489,   -- 2485
      .assign "ov" (.var "sn"),   -- 2486
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2487
      .jmp 2485,   -- 2488
      .br (.eq (.var "ov") (.lit 1)) 2492,   -- 2489
      .prim "vnode_release(dir)",   -- 2490
      .jmp 2492,   -- 2491
      .br (.ne (.var "r") (.lit 0)) 2495,   -- 2492
      .jmp 2515,   -- 2493
      .jmp 2495,   -- 2494
      .choose "m" (.lit 3),   -- 2495
      .br (.ne (.var "m") (.sym "NULL" 0)) 2515,   -- 2496
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2497
      .br (.ne (.var "x") (.sym "NULL" 0)) 2501,   -- 2498
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2499
      .jmp 2501,   -- 2500
      .assign "c" (.var "x"),   -- 2501
      .br (.ne (.var "c") (.sym "NULL" 0)) 2514,   -- 2502
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2503
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2504
      .br (.ne (.var "sn") (.var "ov")) 2509,   -- 2505
      .assign "ov" (.var "sn"),   -- 2506
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2507
      .jmp 2505,   -- 2508
      .br (.eq (.var "ov") (.lit 1)) 2512,   -- 2509
      .prim "vnode_release(w)",   -- 2510
      .jmp 2512,   -- 2511
      .assign "w" (.var "c"),   -- 2512
      .jmp 2514,   -- 2513
      .jmp 2515,   -- 2514
      .br (.ne (.var "r") (.lit 0)) 2518,   -- 2515
      .jmp 2537,   -- 2516
      .jmp 2518,   -- 2517
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 2535,   -- 2518
      .choose "nd" (.lit 2),   -- 2519
      .br (.ne (.var "nd") (.lit 0)) 2533,   -- 2520
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2521
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2522
      .br (.ne (.var "sn") (.var "ov")) 2527,   -- 2523
      .assign "ov" (.var "sn"),   -- 2524
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2525
      .jmp 2523,   -- 2526
      .br (.eq (.var "ov") (.lit 1)) 2530,   -- 2527
      .prim "vnode_release(w)",   -- 2528
      .jmp 2530,   -- 2529
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2530
      .jmp 2537,   -- 2531
      .jmp 2534,   -- 2532
      .jmp 2537,   -- 2533
      .jmp 2535,   -- 2534
      .assign "cur" (.var "w"),   -- 2535
      .jmp 2400,   -- 2536
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 2537
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2538
      .br (.ne (.var "sn") (.var "ov")) 2543,   -- 2539
      .assign "ov" (.var "sn"),   -- 2540
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2541
      .jmp 2539,   -- 2542
      .br (.eq (.var "ov") (.lit 1)) 2546,   -- 2543
      .prim "vnode_release(root)",   -- 2544
      .jmp 2546,   -- 2545
      .jmp 2548,   -- 2546
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 2547
      .assign "cr" (.mul (.var "r") (.sym "ERR(ENOENT)" 18446744073709551614)),   -- 2548
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2562,   -- 2549
      .assign "v" (.var "hv"),   -- 2550
      .assign "hv" (.lit 0),   -- 2551
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2552
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2553
      .br (.ne (.var "sn") (.var "ov")) 2558,   -- 2554
      .assign "ov" (.var "sn"),   -- 2555
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2556
      .jmp 2554,   -- 2557
      .br (.eq (.var "ov") (.lit 1)) 2561,   -- 2558
      .prim "vnode_release(v)",   -- 2559
      .jmp 2561,   -- 2560
      .jmp 2562,   -- 2561
      .br (.eq (.var "r") (.lit 0)) 2565,   -- 2562
      .assign "hv" (.var "w"),   -- 2563
      .jmp 2565,   -- 2564
      .assign "h_" (.lit 0),   -- 2565
      .assign "h_" (.lit 0),   -- 2566
      .jmp 2568,   -- 2567
      .assign "cv" (.var "hv"),   -- 2568
      .br (.ne (.var "cv") (.sym "NULL" 0)) 2589,   -- 2569
      .choose "cr" (.lit 18446744073709551616),   -- 2570
      .assign "op" (.lit 3),   -- 2571
      .br (.ne (.var "hv") (.lit 0)) 2585,   -- 2572
      .assign "v" (.var "hv"),   -- 2573
      .assign "hv" (.lit 0),   -- 2574
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2575
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2576
      .br (.ne (.var "sn") (.var "ov")) 2581,   -- 2577
      .assign "ov" (.var "sn"),   -- 2578
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2579
      .jmp 2577,   -- 2580
      .br (.eq (.var "ov") (.lit 1)) 2584,   -- 2581
      .prim "vnode_release(v)",   -- 2582
      .jmp 2584,   -- 2583
      .jmp 2585,   -- 2584
      .assign "h_" (.lit 0),   -- 2585
      .assign "h_" (.lit 0),   -- 2586
      .assign "h_" (.lit 0),   -- 2587
      .jmp 2589,   -- 2588
      .jmp 2590,   -- 2589
      .choose "again" (.lit 2),   -- 2590
      .jmp 2,   -- 2591
      .choose "op" (.lit 14),   -- 2592
      .br (.eq (.var "op") (.lit 0)) 2603,   -- 2593
      .br (.eq (.var "hv") (.lit 0)) 2602,   -- 2594
      .choose "mv" (.lit 3),   -- 2595
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 2596
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 2597
      .br (.eq (.var "ok") (.lit 0)) 2601,   -- 2598
      .assign "hv" (.var "mv"),   -- 2599
      .jmp 2601,   -- 2600
      .jmp 2602,   -- 2601
      .jmp 3030,   -- 2602
      .br (.eq (.var "op") (.lit 1)) 2610,   -- 2603
      .br (.ne (.var "hv") (.lit 0)) 2609,   -- 2604
      .assign "v" (.var "hv"),   -- 2605
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 2606
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 2607
      .jmp 2609,   -- 2608
      .jmp 3030,   -- 2609
      .br (.eq (.var "op") (.lit 2)) 2623,   -- 2610
      .br (.eq (.var "hv") (.lit 0)) 2622,   -- 2611
      .choose "mv" (.lit 3),   -- 2612
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 2613
      .load "e" (Ref.at "ext" (.var "mv")),   -- 2614
      .br (.ne (.var "e") (.lit 0)) 2621,   -- 2615
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2616
      .br (.eq (.var "ok") (.var "e")) 2620,   -- 2617
      .assign "hv" (.var "mv"),   -- 2618
      .jmp 2620,   -- 2619
      .jmp 2621,   -- 2620
      .jmp 2622,   -- 2621
      .jmp 3030,   -- 2622
      .br (.eq (.var "op") (.lit 3)) 2638,   -- 2623
      .br (.ne (.var "hv") (.lit 0)) 2637,   -- 2624
      .assign "v" (.var "hv"),   -- 2625
      .assign "hv" (.lit 0),   -- 2626
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 2627
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2628
      .br (.ne (.var "sn") (.var "ov")) 2633,   -- 2629
      .assign "ov" (.var "sn"),   -- 2630
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2631
      .jmp 2629,   -- 2632
      .br (.eq (.var "ov") (.lit 1)) 2636,   -- 2633
      .prim "vnode_release(v)",   -- 2634
      .jmp 2636,   -- 2635
      .jmp 2637,   -- 2636
      .jmp 3030,   -- 2637
      .br (.eq (.var "op") (.lit 4)) 2686,   -- 2638
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 2685,   -- 2639
      .assign "v" (.var "hv"),   -- 2640
      .choose "nf" (.lit 4),   -- 2641
      .br (.ne (.var "nf") (.lit 0)) 2649,   -- 2642
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 2643
      .br (.eq (.var "ok") (.lit 0)) 2647,   -- 2644
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 2645
      .jmp 2648,   -- 2646
      .assign "nf" (.lit 0),   -- 2647
      .jmp 2649,   -- 2648
      .br (.eq (.var "nf") (.sym "NULL" 0)) 2652,   -- 2649
      .jmp 2681,   -- 2650
      .jmp 2652,   -- 2651
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 2652
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 2653
      .choose "r" (.lit 2),   -- 2654
      .br (.ne (.var "r") (.lit 0)) 2681,   -- 2655
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 2656
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2657
      .br (.ne (.var "sn") (.var "ov")) 2662,   -- 2658
      .assign "ov" (.var "sn"),   -- 2659
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2660
      .jmp 2658,   -- 2661
      .br (.ne (.var "ov") (.lit 1)) 2665,   -- 2662
      .jmp 2679,   -- 2663
      .jmp 2665,   -- 2664
      .prim "file_release(nf)",   -- 2665
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 2666
      .br (.ne (.var "x") (.sym "NULL" 0)) 2678,   -- 2667
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2668
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2669
      .br (.ne (.var "sn") (.var "ov")) 2674,   -- 2670
      .assign "ov" (.var "sn"),   -- 2671
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2672
      .jmp 2670,   -- 2673
      .br (.eq (.var "ov") (.lit 1)) 2677,   -- 2674
      .prim "vnode_release(x)",   -- 2675
      .jmp 2677,   -- 2676
      .jmp 2678,   -- 2677
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 2678
      .jmp 2681,   -- 2679
      .jmp 2681,   -- 2680
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 2684,   -- 2681
      .assign "hf" (.var "nf"),   -- 2682
      .jmp 2684,   -- 2683
      .jmp 2685,   -- 2684
      .jmp 3030,   -- 2685
      .br (.eq (.var "op") (.lit 5)) 2699,   -- 2686
      .br (.eq (.var "hf") (.lit 0)) 2698,   -- 2687
      .choose "nf" (.lit 4),   -- 2688
      .br (.ne (.var "nf") (.lit 0)) 2696,   -- 2689
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 2690
      .br (.eq (.var "ok") (.lit 0)) 2694,   -- 2691
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 2692
      .jmp 2695,   -- 2693
      .assign "nf" (.lit 0),   -- 2694
      .jmp 2696,   -- 2695
      .assign "hf" (.var "nf"),   -- 2696
      .jmp 2698,   -- 2697
      .jmp 3030,   -- 2698
      .br (.eq (.var "op") (.lit 6)) 2706,   -- 2699
      .br (.ne (.var "hf") (.lit 0)) 2705,   -- 2700
      .assign "f" (.var "hf"),   -- 2701
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 2702
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 2703
      .jmp 2705,   -- 2704
      .jmp 3030,   -- 2705
      .br (.eq (.var "op") (.lit 7)) 2719,   -- 2706
      .br (.eq (.var "hf") (.lit 0)) 2718,   -- 2707
      .choose "mf" (.lit 3),   -- 2708
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 2709
      .load "e" (Ref.at "fext" (.var "mf")),   -- 2710
      .br (.ne (.var "e") (.lit 0)) 2717,   -- 2711
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 2712
      .br (.eq (.var "ok") (.var "e")) 2716,   -- 2713
      .assign "hf" (.var "mf"),   -- 2714
      .jmp 2716,   -- 2715
      .jmp 2717,   -- 2716
      .jmp 2718,   -- 2717
      .jmp 3030,   -- 2718
      .br (.eq (.var "op") (.lit 8)) 2748,   -- 2719
      .br (.ne (.var "hf") (.lit 0)) 2747,   -- 2720
      .assign "f" (.var "hf"),   -- 2721
      .assign "hf" (.lit 0),   -- 2722
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 2723
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2724
      .br (.ne (.var "sn") (.var "ov")) 2729,   -- 2725
      .assign "ov" (.var "sn"),   -- 2726
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2727
      .jmp 2725,   -- 2728
      .br (.ne (.var "ov") (.lit 1)) 2732,   -- 2729
      .jmp 2746,   -- 2730
      .jmp 2732,   -- 2731
      .prim "file_release(f)",   -- 2732
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 2733
      .br (.ne (.var "x") (.sym "NULL" 0)) 2745,   -- 2734
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 2735
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2736
      .br (.ne (.var "sn") (.var "ov")) 2741,   -- 2737
      .assign "ov" (.var "sn"),   -- 2738
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2739
      .jmp 2737,   -- 2740
      .br (.eq (.var "ov") (.lit 1)) 2744,   -- 2741
      .prim "vnode_release(x)",   -- 2742
      .jmp 2744,   -- 2743
      .jmp 2745,   -- 2744
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 2745
      .jmp 2747,   -- 2746
      .jmp 3030,   -- 2747
      .br (.eq (.var "op") (.lit 9)) 2758,   -- 2748
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 2757,   -- 2749
      .assign "f" (.var "hf"),   -- 2750
      .load "x" (Ref.at "fv" (.var "f")),   -- 2751
      .br (.ne (.var "x") (.sym "NULL" 0)) 2755,   -- 2752
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2753
      .jmp 2755,   -- 2754
      .assign "hv" (.var "x"),   -- 2755
      .jmp 2757,   -- 2756
      .jmp 3030,   -- 2757
      .br (.eq (.var "op") (.lit 10)) 2803,   -- 2758
      .assign "at" (.var "hv"),   -- 2759
      .choose "nm" (.lit 3),   -- 2760
      .br (.ne (.var "nm") (.lit 0)) 2767,   -- 2761
      .cas "ok" (Ref.at "mlive" (.var "nm")) (.lit 0) (.lit 1),   -- 2762
      .br (.ne (.var "ok") (.lit 0)) 2766,   -- 2763
      .assign "nm" (.lit 0),   -- 2764
      .jmp 2766,   -- 2765
      .jmp 2767,   -- 2766
      .br (.eq (.var "nm") (.sym "NULL" 0)) 2770,   -- 2767
      .jmp 2802,   -- 2768
      .jmp 2770,   -- 2769
      .br (.ne (.var "at") (.sym "NULL" 0)) 2773,   -- 2770
      .fetchAdd "_" (Ref.at "vcnt" (.var "at")) (.lit 1),   -- 2771
      .jmp 2773,   -- 2772
      .choose "root" (.lit 4),   -- 2773
      .br (.ne (.var "root") (.lit 0)) 2780,   -- 2774
      .cas "ok" (Ref.at "vcnt" (.var "root")) (.lit 0) (.lit 1),   -- 2775
      .br (.ne (.var "ok") (.lit 0)) 2779,   -- 2776
      .assign "root" (.lit 0),   -- 2777
      .jmp 2779,   -- 2778
      .jmp 2780,   -- 2779
      .br (.eq (.var "root") (.lit 0)) 2783,   -- 2780
      .assign "r" (.lit 1),   -- 2781
      .jmp 2784,   -- 2782
      .assign "r" (.lit 0),   -- 2783
      .br (.ne (.var "r") (.lit 0)) 2800,   -- 2784
      .br (.ne (.var "at") (.sym "NULL" 0)) 2796,   -- 2785
      .load "ov" (Ref.at "vcnt" (.var "at")),   -- 2786
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2787
      .br (.ne (.var "sn") (.var "ov")) 2792,   -- 2788
      .assign "ov" (.var "sn"),   -- 2789
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2790
      .jmp 2788,   -- 2791
      .br (.eq (.var "ov") (.lit 1)) 2795,   -- 2792
      .prim "vnode_release(at)",   -- 2793
      .jmp 2795,   -- 2794
      .jmp 2796,   -- 2795
      .xchg "_" (Ref.at "mlive" (.var "nm")) (.lit 0),   -- 2796
      .assign "nm" (.sym "NULL" 0),   -- 2797
      .jmp 2802,   -- 2798
      .jmp 2800,   -- 2799
      .xchg "_" (Ref.at "mcov" (.var "nm")) (.var "at"),   -- 2800
      .xchg "_" (Ref.at "mroot" (.var "nm")) (.var "root"),   -- 2801
      .jmp 3030,   -- 2802
      .br (.eq (.var "op") (.lit 11)) 2813,   -- 2803
      .br (.eq (.var "hv") (.lit 0)) 2812,   -- 2804
      .choose "m" (.lit 3),   -- 2805
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2806
      .br (.ne (.var "x") (.sym "NULL" 0)) 2810,   -- 2807
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2808
      .jmp 2810,   -- 2809
      .assign "hv" (.var "x"),   -- 2810
      .jmp 2812,   -- 2811
      .jmp 3030,   -- 2812
      .br (.eq (.var "op") (.lit 12)) 2823,   -- 2813
      .br (.eq (.var "hv") (.lit 0)) 2822,   -- 2814
      .choose "m" (.lit 3),   -- 2815
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2816
      .br (.ne (.var "x") (.sym "NULL" 0)) 2820,   -- 2817
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2818
      .jmp 2820,   -- 2819
      .assign "hv" (.var "x"),   -- 2820
      .jmp 2822,   -- 2821
      .jmp 3030,   -- 2822
      .assign "ls" (.var "hv"),   -- 2823
      .choose "lk" (.lit 2),   -- 2824
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 2840,   -- 2825
      .choose "root" (.lit 4),   -- 2826
      .br (.ne (.var "root") (.lit 0)) 2830,   -- 2827
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2828
      .jmp 2830,   -- 2829
      .br (.ne (.var "root") (.sym "NULL" 0)) 2839,   -- 2830
      .br (.ne (.var "ls") (.sym "NULL" 0)) 2835,   -- 2831
      .assign "start" (.var "ls"),   -- 2832
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2833
      .jmp 2838,   -- 2834
      .choose "start" (.lit 3),   -- 2835
      .assign "start" (.add (.var "start") (.lit 1)),   -- 2836
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2837
      .jmp 2839,   -- 2838
      .jmp 2850,   -- 2839
      .choose "m" (.lit 3),   -- 2840
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2841
      .br (.ne (.var "x") (.sym "NULL" 0)) 2845,   -- 2842
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2843
      .jmp 2845,   -- 2844
      .assign "root" (.var "x"),   -- 2845
      .br (.ne (.var "root") (.sym "NULL" 0)) 2850,   -- 2846
      .assign "start" (.var "root"),   -- 2847
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 2848
      .jmp 2850,   -- 2849
      .br (.ne (.var "root") (.sym "NULL" 0)) 3013,   -- 2850
      .assign "cur" (.var "start"),   -- 2851
      .choose "wk" (.lit 2),   -- 2852
      .br (.ne (.var "wk") (.lit 0)) 2866,   -- 2853
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2854
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2855
      .br (.ne (.var "sn") (.var "ov")) 2860,   -- 2856
      .assign "ov" (.var "sn"),   -- 2857
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2858
      .jmp 2856,   -- 2859
      .br (.eq (.var "ov") (.lit 1)) 2863,   -- 2860
      .prim "vnode_release(cur)",   -- 2861
      .jmp 2863,   -- 2862
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 2863
      .assign "cur" (.var "root"),   -- 2864
      .jmp 2866,   -- 2865
      .br .tt 3003,   -- 2866
      .choose "wk" (.lit 5),   -- 2867
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 2873,   -- 2868
      .assign "w" (.var "cur"),   -- 2869
      .assign "r" (.lit 0),   -- 2870
      .jmp 3003,   -- 2871
      .jmp 2873,   -- 2872
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 2886,   -- 2873
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2874
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2875
      .br (.ne (.var "sn") (.var "ov")) 2880,   -- 2876
      .assign "ov" (.var "sn"),   -- 2877
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2878
      .jmp 2876,   -- 2879
      .br (.eq (.var "ov") (.lit 1)) 2883,   -- 2880
      .prim "vnode_release(cur)",   -- 2881
      .jmp 2883,   -- 2882
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 2883
      .jmp 3003,   -- 2884
      .jmp 2886,   -- 2885
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 2899,   -- 2886
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 2887
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2888
      .br (.ne (.var "sn") (.var "ov")) 2893,   -- 2889
      .assign "ov" (.var "sn"),   -- 2890
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2891
      .jmp 2889,   -- 2892
      .br (.eq (.var "ov") (.lit 1)) 2896,   -- 2893
      .prim "vnode_release(cur)",   -- 2894
      .jmp 2896,   -- 2895
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2896
      .jmp 3003,   -- 2897
      .jmp 2899,   -- 2898
      .assign "dir" (.var "cur"),   -- 2899
      .choose "sk" (.lit 4),   -- 2900
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 2914,   -- 2901
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2902
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2903
      .br (.ne (.var "sn") (.var "ov")) 2908,   -- 2904
      .assign "ov" (.var "sn"),   -- 2905
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2906
      .jmp 2904,   -- 2907
      .br (.eq (.var "ov") (.lit 1)) 2911,   -- 2908
      .prim "vnode_release(dir)",   -- 2909
      .jmp 2911,   -- 2910
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2911
      .jmp 2981,   -- 2912
      .jmp 2914,   -- 2913
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 2919,   -- 2914
      .assign "w" (.var "dir"),   -- 2915
      .assign "r" (.lit 0),   -- 2916
      .jmp 2981,   -- 2917
      .jmp 2919,   -- 2918
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 2943,   -- 2919
      .choose "m" (.lit 3),   -- 2920
      .br (.ne (.var "m") (.sym "NULL" 0)) 2942,   -- 2921
      .load "x" (Ref.at "mcov" (.var "m")),   -- 2922
      .br (.ne (.var "x") (.sym "NULL" 0)) 2926,   -- 2923
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2924
      .jmp 2926,   -- 2925
      .assign "c" (.var "x"),   -- 2926
      .br (.ne (.var "c") (.sym "NULL" 0)) 2940,   -- 2927
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2928
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2929
      .br (.ne (.var "sn") (.var "ov")) 2934,   -- 2930
      .assign "ov" (.var "sn"),   -- 2931
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2932
      .jmp 2930,   -- 2933
      .br (.eq (.var "ov") (.lit 1)) 2937,   -- 2934
      .prim "vnode_release(dir)",   -- 2935
      .jmp 2937,   -- 2936
      .assign "dir" (.var "c"),   -- 2937
      .choose "m" (.lit 3),   -- 2938
      .jmp 2941,   -- 2939
      .assign "m" (.sym "NULL" 0),   -- 2940
      .jmp 2921,   -- 2941
      .jmp 2943,   -- 2942
      .choose "w" (.lit 4),   -- 2943
      .br (.ne (.var "w") (.lit 0)) 2948,   -- 2944
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 2945
      .assign "r" (.lit 0),   -- 2946
      .jmp 2949,   -- 2947
      .assign "r" (.lit 1),   -- 2948
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 2949
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2950
      .br (.ne (.var "sn") (.var "ov")) 2955,   -- 2951
      .assign "ov" (.var "sn"),   -- 2952
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2953
      .jmp 2951,   -- 2954
      .br (.eq (.var "ov") (.lit 1)) 2958,   -- 2955
      .prim "vnode_release(dir)",   -- 2956
      .jmp 2958,   -- 2957
      .br (.ne (.var "r") (.lit 0)) 2961,   -- 2958
      .jmp 2981,   -- 2959
      .jmp 2961,   -- 2960
      .choose "m" (.lit 3),   -- 2961
      .br (.ne (.var "m") (.sym "NULL" 0)) 2981,   -- 2962
      .load "x" (Ref.at "mroot" (.var "m")),   -- 2963
      .br (.ne (.var "x") (.sym "NULL" 0)) 2967,   -- 2964
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 2965
      .jmp 2967,   -- 2966
      .assign "c" (.var "x"),   -- 2967
      .br (.ne (.var "c") (.sym "NULL" 0)) 2980,   -- 2968
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2969
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2970
      .br (.ne (.var "sn") (.var "ov")) 2975,   -- 2971
      .assign "ov" (.var "sn"),   -- 2972
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2973
      .jmp 2971,   -- 2974
      .br (.eq (.var "ov") (.lit 1)) 2978,   -- 2975
      .prim "vnode_release(w)",   -- 2976
      .jmp 2978,   -- 2977
      .assign "w" (.var "c"),   -- 2978
      .jmp 2980,   -- 2979
      .jmp 2981,   -- 2980
      .br (.ne (.var "r") (.lit 0)) 2984,   -- 2981
      .jmp 3003,   -- 2982
      .jmp 2984,   -- 2983
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 3001,   -- 2984
      .choose "nd" (.lit 2),   -- 2985
      .br (.ne (.var "nd") (.lit 0)) 2999,   -- 2986
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 2987
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2988
      .br (.ne (.var "sn") (.var "ov")) 2993,   -- 2989
      .assign "ov" (.var "sn"),   -- 2990
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 2991
      .jmp 2989,   -- 2992
      .br (.eq (.var "ov") (.lit 1)) 2996,   -- 2993
      .prim "vnode_release(w)",   -- 2994
      .jmp 2996,   -- 2995
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 2996
      .jmp 3003,   -- 2997
      .jmp 3000,   -- 2998
      .jmp 3003,   -- 2999
      .jmp 3001,   -- 3000
      .assign "cur" (.var "w"),   -- 3001
      .jmp 2866,   -- 3002
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 3003
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3004
      .br (.ne (.var "sn") (.var "ov")) 3009,   -- 3005
      .assign "ov" (.var "sn"),   -- 3006
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3007
      .jmp 3005,   -- 3008
      .br (.eq (.var "ov") (.lit 1)) 3012,   -- 3009
      .prim "vnode_release(root)",   -- 3010
      .jmp 3012,   -- 3011
      .jmp 3014,   -- 3012
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 3013
      .br (.ne (.var "ls") (.sym "NULL" 0)) 3027,   -- 3014
      .assign "v" (.var "hv"),   -- 3015
      .assign "hv" (.lit 0),   -- 3016
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 3017
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3018
      .br (.ne (.var "sn") (.var "ov")) 3023,   -- 3019
      .assign "ov" (.var "sn"),   -- 3020
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 3021
      .jmp 3019,   -- 3022
      .br (.eq (.var "ov") (.lit 1)) 3026,   -- 3023
      .prim "vnode_release(v)",   -- 3024
      .jmp 3026,   -- 3025
      .jmp 3027,   -- 3026
      .br (.eq (.var "r") (.lit 0)) 3030,   -- 3027
      .assign "hv" (.var "w"),   -- 3028
      .jmp 3030,   -- 3029
      .jmp 0   -- 3030
    ]
-- END prog

def progN : Nat := 3031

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
   40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 1, 1, 1, 1, 116, 117, 118, 119, 120, 121,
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
   1, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 439, 0, 1, 1, 1, 1, 1, 2, 3, 4,
   5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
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
   279, 280, 282, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 295, 295, 296,
   297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 308, 309, 310, 311, 312, 313, 314,
   315, 316, 317, 318, 319, 320, 321, 323, 323, 324, 325, 326, 328, 328, 329, 330, 331, 332,
   333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350,
   351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368,
   370, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386,
   387, 388, 389, 390, 391, 393, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404,
   405, 406, 410, 408, 410, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422,
   423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439]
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
  (.node (some 156) .nil .nil) .nil) (.node (some 336) (.node (some 433) .nil .nil) .nil))
  (.node (some 397) (.node (some 383) (.node (some 1) .nil .nil) .nil) (.node (some 249) (.node
  (some 224) .nil .nil) .nil))) (.node (some 316) (.node (some 269) (.node (some 255) (.node
  (some 353) .nil .nil) .nil) (.node (some 1) (.node (some 96) .nil .nil) .nil)) (.node (some
  279) (.node (some 137) (.node (some 306) .nil .nil) .nil) (.node (some 377) (.node (some 352)
  .nil .nil) .nil)))) (.node (some 404) (.node (some 252) (.node (some 134) (.node (some 1)
  (.node (some 289) .nil .nil) .nil) (.node (some 400) (.node (some 32) .nil .nil) .nil)) (.node
  (some 439) (.node (some 127) (.node (some 242) .nil .nil) .nil) (.node (some 313) (.node (some
  288) .nil .nil) .nil))) (.node (some 380) (.node (some 333) (.node (some 319) (.node (some
  417) .nil .nil) .nil) (.node (some 42) (.node (some 160) .nil .nil) .nil)) (.node (some 343)
  (.node (some 272) (.node (some 370) .nil .nil) .nil) (.node (some 125) (.node (some 416) .nil
  .nil) .nil))))) (.node (some 308) (.node (some 372) (.node (some 151) (.node (some 1) (.node
  (some 123) (.node (some 257) .nil .nil) .nil) (.node (some 368) (.node (some 1) .nil .nil)
  .nil)) (.node (some 428) (.node (some 415) (.node (some 139) .nil .nil) .nil) (.node (some
  282) (.node (some 256) .nil .nil) .nil))) (.node (some 348) (.node (some 301) (.node (some
  287) (.node (some 385) .nil .nil) .nil) (.node (some 1) (.node (some 128) .nil .nil) .nil))
  (.node (some 311) (.node (some 240) (.node (some 338) .nil .nil) .nil) (.node (some 410)
  (.node (some 384) .nil .nil) .nil)))) (.node (some 120) (.node (some 284) (.node (some 237)
  (.node (some 154) (.node (some 321) .nil .nil) .nil) (.node (some 431) (.node (some 64) .nil
  .nil) .nil)) (.node (some 247) (.node (some 1) (.node (some 274) .nil .nil) .nil) (.node (some
  345) (.node (some 320) .nil .nil) .nil))) (.node (some 412) (.node (some 365) (.node (some
  351) (.node (some 0) .nil .nil) .nil) (.node (some 153) (.node (some 192) .nil .nil) .nil))
  (.node (some 375) (.node (some 304) (.node (some 402) .nil .nil) .nil) (.node (some 1) .nil
  .nil)))))) (.node (some 260) (.node (some 292) (.node (some 356) (.node (some 135) (.node
  (some 1) (.node (some 423) (.node (some 241) .nil .nil) .nil) (.node (some 352) (.node (some
  36) .nil .nil) .nil)) (.node (some 413) (.node (some 399) (.node (some 439) .nil .nil) .nil)
  (.node (some 265) (.node (some 240) .nil .nil) .nil))) (.node (some 332) (.node (some 285)
  (.node (some 271) (.node (some 370) .nil .nil) .nil) (.node (some 125) (.node (some 112) .nil
  .nil) .nil)) (.node (some 295) (.node (some 153) (.node (some 323) .nil .nil) .nil) (.node
  (some 393) (.node (some 368) .nil .nil) .nil)))) (.node (some 420) (.node (some 268) (.node
  (some 150) (.node (some 138) (.node (some 305) .nil .nil) .nil) (.node (some 416) (.node (some
  48) .nil .nil) .nil)) (.node (some 1) (.node (some 1) (.node (some 258) .nil .nil) .nil)
  (.node (some 329) (.node (some 304) .nil .nil) .nil))) (.node (some 396) (.node (some 349)
  (.node (some 335) (.node (some 1) .nil .nil) .nil) (.node (some 137) (.node (some 176) .nil
  .nil) .nil)) (.node (some 359) (.node (some 288) (.node (some 386) .nil .nil) .nil) (.node
  (some 1) (.node (some 432) .nil .nil) .nil))))) (.node (some 324) (.node (some 388) (.node
  (some 236) (.node (some 42) (.node (some 1) (.node (some 273) .nil .nil) .nil) (.node (some
  384) (.node (some 16) .nil .nil) .nil)) (.node (some 1) (.node (some 1) (.node (some 155) .nil
  .nil) .nil) (.node (some 297) (.node (some 272) .nil .nil) .nil))) (.node (some 364) (.node
  (some 317) (.node (some 303) (.node (some 401) .nil .nil) .nil) (.node (some 1) (.node (some
  144) .nil .nil) .nil)) (.node (some 328) (.node (some 256) (.node (some 354) .nil .nil) .nil)
  (.node (some 436) (.node (some 400) .nil .nil) .nil)))) (.node (some 114) (.node (some 300)
  (.node (some 253) (.node (some 239) (.node (some 337) .nil .nil) .nil) (.node (some 34) (.node
  (some 80) .nil .nil) .nil)) (.node (some 263) (.node (some 45) (.node (some 290) .nil .nil)
  .nil) (.node (some 361) (.node (some 336) .nil .nil) .nil))) (.node (some 439) (.node (some
  381) (.node (some 367) (.node (some 158) .nil .nil) .nil) (.node (some 233) (.node (some 209)
  .nil .nil) .nil)) (.node (some 391) (.node (some 320) (.node (some 418) .nil .nil) .nil)
  (.node (some 141) .nil .nil))))))) (.node (some 236) (.node (some 252) (.node (some 284)
  (.node (some 348) (.node (some 1) (.node (some 110) (.node (some 415) (.node (some 233) .nil
  .nil) .nil) (.node (some 344) (.node (some 1) .nil .nil) .nil)) (.node (some 405) (.node (some
  391) (.node (some 39) .nil .nil) .nil) (.node (some 257) (.node (some 232) .nil .nil) .nil)))
  (.node (some 324) (.node (some 277) (.node (some 263) (.node (some 361) .nil .nil) .nil)
  (.node (some 117) (.node (some 104) .nil .nil) .nil)) (.node (some 287) (.node (some 145)
  (.node (some 314) .nil .nil) .nil) (.node (some 385) (.node (some 360) .nil .nil) .nil))))
  (.node (some 412) (.node (some 260) (.node (some 142) (.node (some 130) (.node (some 297) .nil
  .nil) .nil) (.node (some 408) (.node (some 40) .nil .nil) .nil)) (.node (some 1) (.node (some
  113) (.node (some 250) .nil .nil) .nil) (.node (some 321) (.node (some 296) .nil .nil) .nil)))
  (.node (some 388) (.node (some 341) (.node (some 328) (.node (some 436) .nil .nil) .nil)
  (.node (some 129) (.node (some 168) .nil .nil) .nil)) (.node (some 351) (.node (some 280)
  (.node (some 378) .nil .nil) .nil) (.node (some 111) (.node (some 424) .nil .nil) .nil)))))
  (.node (some 316) (.node (some 380) (.node (some 1) (.node (some 34) (.node (some 109) (.node
  (some 265) .nil .nil) .nil) (.node (some 376) (.node (some 8) .nil .nil) .nil)) (.node (some
  436) (.node (some 423) (.node (some 147) .nil .nil) .nil) (.node (some 289) (.node (some 264)
  .nil .nil) .nil))) (.node (some 356) (.node (some 309) (.node (some 295) (.node (some 393)
  .nil .nil) .nil) (.node (some 163) (.node (some 136) .nil .nil) .nil)) (.node (some 319)
  (.node (some 248) (.node (some 346) .nil .nil) .nil) (.node (some 417) (.node (some 393) .nil
  .nil) .nil)))) (.node (some 439) (.node (some 292) (.node (some 245) (.node (some 1) (.node
  (some 329) .nil .nil) .nil) (.node (some 439) (.node (some 72) .nil .nil) .nil)) (.node (some
  255) (.node (some 37) (.node (some 282) .nil .nil) .nil) (.node (some 353) (.node (some 328)
  .nil .nil) .nil))) (.node (some 420) (.node (some 373) (.node (some 359) (.node (some 439)
  .nil .nil) .nil) (.node (some 1) (.node (some 200) .nil .nil) .nil)) (.node (some 383) (.node
  (some 312) (.node (some 410) .nil .nil) .nil) (.node (some 132) .nil .nil)))))) (.node (some
  268) (.node (some 300) (.node (some 364) (.node (some 143) (.node (some 161) (.node (some 1)
  (.node (some 249) .nil .nil) .nil) (.node (some 360) (.node (some 44) .nil .nil) .nil)) (.node
  (some 421) (.node (some 410) (.node (some 131) .nil .nil) .nil) (.node (some 273) (.node (some
  248) .nil .nil) .nil))) (.node (some 340) (.node (some 293) (.node (some 279) (.node (some
  377) .nil .nil) .nil) (.node (some 111) (.node (some 120) .nil .nil) .nil)) (.node (some 303)
  (.node (some 232) (.node (some 330) .nil .nil) .nil) (.node (some 401) (.node (some 376) .nil
  .nil) .nil)))) (.node (some 439) (.node (some 276) (.node (some 0) (.node (some 146) (.node
  (some 313) .nil .nil) .nil) (.node (some 423) (.node (some 56) .nil .nil) .nil)) (.node (some
  239) (.node (some 164) (.node (some 266) .nil .nil) .nil) (.node (some 337) (.node (some 312)
  .nil .nil) .nil))) (.node (some 404) (.node (some 357) (.node (some 343) (.node (some 121)
  .nil .nil) .nil) (.node (some 145) (.node (some 184) .nil .nil) .nil)) (.node (some 367)
  (.node (some 296) (.node (some 394) .nil .nil) .nil) (.node (some 163) .nil .nil))))) (.node
  (some 332) (.node (some 396) (.node (some 244) (.node (some 1) (.node (some 161) (.node (some
  282) .nil .nil) .nil) (.node (some 393) (.node (some 24) .nil .nil) .nil)) (.node (some 39)
  (.node (some 119) (.node (some 234) .nil .nil) .nil) (.node (some 305) (.node (some 280) .nil
  .nil) .nil))) (.node (some 372) (.node (some 325) (.node (some 311) (.node (some 410) .nil
  .nil) .nil) (.node (some 34) (.node (some 152) .nil .nil) .nil)) (.node (some 335) (.node
  (some 264) (.node (some 362) .nil .nil) .nil) (.node (some 117) (.node (some 408) .nil .nil)
  .nil)))) (.node (some 158) (.node (some 308) (.node (some 261) (.node (some 247) (.node (some
  345) .nil .nil) .nil) (.node (some 42) (.node (some 88) .nil .nil) .nil)) (.node (some 271)
  (.node (some 129) (.node (some 298) .nil .nil) .nil) (.node (some 370) (.node (some 344) .nil
  .nil) .nil))) (.node (some 116) (.node (some 389) (.node (some 375) (.node (some 166) .nil
  .nil) .nil) (.node (some 241) (.node (some 216) .nil .nil) .nil)) (.node (some 399) (.node
  (some 328) (.node (some 425) .nil .nil) .nil) (.node (some 148) .nil .nil)))))))) (.node (some
  1) (.node (some 232) (.node (some 248) (.node (some 280) (.node (some 344) (.node (some 1)
  (.node (some 439) (.node (some 411) (.node (some 1) .nil .nil) .nil) (.node (some 340) (.node
  (some 437) .nil .nil) .nil)) (.node (some 401) (.node (some 387) (.node (some 35) .nil .nil)
  .nil) (.node (some 253) (.node (some 228) .nil .nil) .nil))) (.node (some 320) (.node (some
  273) (.node (some 259) (.node (some 357) .nil .nil) .nil) (.node (some 1) (.node (some 100)
  .nil .nil) .nil)) (.node (some 283) (.node (some 141) (.node (some 310) .nil .nil) .nil)
  (.node (some 381) (.node (some 356) .nil .nil) .nil)))) (.node (some 408) (.node (some 256)
  (.node (some 138) (.node (some 1) (.node (some 293) .nil .nil) .nil) (.node (some 404) (.node
  (some 36) .nil .nil) .nil)) (.node (some 1) (.node (some 109) (.node (some 246) .nil .nil)
  .nil) (.node (some 317) (.node (some 292) .nil .nil) .nil))) (.node (some 384) (.node (some
  337) (.node (some 323) (.node (some 421) .nil .nil) .nil) (.node (some 46) (.node (some 164)
  .nil .nil) .nil)) (.node (some 347) (.node (some 276) (.node (some 374) .nil .nil) .nil)
  (.node (some 0) (.node (some 420) .nil .nil) .nil))))) (.node (some 312) (.node (some 376)
  (.node (some 155) (.node (some 1) (.node (some 127) (.node (some 261) .nil .nil) .nil) (.node
  (some 372) (.node (some 4) .nil .nil) .nil)) (.node (some 432) (.node (some 419) (.node (some
  143) .nil .nil) .nil) (.node (some 285) (.node (some 260) .nil .nil) .nil))) (.node (some 352)
  (.node (some 305) (.node (some 291) (.node (some 389) .nil .nil) .nil) (.node (some 159)
  (.node (some 132) .nil .nil) .nil)) (.node (some 315) (.node (some 244) (.node (some 342) .nil
  .nil) .nil) (.node (some 413) (.node (some 388) .nil .nil) .nil)))) (.node (some 124) (.node
  (some 288) (.node (some 241) (.node (some 0) (.node (some 325) .nil .nil) .nil) (.node (some
  435) (.node (some 68) .nil .nil) .nil)) (.node (some 251) (.node (some 33) (.node (some 278)
  .nil .nil) .nil) (.node (some 349) (.node (some 324) .nil .nil) .nil))) (.node (some 416)
  (.node (some 370) (.node (some 355) (.node (some 111) .nil .nil) .nil) (.node (some 439)
  (.node (some 196) .nil .nil) .nil)) (.node (some 379) (.node (some 308) (.node (some 406) .nil
  .nil) .nil) (.node (some 1) .nil .nil)))))) (.node (some 264) (.node (some 296) (.node (some
  360) (.node (some 139) (.node (some 1) (.node (some 438) (.node (some 245) .nil .nil) .nil)
  (.node (some 356) (.node (some 40) .nil .nil) .nil)) (.node (some 417) (.node (some 403)
  (.node (some 1) .nil .nil) .nil) (.node (some 269) (.node (some 244) .nil .nil) .nil))) (.node
  (some 336) (.node (some 289) (.node (some 275) (.node (some 373) .nil .nil) .nil) (.node (some
  0) (.node (some 116) .nil .nil) .nil)) (.node (some 299) (.node (some 439) (.node (some 326)
  .nil .nil) .nil) (.node (some 397) (.node (some 372) .nil .nil) .nil)))) (.node (some 423)
  (.node (some 272) (.node (some 154) (.node (some 142) (.node (some 309) .nil .nil) .nil)
  (.node (some 420) (.node (some 52) .nil .nil) .nil)) (.node (some 235) (.node (some 160)
  (.node (some 262) .nil .nil) .nil) (.node (some 333) (.node (some 308) .nil .nil) .nil)))
  (.node (some 400) (.node (some 353) (.node (some 339) (.node (some 117) .nil .nil) .nil)
  (.node (some 141) (.node (some 180) .nil .nil) .nil)) (.node (some 363) (.node (some 292)
  (.node (some 390) .nil .nil) .nil) (.node (some 159) (.node (some 436) .nil .nil) .nil)))))
  (.node (some 328) (.node (some 393) (.node (some 240) (.node (some 46) (.node (some 1) (.node
  (some 277) .nil .nil) .nil) (.node (some 388) (.node (some 20) .nil .nil) .nil)) (.node (some
  35) (.node (some 1) (.node (some 1) .nil .nil) .nil) (.node (some 301) (.node (some 276) .nil
  .nil) .nil))) (.node (some 368) (.node (some 321) (.node (some 308) (.node (some 405) .nil
  .nil) .nil) (.node (some 1) (.node (some 148) .nil .nil) .nil)) (.node (some 331) (.node (some
  260) (.node (some 358) .nil .nil) .nil) (.node (some 0) (.node (some 404) .nil .nil) .nil))))
  (.node (some 1) (.node (some 304) (.node (some 257) (.node (some 243) (.node (some 341) .nil
  .nil) .nil) (.node (some 38) (.node (some 84) .nil .nil) .nil)) (.node (some 267) (.node (some
  1) (.node (some 295) .nil .nil) .nil) (.node (some 365) (.node (some 340) .nil .nil) .nil)))
  (.node (some 1) (.node (some 385) (.node (some 371) (.node (some 162) .nil .nil) .nil) (.node
  (some 237) (.node (some 212) .nil .nil) .nil)) (.node (some 395) (.node (some 324) (.node
  (some 422) .nil .nil) .nil) (.node (some 144) .nil .nil))))))) (.node (some 240) (.node (some
  256) (.node (some 288) (.node (some 352) (.node (some 131) (.node (some 114) (.node (some 419)
  (.node (some 237) .nil .nil) .nil) (.node (some 348) (.node (some 1) .nil .nil) .nil)) (.node
  (some 410) (.node (some 395) (.node (some 43) .nil .nil) .nil) (.node (some 261) (.node (some
  236) .nil .nil) .nil))) (.node (some 328) (.node (some 282) (.node (some 267) (.node (some
  365) .nil .nil) .nil) (.node (some 121) (.node (some 108) .nil .nil) .nil)) (.node (some 291)
  (.node (some 149) (.node (some 318) .nil .nil) .nil) (.node (some 389) (.node (some 364) .nil
  .nil) .nil)))) (.node (some 416) (.node (some 264) (.node (some 146) (.node (some 134) (.node
  (some 301) .nil .nil) .nil) (.node (some 412) (.node (some 44) .nil .nil) .nil)) (.node (some
  1) (.node (some 1) (.node (some 254) .nil .nil) .nil) (.node (some 325) (.node (some 300) .nil
  .nil) .nil))) (.node (some 393) (.node (some 345) (.node (some 331) (.node (some 0) .nil .nil)
  .nil) (.node (some 133) (.node (some 172) .nil .nil) .nil)) (.node (some 355) (.node (some
  284) (.node (some 382) .nil .nil) .nil) (.node (some 439) (.node (some 428) .nil .nil)
  .nil))))) (.node (some 320) (.node (some 384) (.node (some 232) (.node (some 38) (.node (some
  113) (.node (some 269) .nil .nil) .nil) (.node (some 380) (.node (some 12) .nil .nil) .nil))
  (.node (some 0) (.node (some 438) (.node (some 151) .nil .nil) .nil) (.node (some 293) (.node
  (some 268) .nil .nil) .nil))) (.node (some 360) (.node (some 313) (.node (some 299) (.node
  (some 397) .nil .nil) .nil) (.node (some 439) (.node (some 141) .nil .nil) .nil)) (.node (some
  323) (.node (some 252) (.node (some 350) .nil .nil) .nil) (.node (some 421) (.node (some 396)
  .nil .nil) .nil)))) (.node (some 110) (.node (some 296) (.node (some 249) (.node (some 235)
  (.node (some 333) .nil .nil) .nil) (.node (some 1) (.node (some 76) .nil .nil) .nil)) (.node
  (some 259) (.node (some 41) (.node (some 286) .nil .nil) .nil) (.node (some 357) (.node (some
  332) .nil .nil) .nil))) (.node (some 423) (.node (some 377) (.node (some 363) (.node (some 1)
  .nil .nil) .nil) (.node (some 1) (.node (some 204) .nil .nil) .nil)) (.node (some 387) (.node
  (some 316) (.node (some 414) .nil .nil) .nil) (.node (some 136) .nil .nil)))))) (.node (some
  272) (.node (some 304) (.node (some 368) (.node (some 147) (.node (some 165) (.node (some 119)
  (.node (some 253) .nil .nil) .nil) (.node (some 364) (.node (some 0) .nil .nil) .nil)) (.node
  (some 424) (.node (some 411) (.node (some 135) .nil .nil) .nil) (.node (some 277) (.node (some
  252) .nil .nil) .nil))) (.node (some 344) (.node (some 297) (.node (some 283) (.node (some
  381) .nil .nil) .nil) (.node (some 439) (.node (some 124) .nil .nil) .nil)) (.node (some 308)
  (.node (some 236) (.node (some 334) .nil .nil) .nil) (.node (some 405) (.node (some 380) .nil
  .nil) .nil)))) (.node (some 116) (.node (some 280) (.node (some 233) (.node (some 150) (.node
  (some 317) .nil .nil) .nil) (.node (some 427) (.node (some 61) .nil .nil) .nil)) (.node (some
  243) (.node (some 0) (.node (some 270) .nil .nil) .nil) (.node (some 341) (.node (some 316)
  .nil .nil) .nil))) (.node (some 408) (.node (some 361) (.node (some 347) (.node (some 125)
  .nil .nil) .nil) (.node (some 149) (.node (some 188) .nil .nil) .nil)) (.node (some 371)
  (.node (some 300) (.node (some 398) .nil .nil) .nil) (.node (some 439) .nil .nil))))) (.node
  (some 336) (.node (some 400) (.node (some 248) (.node (some 130) (.node (some 165) (.node
  (some 285) .nil .nil) .nil) (.node (some 396) (.node (some 28) .nil .nil) .nil)) (.node (some
  43) (.node (some 123) (.node (some 238) .nil .nil) .nil) (.node (some 309) (.node (some 284)
  .nil .nil) .nil))) (.node (some 376) (.node (some 329) (.node (some 315) (.node (some 413)
  .nil .nil) .nil) (.node (some 38) (.node (some 156) .nil .nil) .nil)) (.node (some 339) (.node
  (some 268) (.node (some 366) .nil .nil) .nil) (.node (some 121) (.node (some 412) .nil .nil)
  .nil)))) (.node (some 162) (.node (some 312) (.node (some 265) (.node (some 251) (.node (some
  349) .nil .nil) .nil) (.node (some 46) (.node (some 92) .nil .nil) .nil)) (.node (some 275)
  (.node (some 133) (.node (some 302) .nil .nil) .nil) (.node (some 373) (.node (some 348) .nil
  .nil) .nil))) (.node (some 120) (.node (some 393) (.node (some 379) (.node (some 1) .nil .nil)
  .nil) (.node (some 245) (.node (some 220) .nil .nil) .nil)) (.node (some 403) (.node (some
  332) (.node (some 429) .nil .nil) .nil) (.node (some 152) .nil .nil))))))))) (.node (some 1)
  (.node (some 1) (.node (some 1) (.node (some 246) (.node (some 278) (.node (some 342) (.node
  (some 0) (.node (some 126) (.node (some 410) (.node (some 0) .nil .nil) .nil) (.node (some
  338) (.node (some 435) .nil .nil) .nil)) (.node (some 399) (.node (some 385) (.node (some 33)
  .nil .nil) .nil) (.node (some 251) (.node (some 226) .nil .nil) .nil))) (.node (some 318)
  (.node (some 271) (.node (some 257) (.node (some 355) .nil .nil) .nil) (.node (some 1) (.node
  (some 98) .nil .nil) .nil)) (.node (some 282) (.node (some 139) (.node (some 308) .nil .nil)
  .nil) (.node (some 379) (.node (some 354) .nil .nil) .nil)))) (.node (some 406) (.node (some
  254) (.node (some 136) (.node (some 1) (.node (some 291) .nil .nil) .nil) (.node (some 402)
  (.node (some 34) .nil .nil) .nil)) (.node (some 1) (.node (some 0) (.node (some 244) .nil
  .nil) .nil) (.node (some 315) (.node (some 290) .nil .nil) .nil))) (.node (some 382) (.node
  (some 335) (.node (some 321) (.node (some 419) .nil .nil) .nil) (.node (some 44) (.node (some
  162) .nil .nil) .nil)) (.node (some 345) (.node (some 274) (.node (some 372) .nil .nil) .nil)
  (.node (some 127) (.node (some 418) .nil .nil) .nil))))) (.node (some 310) (.node (some 374)
  (.node (some 153) (.node (some 1) (.node (some 125) (.node (some 259) .nil .nil) .nil) (.node
  (some 370) (.node (some 2) .nil .nil) .nil)) (.node (some 430) (.node (some 417) (.node (some
  141) .nil .nil) .nil) (.node (some 283) (.node (some 258) .nil .nil) .nil))) (.node (some 350)
  (.node (some 303) (.node (some 289) (.node (some 387) .nil .nil) .nil) (.node (some 1) (.node
  (some 130) .nil .nil) .nil)) (.node (some 313) (.node (some 242) (.node (some 340) .nil .nil)
  .nil) (.node (some 411) (.node (some 386) .nil .nil) .nil)))) (.node (some 122) (.node (some
  286) (.node (some 239) (.node (some 156) (.node (some 323) .nil .nil) .nil) (.node (some 433)
  (.node (some 66) .nil .nil) .nil)) (.node (some 249) (.node (some 1) (.node (some 276) .nil
  .nil) .nil) (.node (some 347) (.node (some 323) .nil .nil) .nil))) (.node (some 414) (.node
  (some 367) (.node (some 353) (.node (some 109) .nil .nil) .nil) (.node (some 155) (.node (some
  194) .nil .nil) .nil)) (.node (some 377) (.node (some 306) (.node (some 404) .nil .nil) .nil)
  (.node (some 1) .nil .nil)))))) (.node (some 262) (.node (some 295) (.node (some 358) (.node
  (some 137) (.node (some 1) (.node (some 436) (.node (some 243) .nil .nil) .nil) (.node (some
  354) (.node (some 38) .nil .nil) .nil)) (.node (some 415) (.node (some 401) (.node (some 1)
  .nil .nil) .nil) (.node (some 267) (.node (some 242) .nil .nil) .nil))) (.node (some 334)
  (.node (some 287) (.node (some 273) (.node (some 371) .nil .nil) .nil) (.node (some 127)
  (.node (some 114) .nil .nil) .nil)) (.node (some 297) (.node (some 155) (.node (some 324) .nil
  .nil) .nil) (.node (some 395) (.node (some 370) .nil .nil) .nil)))) (.node (some 422) (.node
  (some 270) (.node (some 152) (.node (some 141) (.node (some 308) .nil .nil) .nil) (.node (some
  418) (.node (some 50) .nil .nil) .nil)) (.node (some 233) (.node (some 158) (.node (some 260)
  .nil .nil) .nil) (.node (some 331) (.node (some 306) .nil .nil) .nil))) (.node (some 398)
  (.node (some 351) (.node (some 337) (.node (some 1) .nil .nil) .nil) (.node (some 139) (.node
  (some 179) .nil .nil) .nil)) (.node (some 361) (.node (some 290) (.node (some 388) .nil .nil)
  .nil) (.node (some 1) (.node (some 434) .nil .nil) .nil))))) (.node (some 326) (.node (some
  390) (.node (some 238) (.node (some 44) (.node (some 1) (.node (some 275) .nil .nil) .nil)
  (.node (some 386) (.node (some 18) .nil .nil) .nil)) (.node (some 33) (.node (some 1) (.node
  (some 439) .nil .nil) .nil) (.node (some 299) (.node (some 274) .nil .nil) .nil))) (.node
  (some 366) (.node (some 319) (.node (some 305) (.node (some 403) .nil .nil) .nil) (.node (some
  1) (.node (some 146) .nil .nil) .nil)) (.node (some 329) (.node (some 258) (.node (some 356)
  .nil .nil) .nil) (.node (some 438) (.node (some 402) .nil .nil) .nil)))) (.node (some 0)
  (.node (some 302) (.node (some 255) (.node (some 241) (.node (some 339) .nil .nil) .nil)
  (.node (some 36) (.node (some 82) .nil .nil) .nil)) (.node (some 265) (.node (some 439) (.node
  (some 292) .nil .nil) .nil) (.node (some 363) (.node (some 338) .nil .nil) .nil))) (.node
  (some 1) (.node (some 383) (.node (some 370) (.node (some 160) .nil .nil) .nil) (.node (some
  235) (.node (some 210) .nil .nil) .nil)) (.node (some 393) (.node (some 323) (.node (some 420)
  .nil .nil) .nil) (.node (some 142) .nil .nil))))))) (.node (some 238) (.node (some 254) (.node
  (some 286) (.node (some 350) (.node (some 129) (.node (some 112) (.node (some 417) (.node
  (some 235) .nil .nil) .nil) (.node (some 346) (.node (some 1) .nil .nil) .nil)) (.node (some
  410) (.node (some 393) (.node (some 41) .nil .nil) .nil) (.node (some 259) (.node (some 234)
  .nil .nil) .nil))) (.node (some 326) (.node (some 279) (.node (some 265) (.node (some 363)
  .nil .nil) .nil) (.node (some 119) (.node (some 106) .nil .nil) .nil)) (.node (some 289)
  (.node (some 147) (.node (some 316) .nil .nil) .nil) (.node (some 387) (.node (some 362) .nil
  .nil) .nil)))) (.node (some 414) (.node (some 262) (.node (some 144) (.node (some 132) (.node
  (some 299) .nil .nil) .nil) (.node (some 410) (.node (some 42) .nil .nil) .nil)) (.node (some
  1) (.node (some 439) (.node (some 252) .nil .nil) .nil) (.node (some 323) (.node (some 298)
  .nil .nil) .nil))) (.node (some 390) (.node (some 343) (.node (some 329) (.node (some 438)
  .nil .nil) .nil) (.node (some 131) (.node (some 170) .nil .nil) .nil)) (.node (some 353)
  (.node (some 282) (.node (some 380) .nil .nil) .nil) (.node (some 113) (.node (some 426) .nil
  .nil) .nil))))) (.node (some 318) (.node (some 382) (.node (some 1) (.node (some 36) (.node
  (some 111) (.node (some 267) .nil .nil) .nil) (.node (some 378) (.node (some 10) .nil .nil)
  .nil)) (.node (some 438) (.node (some 436) (.node (some 149) .nil .nil) .nil) (.node (some
  291) (.node (some 266) .nil .nil) .nil))) (.node (some 358) (.node (some 311) (.node (some
  297) (.node (some 395) .nil .nil) .nil) (.node (some 165) (.node (some 138) .nil .nil) .nil))
  (.node (some 321) (.node (some 250) (.node (some 348) .nil .nil) .nil) (.node (some 419)
  (.node (some 394) .nil .nil) .nil)))) (.node (some 1) (.node (some 295) (.node (some 247)
  (.node (some 233) (.node (some 331) .nil .nil) .nil) (.node (some 1) (.node (some 74) .nil
  .nil) .nil)) (.node (some 257) (.node (some 39) (.node (some 284) .nil .nil) .nil) (.node
  (some 355) (.node (some 330) .nil .nil) .nil))) (.node (some 422) (.node (some 375) (.node
  (some 361) (.node (some 1) .nil .nil) .nil) (.node (some 1) (.node (some 202) .nil .nil)
  .nil)) (.node (some 385) (.node (some 314) (.node (some 412) .nil .nil) .nil) (.node (some
  134) .nil .nil)))))) (.node (some 270) (.node (some 302) (.node (some 366) (.node (some 145)
  (.node (some 163) (.node (some 117) (.node (some 251) .nil .nil) .nil) (.node (some 362)
  (.node (some 46) .nil .nil) .nil)) (.node (some 423) (.node (some 410) (.node (some 133) .nil
  .nil) .nil) (.node (some 275) (.node (some 250) .nil .nil) .nil))) (.node (some 342) (.node
  (some 295) (.node (some 282) (.node (some 379) .nil .nil) .nil) (.node (some 113) (.node (some
  122) .nil .nil) .nil)) (.node (some 305) (.node (some 234) (.node (some 332) .nil .nil) .nil)
  (.node (some 403) (.node (some 378) .nil .nil) .nil)))) (.node (some 1) (.node (some 278)
  (.node (some 1) (.node (some 148) (.node (some 315) .nil .nil) .nil) (.node (some 425) (.node
  (some 58) .nil .nil) .nil)) (.node (some 241) (.node (some 166) (.node (some 268) .nil .nil)
  .nil) (.node (some 339) (.node (some 314) .nil .nil) .nil))) (.node (some 406) (.node (some
  359) (.node (some 345) (.node (some 123) .nil .nil) .nil) (.node (some 147) (.node (some 186)
  .nil .nil) .nil)) (.node (some 370) (.node (some 298) (.node (some 396) .nil .nil) .nil)
  (.node (some 165) .nil .nil))))) (.node (some 334) (.node (some 398) (.node (some 246) (.node
  (some 1) (.node (some 163) (.node (some 283) .nil .nil) .nil) (.node (some 394) (.node (some
  26) .nil .nil) .nil)) (.node (some 41) (.node (some 121) (.node (some 236) .nil .nil) .nil)
  (.node (some 308) (.node (some 282) .nil .nil) .nil))) (.node (some 374) (.node (some 328)
  (.node (some 313) (.node (some 411) .nil .nil) .nil) (.node (some 36) (.node (some 154) .nil
  .nil) .nil)) (.node (some 337) (.node (some 266) (.node (some 364) .nil .nil) .nil) (.node
  (some 119) (.node (some 410) .nil .nil) .nil)))) (.node (some 160) (.node (some 310) (.node
  (some 263) (.node (some 249) (.node (some 347) .nil .nil) .nil) (.node (some 44) (.node (some
  90) .nil .nil) .nil)) (.node (some 273) (.node (some 131) (.node (some 300) .nil .nil) .nil)
  (.node (some 371) (.node (some 346) .nil .nil) .nil))) (.node (some 118) (.node (some 391)
  (.node (some 377) (.node (some 0) .nil .nil) .nil) (.node (some 243) (.node (some 218) .nil
  .nil) .nil)) (.node (some 401) (.node (some 330) (.node (some 427) .nil .nil) .nil) (.node
  (some 150) .nil .nil)))))))) (.node (some 1) (.node (some 234) (.node (some 250) (.node (some
  282) (.node (some 346) (.node (some 1) (.node (some 1) (.node (some 413) (.node (some 1) .nil
  .nil) .nil) (.node (some 342) (.node (some 439) .nil .nil) .nil)) (.node (some 403) (.node
  (some 389) (.node (some 37) .nil .nil) .nil) (.node (some 255) (.node (some 230) .nil .nil)
  .nil))) (.node (some 323) (.node (some 275) (.node (some 261) (.node (some 359) .nil .nil)
  .nil) (.node (some 1) (.node (some 102) .nil .nil) .nil)) (.node (some 285) (.node (some 143)
  (.node (some 312) .nil .nil) .nil) (.node (some 383) (.node (some 358) .nil .nil) .nil))))
  (.node (some 410) (.node (some 258) (.node (some 141) (.node (some 1) (.node (some 295) .nil
  .nil) .nil) (.node (some 406) (.node (some 38) .nil .nil) .nil)) (.node (some 1) (.node (some
  111) (.node (some 248) .nil .nil) .nil) (.node (some 319) (.node (some 295) .nil .nil) .nil)))
  (.node (some 386) (.node (some 339) (.node (some 325) (.node (some 423) .nil .nil) .nil)
  (.node (some 0) (.node (some 166) .nil .nil) .nil)) (.node (some 349) (.node (some 278) (.node
  (some 376) .nil .nil) .nil) (.node (some 109) (.node (some 422) .nil .nil) .nil))))) (.node
  (some 314) (.node (some 378) (.node (some 439) (.node (some 1) (.node (some 0) (.node (some
  263) .nil .nil) .nil) (.node (some 374) (.node (some 6) .nil .nil) .nil)) (.node (some 434)
  (.node (some 421) (.node (some 145) .nil .nil) .nil) (.node (some 287) (.node (some 262) .nil
  .nil) .nil))) (.node (some 354) (.node (some 308) (.node (some 293) (.node (some 391) .nil
  .nil) .nil) (.node (some 161) (.node (some 134) .nil .nil) .nil)) (.node (some 317) (.node
  (some 246) (.node (some 344) .nil .nil) .nil) (.node (some 415) (.node (some 390) .nil .nil)
  .nil)))) (.node (some 126) (.node (some 290) (.node (some 243) (.node (some 1) (.node (some
  328) .nil .nil) .nil) (.node (some 437) (.node (some 70) .nil .nil) .nil)) (.node (some 253)
  (.node (some 35) (.node (some 280) .nil .nil) .nil) (.node (some 351) (.node (some 326) .nil
  .nil) .nil))) (.node (some 418) (.node (some 371) (.node (some 357) (.node (some 113) .nil
  .nil) .nil) (.node (some 1) (.node (some 198) .nil .nil) .nil)) (.node (some 381) (.node (some
  310) (.node (some 408) .nil .nil) .nil) (.node (some 130) .nil .nil)))))) (.node (some 266)
  (.node (some 298) (.node (some 362) (.node (some 141) (.node (some 159) (.node (some 0) (.node
  (some 247) .nil .nil) .nil) (.node (some 358) (.node (some 42) .nil .nil) .nil)) (.node (some
  419) (.node (some 405) (.node (some 129) .nil .nil) .nil) (.node (some 271) (.node (some 246)
  .nil .nil) .nil))) (.node (some 338) (.node (some 291) (.node (some 277) (.node (some 375)
  .nil .nil) .nil) (.node (some 109) (.node (some 118) .nil .nil) .nil)) (.node (some 301)
  (.node (some 1) (.node (some 328) .nil .nil) .nil) (.node (some 399) (.node (some 374) .nil
  .nil) .nil)))) (.node (some 437) (.node (some 274) (.node (some 156) (.node (some 144) (.node
  (some 311) .nil .nil) .nil) (.node (some 422) (.node (some 54) .nil .nil) .nil)) (.node (some
  237) (.node (some 162) (.node (some 264) .nil .nil) .nil) (.node (some 335) (.node (some 310)
  .nil .nil) .nil))) (.node (some 402) (.node (some 355) (.node (some 341) (.node (some 119)
  .nil .nil) .nil) (.node (some 143) (.node (some 182) .nil .nil) .nil)) (.node (some 365)
  (.node (some 295) (.node (some 393) .nil .nil) .nil) (.node (some 161) (.node (some 438) .nil
  .nil) .nil))))) (.node (some 330) (.node (some 394) (.node (some 242) (.node (some 0) (.node
  (some 159) (.node (some 279) .nil .nil) .nil) (.node (some 390) (.node (some 22) .nil .nil)
  .nil)) (.node (some 37) (.node (some 117) (.node (some 232) .nil .nil) .nil) (.node (some 303)
  (.node (some 278) .nil .nil) .nil))) (.node (some 370) (.node (some 323) (.node (some 309)
  (.node (some 410) .nil .nil) .nil) (.node (some 1) (.node (some 150) .nil .nil) .nil)) (.node
  (some 333) (.node (some 262) (.node (some 360) .nil .nil) .nil) (.node (some 1) (.node (some
  406) .nil .nil) .nil)))) (.node (some 1) (.node (some 306) (.node (some 259) (.node (some 245)
  (.node (some 343) .nil .nil) .nil) (.node (some 40) (.node (some 86) .nil .nil) .nil)) (.node
  (some 269) (.node (some 1) (.node (some 296) .nil .nil) .nil) (.node (some 367) (.node (some
  342) .nil .nil) .nil))) (.node (some 1) (.node (some 387) (.node (some 373) (.node (some 164)
  .nil .nil) .nil) (.node (some 239) (.node (some 214) .nil .nil) .nil)) (.node (some 397)
  (.node (some 326) (.node (some 423) .nil .nil) .nil) (.node (some 146) .nil .nil))))))) (.node
  (some 242) (.node (some 258) (.node (some 290) (.node (some 354) (.node (some 133) (.node
  (some 0) (.node (some 421) (.node (some 239) .nil .nil) .nil) (.node (some 350) (.node (some
  34) .nil .nil) .nil)) (.node (some 411) (.node (some 397) (.node (some 45) .nil .nil) .nil)
  (.node (some 263) (.node (some 238) .nil .nil) .nil))) (.node (some 330) (.node (some 283)
  (.node (some 269) (.node (some 367) .nil .nil) .nil) (.node (some 123) (.node (some 110) .nil
  .nil) .nil)) (.node (some 293) (.node (some 151) (.node (some 320) .nil .nil) .nil) (.node
  (some 391) (.node (some 366) .nil .nil) .nil)))) (.node (some 418) (.node (some 266) (.node
  (some 148) (.node (some 136) (.node (some 303) .nil .nil) .nil) (.node (some 414) (.node (some
  46) .nil .nil) .nil)) (.node (some 1) (.node (some 1) (.node (some 256) .nil .nil) .nil)
  (.node (some 328) (.node (some 302) .nil .nil) .nil))) (.node (some 394) (.node (some 347)
  (.node (some 333) (.node (some 1) .nil .nil) .nil) (.node (some 135) (.node (some 174) .nil
  .nil) .nil)) (.node (some 357) (.node (some 286) (.node (some 384) .nil .nil) .nil) (.node
  (some 1) (.node (some 430) .nil .nil) .nil))))) (.node (some 323) (.node (some 386) (.node
  (some 234) (.node (some 40) (.node (some 439) (.node (some 271) .nil .nil) .nil) (.node (some
  382) (.node (some 14) .nil .nil) .nil)) (.node (some 1) (.node (some 0) (.node (some 153) .nil
  .nil) .nil) (.node (some 295) (.node (some 270) .nil .nil) .nil))) (.node (some 362) (.node
  (some 315) (.node (some 301) (.node (some 399) .nil .nil) .nil) (.node (some 1) (.node (some
  142) .nil .nil) .nil)) (.node (some 325) (.node (some 254) (.node (some 352) .nil .nil) .nil)
  (.node (some 423) (.node (some 398) .nil .nil) .nil)))) (.node (some 112) (.node (some 298)
  (.node (some 251) (.node (some 237) (.node (some 335) .nil .nil) .nil) (.node (some 1) (.node
  (some 78) .nil .nil) .nil)) (.node (some 261) (.node (some 43) (.node (some 288) .nil .nil)
  .nil) (.node (some 359) (.node (some 334) .nil .nil) .nil))) (.node (some 437) (.node (some
  379) (.node (some 365) (.node (some 1) .nil .nil) .nil) (.node (some 1) (.node (some 206) .nil
  .nil) .nil)) (.node (some 389) (.node (some 318) (.node (some 416) .nil .nil) .nil) (.node
  (some 138) .nil .nil)))))) (.node (some 274) (.node (some 306) (.node (some 370) (.node (some
  149) (.node (some 439) (.node (some 121) (.node (some 255) .nil .nil) .nil) (.node (some 366)
  (.node (some 1) .nil .nil) .nil)) (.node (some 426) (.node (some 413) (.node (some 137) .nil
  .nil) .nil) (.node (some 279) (.node (some 254) .nil .nil) .nil))) (.node (some 346) (.node
  (some 299) (.node (some 285) (.node (some 383) .nil .nil) .nil) (.node (some 1) (.node (some
  126) .nil .nil) .nil)) (.node (some 309) (.node (some 238) (.node (some 336) .nil .nil) .nil)
  (.node (some 410) (.node (some 382) .nil .nil) .nil)))) (.node (some 118) (.node (some 282)
  (.node (some 235) (.node (some 152) (.node (some 319) .nil .nil) .nil) (.node (some 429)
  (.node (some 62) .nil .nil) .nil)) (.node (some 245) (.node (some 1) (.node (some 272) .nil
  .nil) .nil) (.node (some 343) (.node (some 318) .nil .nil) .nil))) (.node (some 410) (.node
  (some 363) (.node (some 349) (.node (some 127) .nil .nil) .nil) (.node (some 151) (.node (some
  190) .nil .nil) .nil)) (.node (some 373) (.node (some 302) (.node (some 400) .nil .nil) .nil)
  (.node (some 1) .nil .nil))))) (.node (some 338) (.node (some 402) (.node (some 250) (.node
  (some 132) (.node (some 439) (.node (some 287) .nil .nil) .nil) (.node (some 398) (.node (some
  30) .nil .nil) .nil)) (.node (some 45) (.node (some 125) (.node (some 240) .nil .nil) .nil)
  (.node (some 311) (.node (some 286) .nil .nil) .nil))) (.node (some 378) (.node (some 331)
  (.node (some 317) (.node (some 415) .nil .nil) .nil) (.node (some 40) (.node (some 158) .nil
  .nil) .nil)) (.node (some 341) (.node (some 270) (.node (some 368) .nil .nil) .nil) (.node
  (some 123) (.node (some 414) .nil .nil) .nil)))) (.node (some 164) (.node (some 314) (.node
  (some 267) (.node (some 253) (.node (some 351) .nil .nil) .nil) (.node (some 0) (.node (some
  94) .nil .nil) .nil)) (.node (some 277) (.node (some 135) (.node (some 304) .nil .nil) .nil)
  (.node (some 375) (.node (some 350) .nil .nil) .nil))) (.node (some 122) (.node (some 395)
  (.node (some 381) (.node (some 1) .nil .nil) .nil) (.node (some 247) (.node (some 222) .nil
  .nil) .nil)) (.node (some 405) (.node (some 334) (.node (some 431) .nil .nil) .nil) (.node
  (some 154) .nil .nil)))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some 1)
  (.node (some 245) (.node (some 277) (.node (some 341) (.node (some 439) (.node (some 125)
  (.node (some 408) (.node (some 439) .nil .nil) .nil) (.node (some 337) (.node (some 434) .nil
  .nil) .nil)) (.node (some 398) (.node (some 384) (.node (some 1) .nil .nil) .nil) (.node (some
  250) (.node (some 225) .nil .nil) .nil))) (.node (some 317) (.node (some 270) (.node (some
  256) (.node (some 354) .nil .nil) .nil) (.node (some 1) (.node (some 97) .nil .nil) .nil))
  (.node (some 280) (.node (some 138) (.node (some 308) .nil .nil) .nil) (.node (some 378)
  (.node (some 353) .nil .nil) .nil)))) (.node (some 405) (.node (some 253) (.node (some 135)
  (.node (some 1) (.node (some 290) .nil .nil) .nil) (.node (some 401) (.node (some 33) .nil
  .nil) .nil)) (.node (some 0) (.node (some 439) (.node (some 243) .nil .nil) .nil) (.node (some
  314) (.node (some 289) .nil .nil) .nil))) (.node (some 381) (.node (some 334) (.node (some
  320) (.node (some 418) .nil .nil) .nil) (.node (some 43) (.node (some 161) .nil .nil) .nil))
  (.node (some 344) (.node (some 273) (.node (some 371) .nil .nil) .nil) (.node (some 126)
  (.node (some 417) .nil .nil) .nil))))) (.node (some 309) (.node (some 373) (.node (some 152)
  (.node (some 1) (.node (some 124) (.node (some 258) .nil .nil) .nil) (.node (some 370) (.node
  (some 1) .nil .nil) .nil)) (.node (some 429) (.node (some 416) (.node (some 141) .nil .nil)
  .nil) (.node (some 282) (.node (some 257) .nil .nil) .nil))) (.node (some 349) (.node (some
  302) (.node (some 288) (.node (some 386) .nil .nil) .nil) (.node (some 1) (.node (some 129)
  .nil .nil) .nil)) (.node (some 312) (.node (some 241) (.node (some 339) .nil .nil) .nil)
  (.node (some 410) (.node (some 385) .nil .nil) .nil)))) (.node (some 121) (.node (some 285)
  (.node (some 238) (.node (some 155) (.node (some 323) .nil .nil) .nil) (.node (some 432)
  (.node (some 65) .nil .nil) .nil)) (.node (some 248) (.node (some 1) (.node (some 275) .nil
  .nil) .nil) (.node (some 346) (.node (some 321) .nil .nil) .nil))) (.node (some 413) (.node
  (some 366) (.node (some 352) (.node (some 1) .nil .nil) .nil) (.node (some 154) (.node (some
  193) .nil .nil) .nil)) (.node (some 376) (.node (some 305) (.node (some 403) .nil .nil) .nil)
  (.node (some 1) .nil .nil)))))) (.node (some 261) (.node (some 293) (.node (some 357) (.node
  (some 136) (.node (some 1) (.node (some 423) (.node (some 242) .nil .nil) .nil) (.node (some
  353) (.node (some 37) .nil .nil) .nil)) (.node (some 414) (.node (some 400) (.node (some 0)
  .nil .nil) .nil) (.node (some 266) (.node (some 241) .nil .nil) .nil))) (.node (some 333)
  (.node (some 286) (.node (some 272) (.node (some 370) .nil .nil) .nil) (.node (some 126)
  (.node (some 113) .nil .nil) .nil)) (.node (some 296) (.node (some 154) (.node (some 323) .nil
  .nil) .nil) (.node (some 394) (.node (some 370) .nil .nil) .nil)))) (.node (some 421) (.node
  (some 269) (.node (some 151) (.node (some 139) (.node (some 306) .nil .nil) .nil) (.node (some
  417) (.node (some 49) .nil .nil) .nil)) (.node (some 232) (.node (some 1) (.node (some 259)
  .nil .nil) .nil) (.node (some 330) (.node (some 305) .nil .nil) .nil))) (.node (some 397)
  (.node (some 350) (.node (some 336) (.node (some 1) .nil .nil) .nil) (.node (some 138) (.node
  (some 177) .nil .nil) .nil)) (.node (some 360) (.node (some 289) (.node (some 387) .nil .nil)
  .nil) (.node (some 1) (.node (some 433) .nil .nil) .nil))))) (.node (some 325) (.node (some
  389) (.node (some 237) (.node (some 43) (.node (some 1) (.node (some 274) .nil .nil) .nil)
  (.node (some 385) (.node (some 17) .nil .nil) .nil)) (.node (some 1) (.node (some 1) (.node
  (some 156) .nil .nil) .nil) (.node (some 298) (.node (some 273) .nil .nil) .nil))) (.node
  (some 365) (.node (some 318) (.node (some 304) (.node (some 402) .nil .nil) .nil) (.node (some
  1) (.node (some 145) .nil .nil) .nil)) (.node (some 328) (.node (some 257) (.node (some 355)
  .nil .nil) .nil) (.node (some 437) (.node (some 401) .nil .nil) .nil)))) (.node (some 439)
  (.node (some 301) (.node (some 254) (.node (some 240) (.node (some 338) .nil .nil) .nil)
  (.node (some 35) (.node (some 81) .nil .nil) .nil)) (.node (some 264) (.node (some 46) (.node
  (some 291) .nil .nil) .nil) (.node (some 362) (.node (some 337) .nil .nil) .nil))) (.node
  (some 0) (.node (some 382) (.node (some 368) (.node (some 159) .nil .nil) .nil) (.node (some
  234) (.node (some 209) .nil .nil) .nil)) (.node (some 393) (.node (some 321) (.node (some 419)
  .nil .nil) .nil) (.node (some 141) .nil .nil))))))) (.node (some 237) (.node (some 253) (.node
  (some 285) (.node (some 349) (.node (some 1) (.node (some 111) (.node (some 416) (.node (some
  234) .nil .nil) .nil) (.node (some 345) (.node (some 1) .nil .nil) .nil)) (.node (some 406)
  (.node (some 393) (.node (some 40) .nil .nil) .nil) (.node (some 258) (.node (some 233) .nil
  .nil) .nil))) (.node (some 325) (.node (some 278) (.node (some 264) (.node (some 362) .nil
  .nil) .nil) (.node (some 118) (.node (some 105) .nil .nil) .nil)) (.node (some 288) (.node
  (some 146) (.node (some 315) .nil .nil) .nil) (.node (some 386) (.node (some 361) .nil .nil)
  .nil)))) (.node (some 413) (.node (some 261) (.node (some 143) (.node (some 131) (.node (some
  298) .nil .nil) .nil) (.node (some 410) (.node (some 41) .nil .nil) .nil)) (.node (some 1)
  (.node (some 114) (.node (some 251) .nil .nil) .nil) (.node (some 323) (.node (some 297) .nil
  .nil) .nil))) (.node (some 389) (.node (some 342) (.node (some 328) (.node (some 437) .nil
  .nil) .nil) (.node (some 130) (.node (some 169) .nil .nil) .nil)) (.node (some 352) (.node
  (some 282) (.node (some 379) .nil .nil) .nil) (.node (some 112) (.node (some 425) .nil .nil)
  .nil))))) (.node (some 317) (.node (some 381) (.node (some 1) (.node (some 35) (.node (some
  110) (.node (some 266) .nil .nil) .nil) (.node (some 377) (.node (some 9) .nil .nil) .nil))
  (.node (some 437) (.node (some 423) (.node (some 148) .nil .nil) .nil) (.node (some 290)
  (.node (some 265) .nil .nil) .nil))) (.node (some 357) (.node (some 310) (.node (some 296)
  (.node (some 394) .nil .nil) .nil) (.node (some 164) (.node (some 137) .nil .nil) .nil))
  (.node (some 320) (.node (some 249) (.node (some 347) .nil .nil) .nil) (.node (some 418)
  (.node (some 393) .nil .nil) .nil)))) (.node (some 0) (.node (some 293) (.node (some 246)
  (.node (some 232) (.node (some 330) .nil .nil) .nil) (.node (some 0) (.node (some 74) .nil
  .nil) .nil)) (.node (some 256) (.node (some 38) (.node (some 283) .nil .nil) .nil) (.node
  (some 354) (.node (some 329) .nil .nil) .nil))) (.node (some 421) (.node (some 374) (.node
  (some 360) (.node (some 0) .nil .nil) .nil) (.node (some 1) (.node (some 201) .nil .nil)
  .nil)) (.node (some 384) (.node (some 313) (.node (some 411) .nil .nil) .nil) (.node (some
  133) .nil .nil)))))) (.node (some 269) (.node (some 301) (.node (some 365) (.node (some 144)
  (.node (some 162) (.node (some 116) (.node (some 250) .nil .nil) .nil) (.node (some 361)
  (.node (some 45) .nil .nil) .nil)) (.node (some 422) (.node (some 408) (.node (some 132) .nil
  .nil) .nil) (.node (some 274) (.node (some 249) .nil .nil) .nil))) (.node (some 341) (.node
  (some 295) (.node (some 280) (.node (some 378) .nil .nil) .nil) (.node (some 112) (.node (some
  121) .nil .nil) .nil)) (.node (some 304) (.node (some 233) (.node (some 331) .nil .nil) .nil)
  (.node (some 402) (.node (some 377) .nil .nil) .nil)))) (.node (some 0) (.node (some 277)
  (.node (some 1) (.node (some 147) (.node (some 314) .nil .nil) .nil) (.node (some 424) (.node
  (some 57) .nil .nil) .nil)) (.node (some 240) (.node (some 165) (.node (some 267) .nil .nil)
  .nil) (.node (some 338) (.node (some 313) .nil .nil) .nil))) (.node (some 405) (.node (some
  358) (.node (some 344) (.node (some 122) .nil .nil) .nil) (.node (some 146) (.node (some 185)
  .nil .nil) .nil)) (.node (some 368) (.node (some 297) (.node (some 395) .nil .nil) .nil)
  (.node (some 164) .nil .nil))))) (.node (some 333) (.node (some 397) (.node (some 245) (.node
  (some 1) (.node (some 162) (.node (some 282) .nil .nil) .nil) (.node (some 393) (.node (some
  25) .nil .nil) .nil)) (.node (some 40) (.node (some 120) (.node (some 235) .nil .nil) .nil)
  (.node (some 306) (.node (some 282) .nil .nil) .nil))) (.node (some 373) (.node (some 326)
  (.node (some 312) (.node (some 410) .nil .nil) .nil) (.node (some 35) (.node (some 153) .nil
  .nil) .nil)) (.node (some 336) (.node (some 265) (.node (some 363) .nil .nil) .nil) (.node
  (some 118) (.node (some 410) .nil .nil) .nil)))) (.node (some 159) (.node (some 309) (.node
  (some 262) (.node (some 248) (.node (some 346) .nil .nil) .nil) (.node (some 43) (.node (some
  90) .nil .nil) .nil)) (.node (some 272) (.node (some 130) (.node (some 299) .nil .nil) .nil)
  (.node (some 370) (.node (some 345) .nil .nil) .nil))) (.node (some 117) (.node (some 390)
  (.node (some 376) (.node (some 439) .nil .nil) .nil) (.node (some 242) (.node (some 217) .nil
  .nil) .nil)) (.node (some 400) (.node (some 329) (.node (some 426) .nil .nil) .nil) (.node
  (some 149) .nil .nil)))))))) (.node (some 1) (.node (some 233) (.node (some 249) (.node (some
  282) (.node (some 345) (.node (some 1) (.node (some 0) (.node (some 412) (.node (some 1) .nil
  .nil) .nil) (.node (some 341) (.node (some 438) .nil .nil) .nil)) (.node (some 402) (.node
  (some 388) (.node (some 36) .nil .nil) .nil) (.node (some 254) (.node (some 229) .nil .nil)
  .nil))) (.node (some 321) (.node (some 274) (.node (some 260) (.node (some 358) .nil .nil)
  .nil) (.node (some 1) (.node (some 101) .nil .nil) .nil)) (.node (some 284) (.node (some 142)
  (.node (some 311) .nil .nil) .nil) (.node (some 382) (.node (some 357) .nil .nil) .nil))))
  (.node (some 410) (.node (some 257) (.node (some 139) (.node (some 1) (.node (some 295) .nil
  .nil) .nil) (.node (some 405) (.node (some 37) .nil .nil) .nil)) (.node (some 1) (.node (some
  110) (.node (some 247) .nil .nil) .nil) (.node (some 318) (.node (some 293) .nil .nil) .nil)))
  (.node (some 385) (.node (some 338) (.node (some 324) (.node (some 422) .nil .nil) .nil)
  (.node (some 439) (.node (some 165) .nil .nil) .nil)) (.node (some 348) (.node (some 277)
  (.node (some 375) .nil .nil) .nil) (.node (some 1) (.node (some 421) .nil .nil) .nil)))))
  (.node (some 313) (.node (some 377) (.node (some 156) (.node (some 1) (.node (some 439) (.node
  (some 262) .nil .nil) .nil) (.node (some 373) (.node (some 5) .nil .nil) .nil)) (.node (some
  433) (.node (some 420) (.node (some 144) .nil .nil) .nil) (.node (some 286) (.node (some 261)
  .nil .nil) .nil))) (.node (some 353) (.node (some 306) (.node (some 292) (.node (some 390)
  .nil .nil) .nil) (.node (some 160) (.node (some 133) .nil .nil) .nil)) (.node (some 316)
  (.node (some 245) (.node (some 343) .nil .nil) .nil) (.node (some 414) (.node (some 389) .nil
  .nil) .nil)))) (.node (some 125) (.node (some 289) (.node (some 242) (.node (some 1) (.node
  (some 326) .nil .nil) .nil) (.node (some 436) (.node (some 69) .nil .nil) .nil)) (.node (some
  252) (.node (some 34) (.node (some 279) .nil .nil) .nil) (.node (some 350) (.node (some 325)
  .nil .nil) .nil))) (.node (some 417) (.node (some 370) (.node (some 356) (.node (some 112)
  .nil .nil) .nil) (.node (some 0) (.node (some 197) .nil .nil) .nil)) (.node (some 380) (.node
  (some 309) (.node (some 410) .nil .nil) .nil) (.node (some 129) .nil .nil)))))) (.node (some
  265) (.node (some 297) (.node (some 361) (.node (some 141) (.node (some 158) (.node (some 439)
  (.node (some 246) .nil .nil) .nil) (.node (some 357) (.node (some 41) .nil .nil) .nil)) (.node
  (some 418) (.node (some 404) (.node (some 1) .nil .nil) .nil) (.node (some 270) (.node (some
  245) .nil .nil) .nil))) (.node (some 337) (.node (some 290) (.node (some 276) (.node (some
  374) .nil .nil) .nil) (.node (some 1) (.node (some 117) .nil .nil) .nil)) (.node (some 300)
  (.node (some 0) (.node (some 328) .nil .nil) .nil) (.node (some 398) (.node (some 373) .nil
  .nil) .nil)))) (.node (some 436) (.node (some 273) (.node (some 155) (.node (some 143) (.node
  (some 310) .nil .nil) .nil) (.node (some 421) (.node (some 53) .nil .nil) .nil)) (.node (some
  236) (.node (some 161) (.node (some 263) .nil .nil) .nil) (.node (some 334) (.node (some 309)
  .nil .nil) .nil))) (.node (some 401) (.node (some 354) (.node (some 340) (.node (some 118)
  .nil .nil) .nil) (.node (some 142) (.node (some 181) .nil .nil) .nil)) (.node (some 364)
  (.node (some 293) (.node (some 391) .nil .nil) .nil) (.node (some 160) (.node (some 437) .nil
  .nil) .nil))))) (.node (some 329) (.node (some 393) (.node (some 241) (.node (some 439) (.node
  (some 158) (.node (some 278) .nil .nil) .nil) (.node (some 389) (.node (some 21) .nil .nil)
  .nil)) (.node (some 36) (.node (some 116) (.node (some 1) .nil .nil) .nil) (.node (some 302)
  (.node (some 277) .nil .nil) .nil))) (.node (some 370) (.node (some 323) (.node (some 308)
  (.node (some 406) .nil .nil) .nil) (.node (some 1) (.node (some 149) .nil .nil) .nil)) (.node
  (some 332) (.node (some 261) (.node (some 359) .nil .nil) .nil) (.node (some 1) (.node (some
  405) .nil .nil) .nil)))) (.node (some 1) (.node (some 305) (.node (some 258) (.node (some 244)
  (.node (some 342) .nil .nil) .nil) (.node (some 39) (.node (some 85) .nil .nil) .nil)) (.node
  (some 268) (.node (some 1) (.node (some 295) .nil .nil) .nil) (.node (some 366) (.node (some
  341) .nil .nil) .nil))) (.node (some 1) (.node (some 386) (.node (some 372) (.node (some 163)
  .nil .nil) .nil) (.node (some 238) (.node (some 213) .nil .nil) .nil)) (.node (some 396)
  (.node (some 325) (.node (some 423) .nil .nil) .nil) (.node (some 145) .nil .nil))))))) (.node
  (some 241) (.node (some 257) (.node (some 289) (.node (some 353) (.node (some 132) (.node
  (some 439) (.node (some 420) (.node (some 238) .nil .nil) .nil) (.node (some 349) (.node (some
  33) .nil .nil) .nil)) (.node (some 410) (.node (some 396) (.node (some 44) .nil .nil) .nil)
  (.node (some 262) (.node (some 237) .nil .nil) .nil))) (.node (some 329) (.node (some 282)
  (.node (some 268) (.node (some 366) .nil .nil) .nil) (.node (some 122) (.node (some 109) .nil
  .nil) .nil)) (.node (some 292) (.node (some 150) (.node (some 319) .nil .nil) .nil) (.node
  (some 390) (.node (some 365) .nil .nil) .nil)))) (.node (some 417) (.node (some 265) (.node
  (some 147) (.node (some 135) (.node (some 302) .nil .nil) .nil) (.node (some 413) (.node (some
  45) .nil .nil) .nil)) (.node (some 1) (.node (some 1) (.node (some 255) .nil .nil) .nil)
  (.node (some 326) (.node (some 301) .nil .nil) .nil))) (.node (some 393) (.node (some 346)
  (.node (some 332) (.node (some 1) .nil .nil) .nil) (.node (some 134) (.node (some 173) .nil
  .nil) .nil)) (.node (some 356) (.node (some 285) (.node (some 383) .nil .nil) .nil) (.node
  (some 0) (.node (some 429) .nil .nil) .nil))))) (.node (some 321) (.node (some 385) (.node
  (some 233) (.node (some 39) (.node (some 114) (.node (some 270) .nil .nil) .nil) (.node (some
  381) (.node (some 13) .nil .nil) .nil)) (.node (some 1) (.node (some 439) (.node (some 152)
  .nil .nil) .nil) (.node (some 295) (.node (some 269) .nil .nil) .nil))) (.node (some 361)
  (.node (some 314) (.node (some 300) (.node (some 398) .nil .nil) .nil) (.node (some 0) (.node
  (some 141) .nil .nil) .nil)) (.node (some 324) (.node (some 253) (.node (some 351) .nil .nil)
  .nil) (.node (some 422) (.node (some 397) .nil .nil) .nil)))) (.node (some 111) (.node (some
  297) (.node (some 250) (.node (some 236) (.node (some 334) .nil .nil) .nil) (.node (some 1)
  (.node (some 77) .nil .nil) .nil)) (.node (some 260) (.node (some 42) (.node (some 287) .nil
  .nil) .nil) (.node (some 358) (.node (some 333) .nil .nil) .nil))) (.node (some 436) (.node
  (some 378) (.node (some 364) (.node (some 1) .nil .nil) .nil) (.node (some 1) (.node (some
  205) .nil .nil) .nil)) (.node (some 388) (.node (some 317) (.node (some 415) .nil .nil) .nil)
  (.node (some 137) .nil .nil)))))) (.node (some 273) (.node (some 305) (.node (some 370) (.node
  (some 148) (.node (some 166) (.node (some 120) (.node (some 254) .nil .nil) .nil) (.node (some
  365) (.node (some 1) .nil .nil) .nil)) (.node (some 425) (.node (some 412) (.node (some 136)
  .nil .nil) .nil) (.node (some 278) (.node (some 253) .nil .nil) .nil))) (.node (some 345)
  (.node (some 298) (.node (some 284) (.node (some 382) .nil .nil) .nil) (.node (some 0) (.node
  (some 125) .nil .nil) .nil)) (.node (some 308) (.node (some 237) (.node (some 335) .nil .nil)
  .nil) (.node (some 406) (.node (some 381) .nil .nil) .nil)))) (.node (some 117) (.node (some
  282) (.node (some 234) (.node (some 151) (.node (some 318) .nil .nil) .nil) (.node (some 428)
  (.node (some 61) .nil .nil) .nil)) (.node (some 244) (.node (some 1) (.node (some 271) .nil
  .nil) .nil) (.node (some 342) (.node (some 317) .nil .nil) .nil))) (.node (some 410) (.node
  (some 362) (.node (some 348) (.node (some 126) .nil .nil) .nil) (.node (some 150) (.node (some
  189) .nil .nil) .nil)) (.node (some 372) (.node (some 301) (.node (some 399) .nil .nil) .nil)
  (.node (some 0) .nil .nil))))) (.node (some 337) (.node (some 401) (.node (some 249) (.node
  (some 131) (.node (some 166) (.node (some 286) .nil .nil) .nil) (.node (some 397) (.node (some
  29) .nil .nil) .nil)) (.node (some 44) (.node (some 124) (.node (some 239) .nil .nil) .nil)
  (.node (some 310) (.node (some 285) .nil .nil) .nil))) (.node (some 377) (.node (some 330)
  (.node (some 316) (.node (some 414) .nil .nil) .nil) (.node (some 39) (.node (some 157) .nil
  .nil) .nil)) (.node (some 340) (.node (some 269) (.node (some 367) .nil .nil) .nil) (.node
  (some 122) (.node (some 413) .nil .nil) .nil)))) (.node (some 163) (.node (some 313) (.node
  (some 266) (.node (some 252) (.node (some 350) .nil .nil) .nil) (.node (some 439) (.node (some
  93) .nil .nil) .nil)) (.node (some 276) (.node (some 134) (.node (some 303) .nil .nil) .nil)
  (.node (some 374) (.node (some 349) .nil .nil) .nil))) (.node (some 121) (.node (some 394)
  (.node (some 380) (.node (some 1) .nil .nil) .nil) (.node (some 246) (.node (some 221) .nil
  .nil) .nil)) (.node (some 404) (.node (some 333) (.node (some 430) .nil .nil) .nil) (.node
  (some 153) .nil .nil))))))))) (.node (some 1) (.node (some 1) (.node (some 1) (.node (some
  247) (.node (some 279) (.node (some 343) (.node (some 1) (.node (some 127) (.node (some 410)
  (.node (some 1) .nil .nil) .nil) (.node (some 339) (.node (some 436) .nil .nil) .nil)) (.node
  (some 400) (.node (some 386) (.node (some 34) .nil .nil) .nil) (.node (some 252) (.node (some
  227) .nil .nil) .nil))) (.node (some 319) (.node (some 272) (.node (some 258) (.node (some
  356) .nil .nil) .nil) (.node (some 1) (.node (some 99) .nil .nil) .nil)) (.node (some 282)
  (.node (some 141) (.node (some 309) .nil .nil) .nil) (.node (some 380) (.node (some 355) .nil
  .nil) .nil)))) (.node (some 410) (.node (some 255) (.node (some 137) (.node (some 1) (.node
  (some 292) .nil .nil) .nil) (.node (some 403) (.node (some 35) .nil .nil) .nil)) (.node (some
  1) (.node (some 1) (.node (some 245) .nil .nil) .nil) (.node (some 316) (.node (some 291) .nil
  .nil) .nil))) (.node (some 383) (.node (some 336) (.node (some 323) (.node (some 420) .nil
  .nil) .nil) (.node (some 45) (.node (some 163) .nil .nil) .nil)) (.node (some 346) (.node
  (some 275) (.node (some 373) .nil .nil) .nil) (.node (some 439) (.node (some 419) .nil .nil)
  .nil))))) (.node (some 311) (.node (some 375) (.node (some 154) (.node (some 1) (.node (some
  126) (.node (some 260) .nil .nil) .nil) (.node (some 371) (.node (some 3) .nil .nil) .nil))
  (.node (some 431) (.node (some 418) (.node (some 142) .nil .nil) .nil) (.node (some 284)
  (.node (some 259) .nil .nil) .nil))) (.node (some 351) (.node (some 304) (.node (some 290)
  (.node (some 388) .nil .nil) .nil) (.node (some 158) (.node (some 131) .nil .nil) .nil))
  (.node (some 314) (.node (some 243) (.node (some 341) .nil .nil) .nil) (.node (some 412)
  (.node (some 387) .nil .nil) .nil)))) (.node (some 123) (.node (some 287) (.node (some 240)
  (.node (some 439) (.node (some 324) .nil .nil) .nil) (.node (some 434) (.node (some 67) .nil
  .nil) .nil)) (.node (some 250) (.node (some 1) (.node (some 277) .nil .nil) .nil) (.node (some
  348) (.node (some 323) .nil .nil) .nil))) (.node (some 415) (.node (some 368) (.node (some
  354) (.node (some 110) .nil .nil) .nil) (.node (some 156) (.node (some 195) .nil .nil) .nil))
  (.node (some 378) (.node (some 308) (.node (some 405) .nil .nil) .nil) (.node (some 1) .nil
  .nil)))))) (.node (some 263) (.node (some 295) (.node (some 359) (.node (some 138) (.node
  (some 1) (.node (some 437) (.node (some 244) .nil .nil) .nil) (.node (some 355) (.node (some
  39) .nil .nil) .nil)) (.node (some 416) (.node (some 402) (.node (some 1) .nil .nil) .nil)
  (.node (some 268) (.node (some 243) .nil .nil) .nil))) (.node (some 335) (.node (some 288)
  (.node (some 274) (.node (some 372) .nil .nil) .nil) (.node (some 439) (.node (some 115) .nil
  .nil) .nil)) (.node (some 298) (.node (some 156) (.node (some 325) .nil .nil) .nil) (.node
  (some 396) (.node (some 371) .nil .nil) .nil)))) (.node (some 423) (.node (some 271) (.node
  (some 153) (.node (some 141) (.node (some 308) .nil .nil) .nil) (.node (some 419) (.node (some
  51) .nil .nil) .nil)) (.node (some 234) (.node (some 159) (.node (some 261) .nil .nil) .nil)
  (.node (some 332) (.node (some 308) .nil .nil) .nil))) (.node (some 399) (.node (some 352)
  (.node (some 338) (.node (some 116) .nil .nil) .nil) (.node (some 141) (.node (some 179) .nil
  .nil) .nil)) (.node (some 362) (.node (some 291) (.node (some 389) .nil .nil) .nil) (.node
  (some 158) (.node (some 435) .nil .nil) .nil))))) (.node (some 328) (.node (some 391) (.node
  (some 239) (.node (some 45) (.node (some 1) (.node (some 276) .nil .nil) .nil) (.node (some
  387) (.node (some 19) .nil .nil) .nil)) (.node (some 34) (.node (some 1) (.node (some 0) .nil
  .nil) .nil) (.node (some 300) (.node (some 275) .nil .nil) .nil))) (.node (some 367) (.node
  (some 320) (.node (some 306) (.node (some 404) .nil .nil) .nil) (.node (some 1) (.node (some
  147) .nil .nil) .nil)) (.node (some 330) (.node (some 259) (.node (some 357) .nil .nil) .nil)
  (.node (some 439) (.node (some 403) .nil .nil) .nil)))) (.node (some 1) (.node (some 303)
  (.node (some 256) (.node (some 242) (.node (some 340) .nil .nil) .nil) (.node (some 37) (.node
  (some 83) .nil .nil) .nil)) (.node (some 266) (.node (some 0) (.node (some 293) .nil .nil)
  .nil) (.node (some 364) (.node (some 339) .nil .nil) .nil))) (.node (some 1) (.node (some 384)
  (.node (some 370) (.node (some 161) .nil .nil) .nil) (.node (some 236) (.node (some 211) .nil
  .nil) .nil)) (.node (some 394) (.node (some 323) (.node (some 421) .nil .nil) .nil) (.node
  (some 143) .nil .nil))))))) (.node (some 239) (.node (some 255) (.node (some 287) (.node (some
  351) (.node (some 130) (.node (some 113) (.node (some 418) (.node (some 236) .nil .nil) .nil)
  (.node (some 347) (.node (some 1) .nil .nil) .nil)) (.node (some 408) (.node (some 394) (.node
  (some 42) .nil .nil) .nil) (.node (some 260) (.node (some 235) .nil .nil) .nil))) (.node (some
  328) (.node (some 280) (.node (some 266) (.node (some 364) .nil .nil) .nil) (.node (some 120)
  (.node (some 107) .nil .nil) .nil)) (.node (some 290) (.node (some 148) (.node (some 317) .nil
  .nil) .nil) (.node (some 388) (.node (some 363) .nil .nil) .nil)))) (.node (some 415) (.node
  (some 263) (.node (some 145) (.node (some 133) (.node (some 300) .nil .nil) .nil) (.node (some
  411) (.node (some 43) .nil .nil) .nil)) (.node (some 1) (.node (some 0) (.node (some 253) .nil
  .nil) .nil) (.node (some 324) (.node (some 299) .nil .nil) .nil))) (.node (some 391) (.node
  (some 344) (.node (some 330) (.node (some 439) .nil .nil) .nil) (.node (some 132) (.node (some
  171) .nil .nil) .nil)) (.node (some 354) (.node (some 283) (.node (some 381) .nil .nil) .nil)
  (.node (some 114) (.node (some 427) .nil .nil) .nil))))) (.node (some 319) (.node (some 383)
  (.node (some 1) (.node (some 37) (.node (some 112) (.node (some 268) .nil .nil) .nil) (.node
  (some 379) (.node (some 11) .nil .nil) .nil)) (.node (some 439) (.node (some 437) (.node (some
  150) .nil .nil) .nil) (.node (some 292) (.node (some 267) .nil .nil) .nil))) (.node (some 359)
  (.node (some 312) (.node (some 298) (.node (some 396) .nil .nil) .nil) (.node (some 166)
  (.node (some 139) .nil .nil) .nil)) (.node (some 323) (.node (some 251) (.node (some 349) .nil
  .nil) .nil) (.node (some 420) (.node (some 395) .nil .nil) .nil)))) (.node (some 109) (.node
  (some 295) (.node (some 248) (.node (some 234) (.node (some 332) .nil .nil) .nil) (.node (some
  1) (.node (some 75) .nil .nil) .nil)) (.node (some 258) (.node (some 40) (.node (some 285)
  .nil .nil) .nil) (.node (some 356) (.node (some 331) .nil .nil) .nil))) (.node (some 423)
  (.node (some 376) (.node (some 362) (.node (some 1) .nil .nil) .nil) (.node (some 1) (.node
  (some 203) .nil .nil) .nil)) (.node (some 386) (.node (some 315) (.node (some 413) .nil .nil)
  .nil) (.node (some 135) .nil .nil)))))) (.node (some 271) (.node (some 303) (.node (some 367)
  (.node (some 146) (.node (some 164) (.node (some 118) (.node (some 252) .nil .nil) .nil)
  (.node (some 363) (.node (some 439) .nil .nil) .nil)) (.node (some 423) (.node (some 410)
  (.node (some 134) .nil .nil) .nil) (.node (some 276) (.node (some 251) .nil .nil) .nil)))
  (.node (some 343) (.node (some 296) (.node (some 282) (.node (some 380) .nil .nil) .nil)
  (.node (some 114) (.node (some 123) .nil .nil) .nil)) (.node (some 306) (.node (some 235)
  (.node (some 333) .nil .nil) .nil) (.node (some 404) (.node (some 379) .nil .nil) .nil))))
  (.node (some 1) (.node (some 279) (.node (some 232) (.node (some 149) (.node (some 316) .nil
  .nil) .nil) (.node (some 426) (.node (some 59) .nil .nil) .nil)) (.node (some 242) (.node
  (some 439) (.node (some 269) .nil .nil) .nil) (.node (some 340) (.node (some 315) .nil .nil)
  .nil))) (.node (some 410) (.node (some 360) (.node (some 346) (.node (some 124) .nil .nil)
  .nil) (.node (some 148) (.node (some 187) .nil .nil) .nil)) (.node (some 370) (.node (some
  299) (.node (some 397) .nil .nil) .nil) (.node (some 166) .nil .nil))))) (.node (some 335)
  (.node (some 399) (.node (some 247) (.node (some 129) (.node (some 164) (.node (some 284) .nil
  .nil) .nil) (.node (some 395) (.node (some 27) .nil .nil) .nil)) (.node (some 42) (.node (some
  122) (.node (some 237) .nil .nil) .nil) (.node (some 308) (.node (some 283) .nil .nil) .nil)))
  (.node (some 375) (.node (some 328) (.node (some 314) (.node (some 412) .nil .nil) .nil)
  (.node (some 37) (.node (some 155) .nil .nil) .nil)) (.node (some 338) (.node (some 267)
  (.node (some 365) .nil .nil) .nil) (.node (some 120) (.node (some 411) .nil .nil) .nil))))
  (.node (some 161) (.node (some 311) (.node (some 264) (.node (some 250) (.node (some 348) .nil
  .nil) .nil) (.node (some 45) (.node (some 91) .nil .nil) .nil)) (.node (some 274) (.node (some
  132) (.node (some 301) .nil .nil) .nil) (.node (some 372) (.node (some 347) .nil .nil) .nil)))
  (.node (some 119) (.node (some 393) (.node (some 378) (.node (some 1) .nil .nil) .nil) (.node
  (some 244) (.node (some 219) .nil .nil) .nil)) (.node (some 402) (.node (some 331) (.node
  (some 428) .nil .nil) .nil) (.node (some 151) .nil .nil)))))))) (.node (some 1) (.node (some
  235) (.node (some 251) (.node (some 283) (.node (some 347) (.node (some 1) (.node (some 109)
  (.node (some 414) (.node (some 232) .nil .nil) .nil) (.node (some 343) (.node (some 0) .nil
  .nil) .nil)) (.node (some 404) (.node (some 390) (.node (some 38) .nil .nil) .nil) (.node
  (some 256) (.node (some 231) .nil .nil) .nil))) (.node (some 323) (.node (some 276) (.node
  (some 262) (.node (some 360) .nil .nil) .nil) (.node (some 116) (.node (some 103) .nil .nil)
  .nil)) (.node (some 286) (.node (some 144) (.node (some 313) .nil .nil) .nil) (.node (some
  384) (.node (some 359) .nil .nil) .nil)))) (.node (some 411) (.node (some 259) (.node (some
  141) (.node (some 129) (.node (some 296) .nil .nil) .nil) (.node (some 410) (.node (some 39)
  .nil .nil) .nil)) (.node (some 1) (.node (some 112) (.node (some 249) .nil .nil) .nil) (.node
  (some 320) (.node (some 295) .nil .nil) .nil))) (.node (some 387) (.node (some 340) (.node
  (some 326) (.node (some 423) .nil .nil) .nil) (.node (some 1) (.node (some 167) .nil .nil)
  .nil)) (.node (some 350) (.node (some 279) (.node (some 377) .nil .nil) .nil) (.node (some
  110) (.node (some 423) .nil .nil) .nil))))) (.node (some 315) (.node (some 379) (.node (some
  0) (.node (some 33) (.node (some 1) (.node (some 264) .nil .nil) .nil) (.node (some 375)
  (.node (some 7) .nil .nil) .nil)) (.node (some 435) (.node (some 422) (.node (some 146) .nil
  .nil) .nil) (.node (some 288) (.node (some 263) .nil .nil) .nil))) (.node (some 355) (.node
  (some 308) (.node (some 295) (.node (some 393) .nil .nil) .nil) (.node (some 162) (.node (some
  135) .nil .nil) .nil)) (.node (some 318) (.node (some 247) (.node (some 345) .nil .nil) .nil)
  (.node (some 416) (.node (some 391) .nil .nil) .nil)))) (.node (some 127) (.node (some 291)
  (.node (some 244) (.node (some 1) (.node (some 328) .nil .nil) .nil) (.node (some 438) (.node
  (some 71) .nil .nil) .nil)) (.node (some 254) (.node (some 36) (.node (some 282) .nil .nil)
  .nil) (.node (some 352) (.node (some 328) .nil .nil) .nil))) (.node (some 419) (.node (some
  372) (.node (some 358) (.node (some 114) .nil .nil) .nil) (.node (some 1) (.node (some 199)
  .nil .nil) .nil)) (.node (some 382) (.node (some 311) (.node (some 410) .nil .nil) .nil)
  (.node (some 131) .nil .nil)))))) (.node (some 267) (.node (some 299) (.node (some 363) (.node
  (some 142) (.node (some 160) (.node (some 1) (.node (some 248) .nil .nil) .nil) (.node (some
  359) (.node (some 43) .nil .nil) .nil)) (.node (some 420) (.node (some 406) (.node (some 130)
  .nil .nil) .nil) (.node (some 272) (.node (some 247) .nil .nil) .nil))) (.node (some 339)
  (.node (some 292) (.node (some 278) (.node (some 376) .nil .nil) .nil) (.node (some 110)
  (.node (some 119) .nil .nil) .nil)) (.node (some 302) (.node (some 1) (.node (some 329) .nil
  .nil) .nil) (.node (some 400) (.node (some 375) .nil .nil) .nil)))) (.node (some 438) (.node
  (some 275) (.node (some 439) (.node (some 145) (.node (some 312) .nil .nil) .nil) (.node (some
  423) (.node (some 55) .nil .nil) .nil)) (.node (some 238) (.node (some 163) (.node (some 265)
  .nil .nil) .nil) (.node (some 336) (.node (some 311) .nil .nil) .nil))) (.node (some 403)
  (.node (some 356) (.node (some 342) (.node (some 120) .nil .nil) .nil) (.node (some 144)
  (.node (some 183) .nil .nil) .nil)) (.node (some 366) (.node (some 295) (.node (some 393) .nil
  .nil) .nil) (.node (some 162) (.node (some 439) .nil .nil) .nil))))) (.node (some 331) (.node
  (some 395) (.node (some 243) (.node (some 1) (.node (some 160) (.node (some 280) .nil .nil)
  .nil) (.node (some 391) (.node (some 23) .nil .nil) .nil)) (.node (some 38) (.node (some 118)
  (.node (some 233) .nil .nil) .nil) (.node (some 304) (.node (some 279) .nil .nil) .nil)))
  (.node (some 371) (.node (some 324) (.node (some 310) (.node (some 408) .nil .nil) .nil)
  (.node (some 33) (.node (some 151) .nil .nil) .nil)) (.node (some 334) (.node (some 263)
  (.node (some 361) .nil .nil) .nil) (.node (some 116) (.node (some 410) .nil .nil) .nil))))
  (.node (some 1) (.node (some 308) (.node (some 260) (.node (some 246) (.node (some 344) .nil
  .nil) .nil) (.node (some 41) (.node (some 87) .nil .nil) .nil)) (.node (some 270) (.node (some
  1) (.node (some 297) .nil .nil) .nil) (.node (some 368) (.node (some 343) .nil .nil) .nil)))
  (.node (some 1) (.node (some 388) (.node (some 374) (.node (some 165) .nil .nil) .nil) (.node
  (some 240) (.node (some 215) .nil .nil) .nil)) (.node (some 398) (.node (some 328) (.node
  (some 424) .nil .nil) .nil) (.node (some 147) .nil .nil))))))) (.node (some 243) (.node (some
  259) (.node (some 291) (.node (some 355) (.node (some 134) (.node (some 1) (.node (some 422)
  (.node (some 240) .nil .nil) .nil) (.node (some 351) (.node (some 35) .nil .nil) .nil)) (.node
  (some 412) (.node (some 398) (.node (some 46) .nil .nil) .nil) (.node (some 264) (.node (some
  239) .nil .nil) .nil))) (.node (some 331) (.node (some 284) (.node (some 270) (.node (some
  368) .nil .nil) .nil) (.node (some 124) (.node (some 111) .nil .nil) .nil)) (.node (some 295)
  (.node (some 152) (.node (some 321) .nil .nil) .nil) (.node (some 393) (.node (some 367) .nil
  .nil) .nil)))) (.node (some 419) (.node (some 267) (.node (some 149) (.node (some 137) (.node
  (some 304) .nil .nil) .nil) (.node (some 415) (.node (some 47) .nil .nil) .nil)) (.node (some
  1) (.node (some 1) (.node (some 257) .nil .nil) .nil) (.node (some 328) (.node (some 303) .nil
  .nil) .nil))) (.node (some 395) (.node (some 348) (.node (some 334) (.node (some 1) .nil .nil)
  .nil) (.node (some 136) (.node (some 175) .nil .nil) .nil)) (.node (some 358) (.node (some
  287) (.node (some 385) .nil .nil) .nil) (.node (some 1) (.node (some 431) .nil .nil) .nil)))))
  (.node (some 323) (.node (some 387) (.node (some 235) (.node (some 41) (.node (some 0) (.node
  (some 272) .nil .nil) .nil) (.node (some 383) (.node (some 15) .nil .nil) .nil)) (.node (some
  1) (.node (some 1) (.node (some 154) .nil .nil) .nil) (.node (some 296) (.node (some 271) .nil
  .nil) .nil))) (.node (some 363) (.node (some 316) (.node (some 302) (.node (some 400) .nil
  .nil) .nil) (.node (some 1) (.node (some 143) .nil .nil) .nil)) (.node (some 326) (.node (some
  255) (.node (some 353) .nil .nil) .nil) (.node (some 423) (.node (some 399) .nil .nil)
  .nil)))) (.node (some 113) (.node (some 299) (.node (some 252) (.node (some 238) (.node (some
  336) .nil .nil) .nil) (.node (some 33) (.node (some 79) .nil .nil) .nil)) (.node (some 262)
  (.node (some 44) (.node (some 289) .nil .nil) .nil) (.node (some 360) (.node (some 335) .nil
  .nil) .nil))) (.node (some 438) (.node (some 380) (.node (some 366) (.node (some 1) .nil .nil)
  .nil) (.node (some 232) (.node (some 207) .nil .nil) .nil)) (.node (some 390) (.node (some
  319) (.node (some 417) .nil .nil) .nil) (.node (some 139) .nil .nil)))))) (.node (some 275)
  (.node (some 308) (.node (some 371) (.node (some 150) (.node (some 0) (.node (some 122) (.node
  (some 256) .nil .nil) .nil) (.node (some 367) (.node (some 1) .nil .nil) .nil)) (.node (some
  427) (.node (some 414) (.node (some 138) .nil .nil) .nil) (.node (some 280) (.node (some 255)
  .nil .nil) .nil))) (.node (some 347) (.node (some 300) (.node (some 286) (.node (some 384)
  .nil .nil) .nil) (.node (some 1) (.node (some 127) .nil .nil) .nil)) (.node (some 310) (.node
  (some 239) (.node (some 337) .nil .nil) .nil) (.node (some 408) (.node (some 383) .nil .nil)
  .nil)))) (.node (some 119) (.node (some 283) (.node (some 236) (.node (some 153) (.node (some
  320) .nil .nil) .nil) (.node (some 430) (.node (some 63) .nil .nil) .nil)) (.node (some 246)
  (.node (some 1) (.node (some 273) .nil .nil) .nil) (.node (some 344) (.node (some 319) .nil
  .nil) .nil))) (.node (some 411) (.node (some 364) (.node (some 350) (.node (some 439) .nil
  .nil) .nil) (.node (some 152) (.node (some 191) .nil .nil) .nil)) (.node (some 374) (.node
  (some 303) (.node (some 401) .nil .nil) .nil) (.node (some 1) .nil .nil))))) (.node (some 339)
  (.node (some 403) (.node (some 251) (.node (some 133) (.node (some 0) (.node (some 288) .nil
  .nil) .nil) (.node (some 399) (.node (some 31) .nil .nil) .nil)) (.node (some 46) (.node (some
  126) (.node (some 241) .nil .nil) .nil) (.node (some 312) (.node (some 287) .nil .nil) .nil)))
  (.node (some 379) (.node (some 332) (.node (some 318) (.node (some 416) .nil .nil) .nil)
  (.node (some 41) (.node (some 159) .nil .nil) .nil)) (.node (some 342) (.node (some 271)
  (.node (some 370) .nil .nil) .nil) (.node (some 124) (.node (some 415) .nil .nil) .nil))))
  (.node (some 165) (.node (some 315) (.node (some 268) (.node (some 254) (.node (some 352) .nil
  .nil) .nil) (.node (some 1) (.node (some 95) .nil .nil) .nil)) (.node (some 278) (.node (some
  136) (.node (some 305) .nil .nil) .nil) (.node (some 376) (.node (some 351) .nil .nil) .nil)))
  (.node (some 123) (.node (some 396) (.node (some 382) (.node (some 1) .nil .nil) .nil) (.node
  (some 248) (.node (some 223) .nil .nil) .nil)) (.node (some 406) (.node (some 335) (.node
  (some 432) .nil .nil) .nil) (.node (some 155) .nil .nil)))))))))))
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
theorem cls_chunk30 : (List.range' 3000 31).all cls = true := by cls_chunk

theorem cls_chunk_all (p : Nat) (hp : p < 3031) : cls p = true := by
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
  exact List.all_eq_true.1 cls_chunk30 p (hmem 3000 31 (by omega) (by omega))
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
   1606), (1608, 1608), (1664, 1704), (1746, 1746), (1766, 1968), (1973, 2008), (2031, 2031),
   (2051, 2248), (2253, 2293), (2336, 2336), (2406, 2406), (2419, 2419), (2432, 2432), (2447,
   2447), (2452, 2452), (2494, 2494), (2517, 2517), (2532, 2532), (2534, 2534), (2651, 2651),
   (2664, 2664), (2680, 2680), (2731, 2731), (2769, 2769), (2799, 2799), (2872, 2872), (2885,
   2885), (2898, 2898), (2913, 2913), (2918, 2918), (2960, 2960), (2983, 2983), (2998, 2998),
   (3000, 3000)]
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
theorem hand_chunk30 : (List.range' 3000 31).all handAt = true := by hand_chunk

theorem hand_chunk_all (p : Nat) (hp : p < 3031) : handAt p = true := by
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
  exact List.all_eq_true.1 hand_chunk30 p (hmem 3000 31 (by omega) (by omega))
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
   (1710, 1720), (1746, 1746), (1823, 1823), (1836, 1836), (1849, 1849), (1864, 1864), (1869,
   1869), (1911, 1911), (1934, 1934), (1949, 1949), (1951, 1951), (2014, 2049), (2103, 2103),
   (2116, 2116), (2129, 2129), (2144, 2144), (2149, 2149), (2191, 2191), (2214, 2214), (2229,
   2229), (2231, 2231), (2299, 2307), (2323, 2323), (2336, 2336), (2406, 2406), (2419, 2419),
   (2432, 2432), (2447, 2447), (2452, 2452), (2494, 2494), (2517, 2517), (2532, 2532), (2534,
   2534), (2569, 2574), (2651, 2651), (2664, 2664), (2680, 2680), (2731, 2731), (2769, 2769),
   (2799, 2799), (2872, 2872), (2885, 2885), (2898, 2898), (2913, 2913), (2918, 2918), (2960,
   2960), (2983, 2983), (2998, 2998), (3000, 3000)]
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
   (1608, 1608), (1644, 1648), (1713, 1720), (1746, 1746), (1823, 1823), (1836, 1836), (1849,
   1849), (1864, 1864), (1869, 1869), (1911, 1911), (1934, 1934), (1949, 1949), (1951, 1951),
   (2017, 2018), (2031, 2031), (2103, 2103), (2116, 2116), (2129, 2129), (2144, 2144), (2149,
   2149), (2191, 2191), (2214, 2214), (2229, 2229), (2231, 2231), (2302, 2307), (2323, 2323),
   (2336, 2336), (2406, 2406), (2419, 2419), (2432, 2432), (2447, 2447), (2452, 2452), (2494,
   2494), (2517, 2517), (2532, 2532), (2534, 2534), (2570, 2574), (2651, 2651), (2664, 2664),
   (2680, 2680), (2731, 2731), (2769, 2769), (2799, 2799), (2872, 2872), (2885, 2885), (2898,
   2898), (2913, 2913), (2918, 2918), (2960, 2960), (2983, 2983), (2998, 2998), (3000, 3000)]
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
theorem cv_chunk30 : (List.range' 3000 31).all cvAt = true := by cv_chunk

theorem cv_chunk_all (p : Nat) (hp : p < 3031) : cvAt p = true := by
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
  exact List.all_eq_true.1 cv_chunk30 p (hmem 3000 31 (by omega) (by omega))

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
theorem use_chunk30 : (List.range' 3000 31).all useAt = true := by use_chunk

theorem use_chunk_all (p : Nat) (hp : p < 3031) : useAt p = true := by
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
  exact List.all_eq_true.1 use_chunk30 p (hmem 3000 31 (by omega) (by omega))
-- END usechunks

/-- A use's instruction: the `choose` of its result. -/
def useI : Instr := .choose "cr" (.lit (2 ^ 64))

def usePl (mm : RMap) (p : Nat) (ins : Instr) : Bool := ins != useI || (inR useR p && mm.φ p == 1)

set_option maxRecDepth 1000000 in
theorem uses_ok : seqAll (fun p ins => usePl m p ins) 0 progL = true := by
  simp only [m_eq]; decide +kernel

end Files.CallsVn
